import SphincsG.HW.Scheme.Params
import SphincsG.HW.Scheme.Core
import HashSig.SLHDSA.GeneralScheme

/-!
# The FORS + hypertree part of SLH-DSA used by SPHINCS-G

SPHINCS-G reuses SLH-DSA (SPHINCS+) below the message hash `H_msg`. This file collects the
SLH-DSA pieces the construction and the security model refer to, in the vocabulary of the
manuscript:

* `ForsInstance`, the FORS instance index `I ∈ {0,1}^h` (bottom-layer tree and leaf);
* `keygen`, SLH-DSA key generation (`SPHINCS+.Gen`);
* `htSign`, the hypertree signature on the FORS public key of an instance (`HTSign(sk, I)`);
* `forsSign`, the FORS signature on a digest at an instance (`FORSSign(sk, I, md)`);
* `forsHtVerify`, SLH-DSA verification with the `H_msg` step removed.

Everything is a thin wrapper around VCVio's `HashSig.SLHDSA` programs, generic in the monad `m`
with explicit public-hash queries. Nothing here is specific to grinding.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG

/-! ### FORS instances -/

/-- A FORS instance index `I ∈ {0,1}^h`: the bottom-layer XMSS tree together with the leaf
within it (the `idx_tree`/`idx_leaf` split of FIPS 205). -/
abbrev ForsInstance (p : SLHDSA.Params) : Type := Fin (2 ^ (p.h - p.hp)) × Fin (2 ^ p.hp)

namespace ForsInstance

variable {p : SLHDSA.Params}

/-- The digest parts naming instance `I` with FORS message `md`. -/
def toDigestParts (I : ForsInstance p) (md : Bytes p.digestBytes) : DigestParts p :=
  ⟨md, I.1, I.2⟩

/-- The FORS address of the instance (independent of the digest). -/
def forsAdrs (I : ForsInstance p) : Adrs :=
  ((Adrs.zero.setTreeAddress I.1.val).setTypeAndClear .forsTree).setKeyPairAddress I.2.val

@[simp] lemma toDigestParts_forsAdrs (I : ForsInstance p) (md : Bytes p.digestBytes) :
    (I.toDigestParts md).forsAdrs = I.forsAdrs := rfl

end ForsInstance

/-- The FORS instance selected by a digest. -/
def _root_.SLHDSA.DigestParts.forsInstance {p : SLHDSA.Params} (parts : DigestParts p) :
    ForsInstance p :=
  (parts.idxTree, parts.idxLeaf)

@[simp] lemma _root_.SLHDSA.DigestParts.forsInstance_toDigestParts {p : SLHDSA.Params}
    (I : ForsInstance p) (md : Bytes p.digestBytes) :
    (I.toDigestParts md).forsInstance = I := rfl

/-- The FORS message (digest) type of the parameters. -/
abbrev Digest (gp : ValidatedParams) := Bytes gp.params.toParams.digestBytes

/-! ### Decidable equality of SLH-DSA signatures

VCVio's intrinsically shaped signature structures carry no `DecidableEq` instances; the
pair-freshness game needs one. -/

section decEq

variable {p : SLHDSA.Params} {core : CorePrimitives p} [DecidableEq core.Y]

instance : DecidableEq (ForsTreeSigCore p core) := fun a b =>
  decidable_of_iff (a.sk = b.sk ∧ a.auth = b.auth) (by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp)

instance : DecidableEq (XmssSigCore p core) := fun a b =>
  decidable_of_iff (a.wots = b.wots ∧ a.auth = b.auth) (by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp)

instance : DecidableEq (SignatureCore p core) := fun a b =>
  decidable_of_iff (a.randomness = b.randomness ∧ a.fors = b.fors ∧ a.hypertree = b.hypertree)
    (by
      obtain ⟨a1, a2, a3⟩ := a
      obtain ⟨b1, b2, b3⟩ := b
      simp)

end decEq

/-! ### SLH-DSA algorithms -/

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams)

section algorithms

variable {m : Type → Type} [Monad m] [HasQuery (publicHashSpec core) m]

/-- `Gen`: sample the three SLH-DSA seeds and run SLH-DSA internal key generation. -/
def keygen [MonadLiftT ProbComp m] [SampleableType core.SkSeed] [SampleableType core.SkPrf]
    [SampleableType core.PkSeed] : m (PublicKeyCore core × SecretKeyCore core) := do
  let skSeed ← $ᵗ core.SkSeed
  let skPrf ← $ᵗ core.SkPrf
  let pkSeed ← $ᵗ core.PkSeed
  GeneralScheme.keygenInternalM gp.slh core skSeed skPrf pkSeed

/-- `HTSign(sk, I)`: recompute the FORS public key of instance `I` and sign it with the SLH-DSA
hypertree. The digest handed to the hypertree signer only contributes the tree and leaf indices
(`LayerPosition.initial`); its FORS message is irrelevant and set to `default`. -/
def htSign (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams) :
    m (GeneralHypertree.Signature gp.slh core) := do
  let forsPk ← forsPkGenM core sk.skSeed sk.pkSeed I.forsAdrs
  GeneralHypertree.signM gp.slh core forsPk sk.skSeed sk.pkSeed (I.toDigestParts default)

/-- `FORSSign(sk, I, md)`: FORS signing at instance `I` on digest `md`. -/
def forsSign (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams) (md : Digest gp) :
    m (ForsSigCore gp.params.toParams core) :=
  forsSignM core md.toList sk.skSeed sk.pkSeed I.forsAdrs

/-- FORS-HT verification: recover the FORS public key from `σ_F` and check the hypertree signature
on it against `pk.root`. This is SLH-DSA verification with the `H_msg` step removed. -/
def forsHtVerify [DecidableEq core.Y] (pk : PublicKeyCore core)
    (I : ForsInstance gp.params.toParams) (md : Digest gp)
    (σF : ForsSigCore gp.params.toParams core) (σHT : GeneralHypertree.Signature gp.slh core) :
    m Bool := do
  let parts := I.toDigestParts md
  let forsPk ← forsPkFromSigM core σF md.toList pk.pkSeed parts.forsAdrs
  GeneralHypertree.verifyM gp.slh core forsPk σHT pk.pkSeed parts pk.pkRoot

end algorithms

end SphincsG
