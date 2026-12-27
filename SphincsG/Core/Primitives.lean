import SphincsG.Core.Params
import HashSig.SLHDSA.GeneralScheme
import HashSig.SLHDSA.Primitives
import VCVio

/-!
# The grind seed

SPHINCS-G uses SLH-DSA's primitives (`SLHDSA.CorePrimitives`: carrier types, address encoding,
the secret-value PRF) together with one new ingredient: a *grind seed* `W ∈ 𝒲` derived by a
PRF `prfW(SK.prf, Opt, m)` from a fresh nonce `Opt ∈ 𝒪`. The seed space and the nonce space are
independent of the node type `Y` (in particular they can be larger than the randomizer space
`{0,1}^{8n}`, which is fixed by the SLH-DSA signature format; the nonce never leaves the signer
and only enters the PRF), so they are separate types, supplied by the class `GrindSeed core`.
`core.W`, `core.Opt` and `core.prfW` denote its data.
-/

open SLHDSA

namespace SphincsG

/-- The grind-seed data attached to an SLH-DSA core: the seed space `𝒲`, the nonce space `𝒪`
and the seed PRF. -/
class GrindSeed {p : SLHDSA.Params} (core : CorePrimitives p) where
  /-- The grind-seed space `𝒲`. -/
  W : Type
  /-- The nonce space `𝒪` of the signer's per-signature randomness `Opt`. -/
  Opt : Type
  /-- `PRF_W(SK.prf, Opt, m)`: derive the grind seed. -/
  prfW : core.SkPrf → Opt → List Byte → W
  [sampW : SampleableType W]
  [decW : DecidableEq W]
  [sampOpt : SampleableType Opt]
  [decOpt : DecidableEq Opt]

end SphincsG

namespace SLHDSA.CorePrimitives

/-- The grind-seed space of a core. -/
abbrev W {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] : Type :=
  SphincsG.GrindSeed.W core

/-- The nonce space of a core. -/
abbrev Opt {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] : Type :=
  SphincsG.GrindSeed.Opt core

/-- The seed PRF of a core. -/
abbrev prfW {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    core.SkPrf → core.Opt → List Byte → core.W :=
  SphincsG.GrindSeed.prfW

instance {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    SampleableType core.W := SphincsG.GrindSeed.sampW

instance {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    DecidableEq core.W := SphincsG.GrindSeed.decW

instance {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    SampleableType core.Opt := SphincsG.GrindSeed.sampOpt

instance {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    DecidableEq core.Opt := SphincsG.GrindSeed.decOpt

end SLHDSA.CorePrimitives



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

end SphincsG
