import SphincsG.HW.Scheme.SlhDsa
import SphincsG.HW.Model.Syntax

/-!
# The SPHINCS-G hardware-only scheme

This file defines the hardware-only SPHINCS-G construction of the manuscript
(Figure "hardwareonly:construction") as a `WSHS` built from the FORS + hypertree part of SLH-DSA
(`SphincsG.Scheme.SlhDsa`, itself a thin layer over VCVio's `HashSig.SLHDSA`).

## Relation to SLH-DSA

Key generation and verification are *exactly* the SLH-DSA internal algorithms
(`SLHDSA.GeneralScheme.keygenInternalM` and `SLHDSA.GeneralScheme.verifyInternalM`); a
SPHINCS-G signature is an ordinary `SLHDSA.SignatureCore`. Only `boot` and `signAndUpdate`
are new:

* `boot` samples `B` uniformly random FORS instances `I ∈ {0,1}^h` (a bottom-layer tree index
  together with a leaf index) and pre-signs each FORS public key with the hypertree
  (`SampleAndPrepare`).
* `signAndUpdate` derives a grind seed `W := PRF_msg(sk.prf, Opt, m)` with a fresh nonce `Opt ∈ 𝒪`, and
  grinds: for `ctr = 0, 1, …, L - 1` it sets `R := H^grind(W, ctr)`, computes the FORS instance
  selected by `H_msg(R, pk, m)`, and stops at the first `ctr` whose instance is in the prepared
  list. It then signs the digest with that FORS instance, reuses the prepared hypertree
  signature, and refills the consumed slot with a fresh `SampleAndPrepare`.

## Oracles

All public hashes are explicit queries, exactly as in the SLH-DSA lane: `T_ℓ` and `H_msg` are
the `publicHashSpec core` oracle. SPHINCS-G adds one further oracle `grindSpec core` for
`H^grind : Y × ℕ → Y`. The secret operations `PRF` and `PRF_msg` remain pure fields of
`CorePrimitives`. The scheme is generic in the monad `m`; the security statements instantiate
`m := OracleComp (romSpec core)` and evaluate under the lazy random-oracle runtime.

## Deviations from the manuscript

* The optional randomizer `Opt` is always used (decided 2026-09-30; the correctness analysis and
  the ITSR-GRC reduction require it).
* The prepared list is positional (`Vector _ B`); the grind returns the first slot whose instance
  matches. Equal instances in different slots are allowed, as in the manuscript's list.
* The manuscript's `Grind` receives `pk`; here the public material is read from `sk`, which
  carries `pk.seed` and `pk.root` as in SLH-DSA.
* Two orderings differ from the figure without changing the distribution: `boot` samples all `B`
  instances first and then pre-signs them (the figure interleaves `SampleAndPrepare`), and
  `signAndUpdate` samples the replacement instance right after the grind hit, before the FORS
  signature (the figure refills last). This matches the order of events in the ITSR-GRC game,
  which makes the security reduction an exact, step-by-step simulation.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### Oracles -/

/-- The grind random oracle `H^grind : Y × ℕ → Y`, applied to the grind seed and a counter. -/
abbrev grindSpec : OracleSpec (core.W × ℕ) := (core.W × ℕ) →ₒ core.Y

/-- All hash oracles of SPHINCS-G: the SLH-DSA public hash collection and the grind oracle. -/
abbrev hashSpec := publicHashSpec core + grindSpec core

/-- The ambient specification of every SPHINCS-G experiment: uniform sampling plus all hash
oracles. -/
abbrev romSpec := unifSpec + hashSpec core

/-- Issue an explicit `H^grind` query. -/
def hgrind {m : Type → Type} [HasQuery (grindSpec core) m] (W : core.W) (ctr : ℕ) : m core.Y :=
  query (spec := grindSpec core) (W, ctr)

/-! ### Hardware state -/

/-- One prepared entry of the hardware state: a FORS instance together with the hypertree
signature on its FORS public key. -/
structure Prepared (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] where
  /-- The prepared FORS instance. -/
  inst : ForsInstance gp.params.toParams
  /-- The hypertree signature `σ_HT^I` on the FORS public key of `inst`. -/
  htSig : GeneralHypertree.Signature gp.slh core

/-- The hardware state: `B` prepared entries. -/
abbrev HwState (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  Vector (Prepared gp core) gp.params.B

variable {core} in
/-- The first slot of the state holding instance `I`, if any (a lookup in the list of prepared
instances). -/
def HwState.findSlot (hst : HwState gp core) (I : ForsInstance gp.params.toParams) :
    Option (Fin gp.params.B) :=
  (hst.map Prepared.inst).findFinIdx? fun J => decide (J = I)

/-! ### Algorithms -/

section algorithms

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
  [HasQuery (publicHashSpec core) m] [HasQuery (grindSpec core) m]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y]

/-- `Prepare(sk, I)`: the entry of the hardware state for instance `I`, with its hypertree
signature. -/
def prepare (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams) :
    m (Prepared gp core) := do
  let σ ← htSign core sk I
  return ⟨I, σ⟩

/-- Pre-sign a list of instances: the hardware state holding each instance with its hypertree
signature. -/
def prepareAll (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) : m (HwState gp core) := do
  let σs ← Vector.ofFnM fun i => htSign core sk Is[i]
  return Vector.ofFn fun i => ⟨Is[i], σs[i]⟩

/-- `Boot(sk)`: sample `B` uniformly random FORS instances and prepare each of them. -/
def boot (sk : SecretKeyCore core) : m (HwState gp core) := do
  let Is ← $ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B
  prepareAll core sk Is

/-- One grinding attempt at counter `ctr`: derive the randomizer `R := H^grind(W, ctr)` and the
digest `H_msg(R, pk.seed, pk.root, m)`, and look up the selected FORS instance in the state. -/
def grindStep (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte) (W : core.W)
    (ctr : ℕ) : m (core.Y × Bytes gp.params.toParams.m × Option (Fin gp.params.B)) := do
  let R ← hgrind core W ctr
  let digest ← PublicHash.hmsg core R pk.pkSeed pk.pkRoot msg
  return (R, digest, hst.findSlot (splitDigest gp.params.toParams digest).forsInstance)

/-- `Grind`: try counters `ctr, ctr + 1, …` for at most `fuel` attempts, returning the first
hit as `(slot, R, digest)`. -/
def grindFrom (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte) (W : core.W) :
    (ctr fuel : ℕ) → m (Option (Fin gp.params.B × core.Y × Bytes gp.params.toParams.m))
  | _, 0 => pure none
  | ctr, fuel + 1 => do
      let (R, digest, slot?) ← grindStep core pk hst msg W ctr
      match slot? with
      | some i => return some (i, R, digest)
      | none => grindFrom pk hst msg W (ctr + 1) fuel

/-- `Grind(hst, pk, m, W)` with the scheme's grind bound `L`, starting at counter `0`. -/
def grind (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte) (W : core.W) :
    m (Option (Fin gp.params.B × core.Y × Bytes gp.params.toParams.m)) :=
  grindFrom core pk hst msg W 0 gp.params.L

/-- The public key carried inside a secret key. -/
def SecretKeyCore.pk (sk : SecretKeyCore core) : PublicKeyCore core := ⟨sk.pkSeed, sk.pkRoot⟩

/-- `SignAndUpdate` after the grind seed `W` has been derived: grind, sample the replacement
instance, sign with FORS, reuse the prepared hypertree signature, refill the slot. -/
def signFromSeed (sk : SecretKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) : m (Option (SignatureCore gp.params.toParams core × HwState gp core)) := do
  -- grind to find randomness selecting a prepared instance
  let hit ← grind core (SecretKeyCore.pk core sk) hst msg W
  match hit with
  | none => return none
  | some (i, R, digest) =>
      let parts := splitDigest gp.params.toParams digest
      -- sample the replacement instance for the consumed slot
      let I' ← $ᵗ ForsInstance gp.params.toParams
      -- sign the digest with the selected FORS instance
      let forsSig ← forsSign core sk parts.forsInstance parts.md
      let σ : SignatureCore gp.params.toParams core := ⟨R, forsSig, hst[i].htSig⟩
      -- refill the consumed slot
      let fresh ← prepare core sk I'
      return some (σ, hst.set i fresh)

/-- `SignAndUpdate(sk, hst, m)` with the grind seed produced by `seed`. The seed derivation is a
parameter so that the security proof can replace `PRF_msg` by a random function; the scheme uses
`seedPrf`. -/
def signAndUpdateWith (seed : List Byte → m core.W) (sk : SecretKeyCore core)
    (hst : HwState gp core) (msg : List Byte) :
    m (Option (SignatureCore gp.params.toParams core × HwState gp core)) := do
  let W ← seed msg
  signFromSeed core sk hst msg W

/-- The scheme's seed derivation: `W := PRF_msg(sk.prf, Opt, m)` with a fresh nonce `Opt ∈ 𝒪`. -/
def seedPrf (sk : SecretKeyCore core) (msg : List Byte) : m core.W := do
  let Opt ← $ᵗ core.Opt
  return core.prfW sk.skPrf Opt msg

/-- `SignAndUpdate(sk, hst, m)`. -/
def signAndUpdate (sk : SecretKeyCore core) (hst : HwState gp core) (msg : List Byte) :
    m (Option (SignatureCore gp.params.toParams core × HwState gp core)) :=
  signAndUpdateWith core (seedPrf core sk) sk hst msg

/-- `Verify`: SLH-DSA internal verification, unchanged. -/
def verify [DecidableEq core.Y] (pk : PublicKeyCore core) (msg : List Byte)
    (σ : SignatureCore gp.params.toParams core) : m Bool :=
  GeneralScheme.verifyInternalM gp.slh core msg σ pk

/-- **The SPHINCS-G hardware-only scheme.** -/
def scheme [DecidableEq core.Y] :
    WSHS m (List Byte) (PublicKeyCore core) (SecretKeyCore core) (HwState gp core)
      (SignatureCore gp.params.toParams core) where
  keygen := keygen core
  boot := boot core
  signAndUpdate := signAndUpdate core
  verify := verify core

end algorithms

/-! ### The random-oracle runtime -/

section runtime

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- Every SPHINCS-G hash oracle has a sampleable range. -/
instance : (q : (hashSpec core).Domain) → SampleableType ((hashSpec core).Range q)
  | .inl q => by cases q <;> infer_instance
  | .inr _ => by infer_instance

/-- The lazy random-oracle runtime for all SPHINCS-G hash oracles, with one shared cache for
key generation, the adversary, every hardware-oracle call, and final verification. -/
noncomputable def runtime : ProbCompRuntime (OracleComp (romSpec core)) :=
  ProbCompRuntime.rom (hashSpec core)

end runtime

end SphincsG
