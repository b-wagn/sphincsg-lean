import SphincsG.HW.Model.Unforgeability
import SphincsG.HW.Scheme.SphincsG
import SphincsG.HW.Statements.Assumptions.PrfMsg
import SphincsG.HW.Statements.Assumptions.ForsHtCoverage

/-!
# The reductions named by the main theorem

The main theorem (`SphincsG.Statements.Security`) bounds the forgery advantage of an adversary
`A` by the advantages of two explicit algorithms built from `A`:

* `prfReduction A`, a distinguisher against `PRF_msg`. It runs the forgery game, answering all
  hash oracles (`T_ℓ`, `H_msg`, `H^grind`) by lazy sampling, and derives every grind seed
  `W = PRF_msg(·, Opt, m)` through its function oracle instead of the secret `SK.prf`.
* `forsHtReduction A`, an adversary against FORS-HT coverage. It has no secret key: it obtains
  hypertree pre-signatures through `HtSign` and FORS signatures through `ForsSign`, derives grind
  seeds from a random function it samples itself (the world after the PRF hop), forwards all hash
  queries unchanged, and outputs the FORS-HT part of `A`'s forgery together with the instance and
  digest selected by `H_msg`.

Both are standalone programs; their query counts in terms of `A`'s budget are stated next to the
main theorem.

The correctness theorem (`SphincsG.Statements.Correctness`) names a third algorithm,
`prfCorrReduction msgs` (B₄): a distinguisher against `PRF_msg` that signs `msgs` with grind seeds
from its function oracle and outputs whether some signing aborted. The experiment it runs,
`WSHS.abortFreeExperiment`, is defined here as well.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- The scheme's hardware oracle specification. -/
abbrev hwSpec' := WSHS.hwSpec (List Byte) (SignatureCore gp.params.toParams core) (HwState gp core)

/-- Run a program of the scheme's oracle world inside a reduction's world `romSpec core + X`,
forwarding every query unchanged. -/
def embed {κ : Type} (X : OracleSpec κ) {α : Type} (x : OracleComp (romSpec core) α) :
    OracleComp (romSpec core + X) α :=
  simulateQ (fun t => liftM ((romSpec core + X).query (.inl t))) x

/-- Forward a query to the scheme's oracles unchanged, from a reduction's local state monad into
its world `romSpec core + X`. -/
def ambientImpl {κ : Type} (X : OracleSpec κ) {σ : Type} :
    QueryImpl (romSpec core) (StateT σ (OracleComp (romSpec core + X))) :=
  fun t => StateT.lift (liftM ((romSpec core + X).query (.inl t)))

section prf

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The function oracle of the PRF distinguisher: input `(Opt, m)`, output the seed `W`. -/
abbrev prfSpec := (core.Opt × List Byte) →ₒ core.W

/-- The world of the PRF distinguisher: the scheme's oracles plus the function oracle. -/
abbrev prfWorldSpec := romSpec core + prfSpec core

/-- Seed derivation through the function oracle: `W ← F(Opt, m)` with a fresh `Opt`. -/
def seedOracle (msg : List Byte) : OracleComp (prfWorldSpec core) core.W := do
  let Opt ← embed core (prfSpec core) ($ᵗ core.Opt)
  liftM ((romSpec core + prfSpec core).query (.inr (Opt, msg)))

/-- Run a program of the forgery game's world (scheme oracles plus hardware oracles) inside a
reduction's world `(romSpec core + X) + hwSpec'`, forwarding every query unchanged. -/
def embedHw {κ : Type} (X : OracleSpec κ) {α : Type}
    (oa : OracleComp (romSpec core + hwSpec' core) α) :
    OracleComp ((romSpec core + X) + hwSpec' core) α :=
  simulateQ (fun t => match t with
    | .inl t => liftM (((romSpec core + X) + hwSpec' core).query (.inl (.inl t)))
    | .inr t => liftM (((romSpec core + X) + hwSpec' core).query (.inr t))) oa

/-- The scheme with `PRF_msg` replaced by the function oracle. Every other algorithm is the
scheme's own program, lifted into the distinguisher's world. -/
def schemeOracleSeed :
    WSHS (OracleComp (prfWorldSpec core)) (List Byte) (PublicKeyCore core) (SecretKeyCore core)
      (HwState gp core) (SignatureCore gp.params.toParams core) where
  keygen := embed core (prfSpec core) (keygen core)
  boot sk := embed core (prfSpec core) (boot core sk)
  signAndUpdate sk hst msg := do
    let W ← seedOracle core msg
    embed core (prfSpec core) (signFromSeed core sk hst msg W)
  verify pk msg σ := embed core (prfSpec core) (verify core pk msg σ)

/-- The forgery game in the PRF distinguisher's world. -/
def prfWorldGame (adv : WSHS.UnforgeableAdversary
    (scheme (gp := gp) core (m := OracleComp (romSpec core)))) :
    OracleComp (prfWorldSpec core) Bool :=
  WSHS.forgeExperiment (scheme := schemeOracleSeed core)
    ⟨fun pk hst => embedHw core (prfSpec core) (adv.main pk hst)⟩

/-- Lazily simulate the scheme's hash oracles inside the PRF distinguisher, and forward uniform
sampling and function queries. -/
def prfSimImpl :
    QueryImpl (prfWorldSpec core)
      (StateT (hashSpec core).QueryCache (OracleComp (PRFScheme.PRFOracleSpec (core.Opt × List Byte)
        core.W)))
  | .inl (.inl n) => StateT.lift
      (liftM ((PRFScheme.PRFOracleSpec (core.Opt × List Byte) core.W).query (.inl n)))
  | .inl (.inr h) => StateT.mk fun cache =>
      liftComp (((hashSpec core).randomOracle h).run cache)
        (PRFScheme.PRFOracleSpec (core.Opt × List Byte) core.W)
  | .inr d => StateT.lift
      (liftM ((PRFScheme.PRFOracleSpec (core.Opt × List Byte) core.W).query (.inr d)))

/-- **Reduction B₁**: the PRF distinguisher. -/
def prfReduction (adv : WSHS.UnforgeableAdversary
    (scheme (gp := gp) core (m := OracleComp (romSpec core)))) :
    PRFScheme.PRFAdversary (core.Opt × List Byte) core.W :=
  (simulateQ (prfSimImpl core) (prfWorldGame core adv)).run' ∅

/-- The abort-free experiment of a scheme: key generation, boot and signing of the message list
as in `WSHS.correctnessExperiment`, outputting whether every call of `signAndUpdate` succeeded
(no `⊥`), without verifying anything. The correctness analysis shows that the correctness
experiment succeeds exactly when this bit is set, and bounds the probability that it is not; the
reduction B₄ below watches this bit. -/
def WSHS.abortFreeExperiment {m : Type → Type} [Monad m] {M PK SK HSt S : Type}
    (scheme : WSHS m M PK SK HSt S) (msgs : List M) : m Bool := do
  let (_, sk) ← scheme.keygen
  let hst₀ ← scheme.boot sk
  let (σs, _) ← scheme.signAll sk hst₀ msgs
  return σs.all Option.isSome

/-- **The PRF distinguisher of the correctness analysis** (B₄): run the abort-free experiment
on `msgs` with the grind seed obtained from the function oracle (`schemeOracleSeed`),
simulating the scheme's hash oracles lazily (`prfSimImpl`), and output whether some signing
aborted. -/
def prfCorrReduction (msgs : List (List Byte)) :
    PRFScheme.PRFAdversary (core.Opt × List Byte) core.W :=
  (simulateQ (prfSimImpl core)
    (Bool.not <$> (schemeOracleSeed core).abortFreeExperiment msgs)).run' ∅

end prf

section forsHt

variable [DecidableEq core.Y] [SampleableType core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]

/-- The world of the FORS-HT adversary: the scheme's oracles plus `HtSign` and `ForsSign`. -/
abbrev fhWorldSpec := romSpec core + ForsHt.oracleSpec core

/-- The local state of the FORS-HT adversary: the simulated hardware state. -/
abbrev FhState := HwState gp core

/-- Prepare an entry through the `HtSign` oracle. -/
def fhPrepare (I : ForsInstance gp.params.toParams) :
    OracleComp (fhWorldSpec core) (Prepared gp core) := do
  let σ ← liftM ((romSpec core + ForsHt.oracleSpec core).query (.inr (.inl I)))
  return ⟨I, σ⟩

/-- Simulate `Boot` through the `HtSign` oracle. -/
def fhBoot : OracleComp (fhWorldSpec core) (HwState gp core) := do
  let Is ← embed core (ForsHt.oracleSpec core)
    ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B)
  let σs ← Vector.ofFnM fun i =>
    liftM ((romSpec core + ForsHt.oracleSpec core).query (.inr (.inl Is[i])))
  return Vector.ofFn fun i => ⟨Is[i], σs[i]⟩

/-- The grind seed of the simulated signer: a fresh uniform `W` (the world after the PRF hop with
fresh seeds). The dead sample standing in for `Opt` keeps the simulation of the joint game
syntactically exact. -/
def fhSeed : OracleComp (fhWorldSpec core) core.W := do
  let _Opt ← embed core (ForsHt.oracleSpec core) ($ᵗ core.Opt)
  embed core (ForsHt.oracleSpec core) ($ᵗ core.W)

/-- Simulate the hardware oracles without the secret key: `HtSign` for pre-signatures and
`ForsSign` for message signatures; the grind runs on the public hash oracles. -/
def fhTranslate (pk : PublicKeyCore core) :
    QueryImpl (hwSpec' core) (StateT (FhState core) (OracleComp (fhWorldSpec core)))
  | .inl () => do
      let hst ← StateT.lift (fhBoot core)
      set hst
      return hst
  | .inr msg => do
      let W ← StateT.lift (fhSeed core)
      let hst ← get
      let hit ← StateT.lift (embed core (ForsHt.oracleSpec core) (grind core pk hst msg W))
      match hit with
      | none => return (none, hst)
      | some (i, R, digest) =>
          let parts := splitDigest gp.params.toParams digest
          let I' ← StateT.lift (embed core (ForsHt.oracleSpec core)
            ($ᵗ ForsInstance gp.params.toParams))
          let forsSig ← StateT.lift (liftM ((romSpec core + ForsHt.oracleSpec core).query
            (.inr (.inr (parts.forsInstance, parts.md)))))
          let σ : SignatureCore gp.params.toParams core := ⟨R, forsSig, hst[i].htSig⟩
          let fresh ← StateT.lift (fhPrepare core I')
          set (hst.set i fresh)
          return (some σ, hst.set i fresh)

instance : Nonempty (Prepared gp core) :=
  ⟨⟨(⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩),
    Vector.replicate _ ⟨Vector.replicate _ (Classical.arbitrary _),
      Vector.replicate _ (Classical.arbitrary _)⟩⟩⟩

/-- An arbitrary hardware state. The reductions start from it and immediately overwrite it with
the adversary's first `Boot`, so its value is irrelevant. -/
noncomputable def dummyHst : HwState gp core := Classical.arbitrary _

/-- The adversary preceded by the initial `Boot` of the forgery game, issued through the hardware
oracle interface. -/
def withBoot (adv : WSHS.UnforgeableAdversary
    (scheme (gp := gp) core (m := OracleComp (romSpec core)))) (pk : PublicKeyCore core) :
    OracleComp (romSpec core + hwSpec' core)
      (List Byte × SignatureCore gp.params.toParams core) := do
  let hst₀ ← liftM ((romSpec core + hwSpec' core).query (.inr (.inl ())))
  adv.main pk hst₀

/-- **Reduction B₃**: the FORS-HT adversary. -/
noncomputable def forsHtReduction (adv : WSHS.UnforgeableAdversary
    (scheme (gp := gp) core (m := OracleComp (romSpec core)))) :
    ForsHt.Adversary core (romSpec core) where
  main pk := do
    let ((msg, σ), _) ←
      (simulateQ (ambientImpl core (ForsHt.oracleSpec core) (σ := FhState core) + fhTranslate core pk)
        (withBoot core adv pk)).run (dummyHst core)
    let digest ← embed core (ForsHt.oracleSpec core)
      (PublicHash.hmsg core σ.randomness pk.pkSeed pk.pkRoot msg)
    let parts := splitDigest gp.params.toParams digest
    return (parts.forsInstance, parts.md, σ.fors, σ.hypertree)

end forsHt

end SphincsG
