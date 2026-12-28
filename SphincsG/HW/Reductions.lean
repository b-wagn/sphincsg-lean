import SphincsG.HW.Model
import SphincsG.HW.Scheme
import SphincsG.HW.Assumptions
import SphincsG.ITSR.ITSRGRC.ClosedForm
import SphincsG.ITSR.Instantiation

/-!
# The reductions named by the main theorem

The main theorem (`SphincsG.HW.Statement`) bounds the forgery advantage of an adversary
`A` by the advantages of three explicit algorithms built from `A`:

* `prfReduction A`, a distinguisher against `PRF_msg`. It runs the forgery game, answering all
  hash oracles (`T_ℓ`, `H_msg`, `H^grind`) by lazy sampling, and derives every grind seed
  `W = PRF_msg(·, Opt, m)` through its function oracle instead of the secret `SK.prf`.
* `itsrReduction A` (B₂, defined at the end of this file), an adversary against ITSR-GRC. It
  generates the key pair itself, mirrors the game's prepared list as the hardware state (`Reset`
  on boot, `Target` on signing, pre-signing every instance), forwards the `H_msg` and `H^grind`
  queries one-to-one, and outputs the randomizer and the message of `A`'s forgery.
* `forsHtReduction A`, an adversary against FORS-HT coverage. It has no secret key: it obtains
  hypertree pre-signatures through `HtSign` and FORS signatures through `ForsSign`, derives grind
  seeds from a random function it samples itself (the world after the PRF hop), forwards all hash
  queries unchanged, and outputs the FORS-HT part of `A`'s forgery together with the instance and
  digest selected by `H_msg`.

All three are standalone programs; their query counts in terms of `A`'s budget are stated next
to the main theorem.

The correctness theorem (`SphincsG.HW.Statement`) names a fourth algorithm,
`prfCorrReduction msgs` (B₄): a distinguisher against `PRF_msg` that signs `msgs` with grind seeds
from its function oracle and outputs whether some signing aborted. The experiment it runs,
`WSHS.abortFreeExperiment`, is defined here as well.
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR

namespace SphincsG.HW

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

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

end SphincsG.HW


/-!
# SPHINCS-G: the quantities of the statements

The query budget of a forgery adversary (`QueryBudget`, `WithinBudget`), the random-oracle term
of the main theorem (`romTerm`) and the closed-form correctness bound (`correctnessBound`), with
which the headline theorems `security` (`Statement.lean`) and `correctness`
(`Statement.lean`) are stated. The reductions are explicit programs
(`Reductions.lean`); the closed forms of the random-oracle analysis are in
`ITSR/ITSRGRC/ClosedForm.lean`.

## Resource accounting

Adversary types carry no resource bound, so an inequality alone would be vacuous if the
reductions could be arbitrary. The headline theorems therefore also assert the reductions' query
counts in terms of the budget of `A` (proved as `prfReduction_queryBound`,
`forsHtReduction_queryBound`, `forsHtReduction_thashQueryBound`, `prfCorrReduction_queryBound`).
Running time is not formalized: the assumed PRF and FORS-HT advantages are to be read for the
*explicit* programs `B₁(A)`, `B₃(A)`, whose cost is one run of `A` plus the simulation; query
budgets alone do not make the assumptions meaningful, since a computationally unbounded
`OracleComp` program can brute-force `PRF` keys from a single revealed value.

## Parameter agnosticism

Every statement is for an arbitrary `gp : ValidatedParams` and arbitrary query counts.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.HW

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

section statements

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The hardware-only scheme in the random-oracle world. -/
abbrev romScheme := scheme (gp := gp) core (m := OracleComp (romSpec core))

/-- A query budget for a forgery adversary: bounds on every oracle except uniform sampling. -/
structure QueryBudget where
  /-- Boot queries `q_B`. -/
  boot : ℕ
  /-- Signing queries `q_S`. -/
  sigUpd : ℕ
  /-- `H_msg` queries `q_H`. -/
  hmsg : ℕ
  /-- `H^grind` queries `q_G`. -/
  grind : ℕ
  /-- `T_ℓ` queries `q_T`. -/
  thash : ℕ

/-- **The random-oracle term** of the main theorem: the tight ITSR-GRC bound `itsrgrcBoundTight`
(`SphincsG.ITSR.ITSRGRC.ClosedForm`) at the adversary's budget, with `q₁ := q.boot` resets and
`q₂ := q.sigUpd` target queries; `q.thash` plays no role. -/
noncomputable def romTerm (gp : ValidatedParams) (cardY cardW : ℕ) (q : QueryBudget) : ℝ≥0∞ :=
  itsrgrcBoundTight gp.params.toParams gp.params.B gp.params.L q.boot q.sigUpd q.hmsg q.grind
    cardY cardW

variable {core} in
/-- The adversary stays within the budget `q` on every input: at most `q.boot` boot queries,
`q.sigUpd` signing queries, and `q.hmsg`, `q.grind`, `q.thash` queries to the respective random
oracles. Uniform sampling is unrestricted. -/
def WSHS.UnforgeableAdversary.WithinBudget (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) : Prop :=
  adv.QueryBound q.boot q.sigUpd ∧
  ∀ pk hst,
    (adv.main pk hst).IsQueryBoundP (IsHmsgQuery core) q.hmsg ∧
    (adv.main pk hst).IsQueryBoundP (IsGrindQuery core) q.grind ∧
    (adv.main pk hst).IsQueryBoundP (IsThashQuery core) q.thash

/-! ### Resource accounting of the reductions

The reductions `prfReduction` (B₁), `itsrReduction` (B₂) and `forsHtReduction` (B₃) are all
defined in this file (`SphincsG.HW.Reductions`). Adversary types carry
no resource bound, so the inequality alone would be vacuous if the reductions could be
arbitrary; the companion theorems in `SphincsG.HW.Proof.QueryBounds.Reductions` pin their query
counts to the budget of `A`:

* `prfReduction_queryBound`: B₁ makes at most `q.sigUpd` function queries;
* `itsrReduction_queryBound`: B₂ makes at most `q.boot` resets and `q.sigUpd` target queries,
  and (`itsrReduction_hmsgQueryBound`, `itsrReduction_grindQueryBound`) forwards `H_msg` and
  `H^grind` queries one-to-one;
* `forsHtReduction_queryBound`: B₃ makes at most `B · (q.boot + 1) + q.sigUpd` hypertree and
  `q.sigUpd` FORS signing queries, and (`forsHtReduction_thashQueryBound`) forwards `T_ℓ` queries
  one-to-one, which is the budget at which the FORS-HT assumption is read.

The `+ 1` in B₃'s budget is the forgery game's initial `Boot`: the FORS-HT game provides no
initial state, so B₃ builds it with `B` `HtSign` queries. B₂ instead pre-signs the ITSR game's
initial prepared list. -/

/-! ### The correctness bound -/

/-- The closed-form part of the correctness bound for `ℓ` signatures:
`C(ℓ,2)/|𝒪| + C(ℓ,2)/|𝒲| + C(ℓL,2)/|Y| + (B + ℓ)(B - 1)/2^h + ℓ (1 - B/2^h)^L`
(`Statement.lean`). -/
noncomputable def correctnessBound (gp : ValidatedParams) (cardOpt cardW cardY : ℕ) (ℓ : ℕ) :
    ℝ≥0∞ :=
  (ℓ.choose 2 : ℝ≥0∞) / cardOpt + (ℓ.choose 2 : ℝ≥0∞) / cardW +
    ((ℓ * gp.params.L).choose 2 : ℝ≥0∞) / cardY +
    ((gp.params.B + ℓ : ℕ) : ℝ≥0∞) * ((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h +
    (ℓ : ℝ≥0∞) * (1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h) ^ gp.params.L

end statements

end SphincsG.HW


/-!
# Reduction B₂: from the forgery game to ITSR-GRC

`itsrReduction A` is an ITSR-GRC adversary. It generates the SLH-DSA key pair itself, so it holds
`sk` and can produce every FORS and hypertree signature. What it cannot do is choose which FORS
instance a signature uses: that is decided by the game's target oracle, whose positional prepared
list `Prep` the reduction mirrors as its hardware state `hst` (`hst[i].inst = Prep[i]`).

* On `Boot` (including the forgery game's initial one), it calls `Reset`, receives the fresh
  list, and pre-signs every entry.
* On `SigUpd(m)`, it calls `Target(pk.seed, pk.root, m)`. On a hit `(R, y, i, I')` it signs the
  digest of `y` at the instance of slot `i`, returns `(R, σ_F, hst[i].htSig)`, and refills slot
  `i` with `I'` and its pre-signature. On `⊥` it returns `⊥` and leaves the state unchanged.
* All hash queries of `A` are forwarded unchanged.
* From `A`'s forgery `(m*, σ*)` it outputs the candidate `(σ*.R, (pk.seed, pk.root, m*))`.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.HW

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The game oracles of the instantiated ITSR-GRC game. -/
abbrev itsrOracleSpec :=
  ITSRGRC.oracleSpec core.Y (HmsgInput core) (Bytes gp.params.toParams.m)
    (ForsInstance gp.params.toParams) gp.params.B

/-- The world of the ITSR-GRC adversary: the scheme's oracles plus `Reset` and `Target`. -/
abbrev itsrWorldSpec := romSpec core + itsrOracleSpec core

/-- Translate the hardware oracles into the ITSR-GRC oracles, keeping the hardware state aligned
with the game's prepared list. -/
def itsrTranslate (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpec' core) (StateT (HwState gp core) (OracleComp (itsrWorldSpec core)))
  | .inl () => do
      let Prep ← StateT.lift (liftM ((romSpec core + itsrOracleSpec core).query (.inr (.inl ()))))
      let hst ← StateT.lift (embed core (itsrOracleSpec core) (prepareAll core sk Prep))
      set hst
      return hst
  | .inr msg => do
      let hst ← get
      -- a dead sample standing in for the signer's `Opt`; it keeps the simulation of the
      -- fresh-seed joint game syntactically exact
      let _Opt ← StateT.lift (embed core (itsrOracleSpec core) ($ᵗ core.Opt))
      let hit ← StateT.lift (liftM ((romSpec core + itsrOracleSpec core).query
        (.inr (.inr (pk.pkSeed, pk.pkRoot, msg)))))
      match hit with
      | none => return (none, hst)
      | some (R, y, i, I') =>
          let parts := splitDigest gp.params.toParams y
          let forsSig ← StateT.lift (embed core (itsrOracleSpec core)
            (forsSign core sk parts.forsInstance parts.md))
          let σ : SignatureCore gp.params.toParams core := ⟨R, forsSig, hst[i].htSig⟩
          let fresh ← StateT.lift (embed core (itsrOracleSpec core) (prepare core sk I'))
          set (hst.set i fresh)
          return (some σ, hst.set i fresh)

/-- **Reduction B₂**: the ITSR-GRC adversary. The game's initial prepared list `Prep₀` becomes
the initial hardware state by pre-signing its instances; every `Boot` of the forgery adversary
becomes a `Reset`. -/
noncomputable def itsrReduction (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L where
  main Prep₀ := do
    let (pk, sk) ← embed core (itsrOracleSpec core) (keygen core)
    let hst₀ ← embed core (itsrOracleSpec core) (prepareAll core sk Prep₀)
    let ((msg, σ), _) ←
      (simulateQ (ambientImpl core (itsrOracleSpec core) (σ := HwState gp core) + itsrTranslate core pk sk)
        (adv.main pk hst₀)).run hst₀
    return (σ.randomness, (pk.pkSeed, pk.pkRoot, msg))

end SphincsG.HW
