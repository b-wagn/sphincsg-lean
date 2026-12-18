import SphincsG.HW.Statements.Reductions
import SphincsG.SW.Scheme.SphincsGSW

/-!
# Reductions of the software-assisted scheme: common tools and the PRF distinguisher `B₁`

The forger `A` against `scheme core aSpec arg` lives in the world `romSpec core + aSpec` and
queries the argument's random oracle. The games of PRF_msg, ITSR-GRCS and FORS-HT do not have
that oracle, so the reductions `B₁`, `B₂`, `B₃` **simulate the argument's oracle themselves**, by
lazy sampling, and run the verifier on the table they have sampled:

* `ambientArgImpl X`: the ambient part of a reduction living in the world `romSpec core + X`.
  The forger's queries to the scheme's oracles are forwarded; its queries to the argument's
  oracle are answered from the lazily sampled table, which is part of the reduction's state;
* `lazyVerify X arg x π`: the verifier's verdict on `(x, π)`, evaluated on the same table.

This file also defines the PRF distinguisher:

* `schemeOracleSeedSW arg`: the hybrid scheme (the second move signs the actual first hit,
  `hwSign₁Hybrid`) with `PRF_msg` replaced by the function oracle of the PRF game;
* `prfReductionSW arg A c` (**reduction B₁**): run the forgery game of that scheme with `A`,
  answering the argument's oracle by lazy sampling and the scheme's hash oracles from the initial
  cache `c` (the total cache of the hash functions in the fixed-function model, see
  `Scheme/Runtime.lean`).

`B₁` is a whole game, so its argument oracle is interpreted on the game (`prfArgImpl`); `B₂` and
`B₃` translate the hardware oracles one by one and carry the table in their state
(`ambientArgImpl`). Both are the same lazy sampling.

`B₂` and `B₃` are in `Statements/Reductions/{Itsr,ForsHt}.lean`, the soundness adversary `S` in
`Statements/Reductions/Soundness.lean`.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

open SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-! ### The argument's oracle inside a reduction -/

/-- The ambient part of a reduction in the world `romSpec core + X`: queries to the scheme's
oracles are forwarded, queries to the argument's oracle are answered from the lazily sampled
table (second state component), sampling fresh entries with the uniform-sampling oracle. -/
def ambientArgImpl {κ' : Type} (X : OracleSpec κ') {σ : Type} :
    QueryImpl (romSpec core + aSpec)
      (StateT (σ × aSpec.QueryCache) (OracleComp (romSpec core + X)))
  | .inl t => StateT.lift (liftM ((romSpec core + X).query (.inl t)))
  | .inr t => StateT.mk fun s => do
      let r ← embed core X (liftComp ((aSpec.randomOracle t).run s.2) (romSpec core))
      return (r.1, (s.1, r.2))

/-- The verifier's verdict on the statement `x` and the proof `π`, evaluated by a reduction on
its lazily sampled table of the argument's oracle (second state component). -/
def lazyVerify {κ' : Type} (X : OracleSpec κ') {σ : Type}
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) (x : GrindStatement gp core)
    (π : Pf) : StateT (σ × aSpec.QueryCache) (OracleComp (romSpec core + X)) Bool :=
  StateT.mk fun s => do
    let r ← embed core X
      (liftComp ((simulateQ aSpec.randomOracle (arg.verify x π)).run s.2) (romSpec core))
    return (r.1, (s.1, r.2))

/-! ### The PRF distinguisher `B₁` -/

/-- Run a program of the scheme's world with the argument's oracle in the PRF distinguisher's
world with the argument's oracle, forwarding every query unchanged. -/
def embedPrfArg {α : Type} (x : OracleComp (romSpec core + aSpec) α) :
    OracleComp (prfWorldSpec core + aSpec) α :=
  simulateQ (fun t => match t with
    | .inl t => liftM ((prfWorldSpec core + aSpec).query (.inl (.inl t)))
    | .inr t => liftM ((prfWorldSpec core + aSpec).query (.inr t))) x

/-- Run a program of the PRF distinguisher's world in that world extended by the argument's
oracle, forwarding every query unchanged. -/
def embedPrfLeft {α : Type} (x : OracleComp (prfWorldSpec core) α) :
    OracleComp (prfWorldSpec core + aSpec) α :=
  simulateQ (fun t => liftM ((prfWorldSpec core + aSpec).query (.inl t))) x

/-- Run a forger (scheme oracles, argument's oracle, hardware oracles) in the PRF
distinguisher's world, forwarding every query unchanged. -/
def embedHwPrfArg {α : Type}
    (oa : OracleComp ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)) α) :
    OracleComp ((prfWorldSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)) α :=
  simulateQ (fun t => match t with
    | .inl (.inl t) => liftM (((prfWorldSpec core + aSpec) +
        hwSpecSW (gp := gp) core (Pf := Pf)).query (.inl (.inl (.inl t))))
    | .inl (.inr t) => liftM (((prfWorldSpec core + aSpec) +
        hwSpecSW (gp := gp) core (Pf := Pf)).query (.inl (.inr t)))
    | .inr t => liftM (((prfWorldSpec core + aSpec) +
        hwSpecSW (gp := gp) core (Pf := Pf)).query (.inr t))) oa

/-- The hybrid scheme (second move `hwSign₁Hybrid`) with `PRF_msg` replaced by the function
oracle. -/
def schemeOracleSeedSW (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) :
    WSSHS (OracleComp (prfWorldSpec core + aSpec)) (List Byte) (PublicKeyCore core)
      (SecretKeyCore core) (SignatureCore gp.params.toParams core) (HwStateSW gp core)
      (HwState gp core) (SwState gp core) (Session gp core) core.W (ℕ × Pf) (Msg₃ gp core) where
  keygen := embedPrfArg core aSpec (scheme core aSpec arg).keygen
  hwBoot sk := embedPrfArg core aSpec ((scheme core aSpec arg).hwBoot sk)
  swBoot pk bm := embedPrfArg core aSpec ((scheme core aSpec arg).swBoot pk bm)
  hwSign₀ sk hst msg :=
    embedPrfLeft core aSpec (hwSign₀With core (fun msg => seedOracle core msg) sk hst msg)
  swSign₀ sst msg p₁ := embedPrfArg core aSpec (swSign₀ core aSpec arg sst msg p₁)
  hwSign₁ sk hst p₂ := embedPrfArg core aSpec (hwSign₁Hybrid core aSpec arg sk hst p₂)
  swSign₁ sess p₃ := embedPrfArg core aSpec ((scheme core aSpec arg).swSign₁ sess p₃)
  verify pk msg σ := embedPrfArg core aSpec ((scheme core aSpec arg).verify pk msg σ)

/-- The forgery game of the hybrid scheme in the PRF distinguisher's world. -/
def prfWorldGameSW (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    OracleComp (prfWorldSpec core + aSpec) Bool :=
  WSSHS.forgeExperiment (scheme := schemeOracleSeedSW core aSpec arg)
    ⟨fun pk bm hst => embedHwPrfArg core aSpec (adv.main pk bm hst)⟩

/-- The argument's oracle answered by lazy sampling inside the PRF distinguisher's world. -/
def prfArgImpl :
    QueryImpl (prfWorldSpec core + aSpec)
      (StateT aSpec.QueryCache (OracleComp (prfWorldSpec core)))
  | .inl t => StateT.lift (liftM ((prfWorldSpec core).query t))
  | .inr t => StateT.mk fun a =>
      embed core (prfSpec core) (liftComp ((aSpec.randomOracle t).run a) (romSpec core))

/-- **Reduction B₁**: the PRF distinguisher. It runs the forgery game of the hybrid scheme whose
grind seed comes from its function oracle, answers the argument's oracle by lazy sampling, and
simulates the scheme's hash oracles lazily from the initial cache `c`. -/
def prfReductionSW (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (c : (hashSpec core).QueryCache) :
    PRFScheme.PRFAdversary (core.Opt × List Byte) core.W :=
  (simulateQ (prfSimImpl core)
    ((simulateQ (prfArgImpl core aSpec) (prfWorldGameSW core aSpec arg adv)).run' ∅)).run' c

/-- The forger preceded by the initial `Boot` of the forgery game, issued through the hardware
oracle interface so that the boot state flows through the handler. -/
def withBootSW (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (pk : PublicKeyCore core) :
    OracleComp ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf))
      (List Byte × SignatureCore gp.params.toParams core) := do
  let (bm, hst₀) ← liftM (((romSpec core + aSpec) +
    hwSpecSW (gp := gp) core (Pf := Pf)).query (.inr (.inl ())))
  adv.main pk bm hst₀

end SphincsG.SW
