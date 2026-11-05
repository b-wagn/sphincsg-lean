import SphincsG.HW.Statements.Reductions
import SphincsG.SW.Scheme.SphincsGSW
import SphincsG.SW.Model.Unforgeability

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- The scheme's hardware oracle specification in the software-assisted game. -/
abbrev hwSpecSW :=
  WSSHS.hwSpec (List Byte) (HwState gp core) core.W (ℕ × Pf) (Msg₃ gp core) (HwStateSW gp core)

/-- The software-assisted scheme with the hybrid second move. -/
def schemeHyb (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) :
    WSSHS (OracleComp (romSpec core)) (List Byte) (PublicKeyCore core) (SecretKeyCore core)
      (SignatureCore gp.params.toParams core) (HwStateSW gp core) (HwState gp core)
      (SwState gp core) (Session gp core) core.W (ℕ × Pf) (Msg₃ gp core) where
  keygen := keygen core
  hwBoot := hwBoot core
  swBoot := swBoot core
  hwSign₀ := hwSign₀ core
  swSign₀ := swSign₀ core arg
  hwSign₁ := hwSign₁Hybrid core arg
  swSign₁ := swSign₁ core
  verify := verify core

/-- Run a program of the forgery game's world inside a reduction's world
`(romSpec core + X) + hwSpecSW`, forwarding every query unchanged. -/
def embedHwSW {κ : Type} (X : OracleSpec κ) {α : Type}
    (oa : OracleComp (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)) α) :
    OracleComp ((romSpec core + X) + hwSpecSW (gp := gp) core (Pf := Pf)) α :=
  simulateQ (fun t => match t with
    | .inl t => liftM (((romSpec core + X) + hwSpecSW (gp := gp) core (Pf := Pf)).query
        (.inl (.inl t)))
    | .inr t => liftM (((romSpec core + X) + hwSpecSW (gp := gp) core (Pf := Pf)).query
        (.inr t))) oa

/-- The hybrid scheme with `PRF_msg` replaced by the function oracle. -/
def schemeOracleSeedSW (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) :
    WSSHS (OracleComp (prfWorldSpec core)) (List Byte) (PublicKeyCore core) (SecretKeyCore core)
      (SignatureCore gp.params.toParams core) (HwStateSW gp core) (HwState gp core)
      (SwState gp core) (Session gp core) core.W (ℕ × Pf) (Msg₃ gp core) where
  keygen := embed core (prfSpec core) (keygen core)
  hwBoot sk := embed core (prfSpec core) (hwBoot core sk)
  swBoot pk bm := embed core (prfSpec core) (swBoot core pk bm)
  hwSign₀ sk hst msg :=
    hwSign₀With core (fun msg => seedOracle core msg) sk hst msg
  swSign₀ sst msg p₁ := embed core (prfSpec core) (swSign₀ core arg sst msg p₁)
  hwSign₁ sk hst p₂ := embed core (prfSpec core) (hwSign₁Hybrid core arg sk hst p₂)
  swSign₁ sess p₃ := embed core (prfSpec core) (swSign₁ core sess p₃)
  verify pk msg σ := embed core (prfSpec core) (verify core pk msg σ)

/-- The software-assisted forgery game in the PRF distinguisher's world. -/
def prfWorldGameSW (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) :
    OracleComp (prfWorldSpec core) Bool :=
  WSSHS.forgeExperiment (scheme := schemeOracleSeedSW core arg)
    ⟨fun pk bm hst => embedHwSW core (prfSpec core) (adv.main pk bm hst)⟩

/-- **Reduction B₁**: the PRF distinguisher. It simulates the scheme's hash oracles lazily from
the initial cache `c` (the empty cache in the random-oracle model, the total cache of the hash
functions in the fixed-function model, see `Scheme/Runtime.lean`). -/
def prfReductionSW (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (c : (hashSpec core).QueryCache) :
    PRFScheme.PRFAdversary (core.Opt × List Byte) core.W :=
  (simulateQ (prfSimImpl core) (prfWorldGameSW core arg adv)).run' c

/-- The adversary preceded by the initial `Boot` of the forgery game, issued through the hardware
oracle interface so that the boot state flows through the handler. -/
def withBootSW (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (pk : PublicKeyCore core) :
    OracleComp (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (List Byte × SignatureCore gp.params.toParams core) := do
  let (bm, hst₀) ← liftM ((romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).query (.inr (.inl ())))
  adv.main pk bm hst₀

end SphincsG.SW
