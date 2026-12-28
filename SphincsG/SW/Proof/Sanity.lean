import SphincsG.SW.Proof.Internalize.Soundness
import SphincsG.SW.Proof.GrindPure

/-!
# Sanity: soundness in the random-oracle model of the argument's oracle is satisfiable

The security statement reads soundness of the argument system under
`fixedArgRuntime core aSpec f` (`Scheme.lean`): the scheme's hash functions are the
fixed functions `f`, the argument's oracle is a random oracle. This file checks that the notion
is satisfiable there, together with completeness: the non-succinct argument
`recomputeGrind core aSpec f`, whose verifier recomputes the grind with `f` and ignores both
the proof and the argument's oracle, has soundness advantage zero against every adversary and is
complete (`soundAdvantage_recomputeGrind`, `complete_recomputeGrind`).

A succinct argument for the same language, sound in the random-oracle model of its own oracle,
is what the scheme deploys.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]

/-- The non-succinct argument for the first-hit language under `f`, as an argument system with
an oracle it never queries: the verifier recomputes the grind with `f`, proofs are empty. -/
def recomputeGrind (f : HashFns core) :
    NIArg (romSpec core) aSpec (GrindStatement gp core) Unit where
  prove _ := pure ()
  verify x _ := pure (grindLangPure core f x)

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- **The soundness notion of the security statement is satisfiable:** the recompute argument
has soundness advantage zero for `grindLang` under `fixedArgRuntime core aSpec f`, against every
adversary. -/
theorem soundAdvantage_recomputeGrind (f : HashFns core)
    (adv : (recomputeGrind core aSpec f).SoundnessAdversary) :
    (recomputeGrind core aSpec f).soundAdvantage (grindLang core) (fixedArgRuntime core aSpec f)
      adv = 0 := by
  rw [NIArg.soundAdvantage, fixedArgRuntime, argRuntime_evalDist_eq, roInImpl_soundExperiment]
  change (fixedRuntime core f).evalDist _ _ = 0
  rw [fixedRuntime_evalDist]
  have h : simulateQ (fixedImpl core f) (do
      let z ← (simulateQ (roInImpl core aSpec) adv.main).run ∅
      let v ← liftComp ((simulateQ aSpec.randomOracle
        ((recomputeGrind core aSpec f).verify z.1.1 z.1.2)).run z.2) (romSpec core)
      let inLang ← grindLang core z.1.1
      pure (v.1 && !inLang)) =
      simulateQ (fixedImpl core f) ((simulateQ (roInImpl core aSpec) adv.main).run ∅) >>=
        fun _ => pure false := by
    simp only [recomputeGrind, simulateQ_bind, simulateQ_pure, StateT.run_pure, liftComp_pure,
      simulateQ_fixedImpl_grindLang, pure_bind]
    refine bind_congr fun z => ?_
    simp [Bool.and_not_self]
  rw [h, ← prEvent_eq_evalDist_singleton]
  simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_pure]
  simp

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The recompute argument is complete for `grindLang` under `fixedArgRuntime core aSpec f`. -/
theorem complete_recomputeGrind (f : HashFns core) :
    (recomputeGrind core aSpec f).Complete (grindLang core) (fixedArgRuntime core aSpec f) :=
  fun x => by
  rw [fixedArgRuntime, argRuntime_evalDist_eq]
  change (fixedRuntime core f).evalDist _ _ = 0
  rw [fixedRuntime_evalDist]
  have h : simulateQ (fixedImpl core f) ((simulateQ (roInImpl core aSpec)
      ((recomputeGrind core aSpec f).completenessFailure (grindLang core) x)).run' ∅) =
      (pure false : ProbComp Bool) := by
    unfold NIArg.completenessFailure
    simp only [recomputeGrind, simulateQ_bind, simulateQ_pure, liftComp_pure, pure_bind,
      StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
    rw [roInImpl, QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_left,
      simulateQ_liftTarget, simulateQ_id', liftM_run_StateT', liftM_self]
    simp [simulateQ_fixedImpl_grindLang, Bool.and_not_self]
  rw [h, ← prEvent_eq_evalDist_singleton]
  simp only [prEvent_pure]
  simp

end SphincsG.SW.Proof
