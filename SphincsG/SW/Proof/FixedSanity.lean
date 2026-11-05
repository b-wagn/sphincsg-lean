import SphincsG.SW.Proof.Replay
import SphincsG.SW.Statements.Assumptions.ArgSoundness

/-!
# Sanity: the soundness notion is satisfiable under a fixed instantiation

The decomposition reads soundness of the argument system under the fixed-function runtime
`fixedRuntime core f` (`Scheme/Runtime.lean`), for the language `grindLang` of first hits. This
file checks that the notion is satisfiable there, i.e. that the summand `Adv^sound(S(A))` of the
security statement is not vacuous the way its random-oracle reading is (`Proof/Main.lean`):

* under `f`, the language program `grindLang` is a pure predicate `grindLangPure core f`
  (`simulateQ_fixedImpl_grindLang`): the grind evaluated with the functions `f`;
* the non-succinct argument `recomputeGrind core f` whose verifier recomputes that predicate
  (and whose proofs are empty) has soundness advantage zero against every adversary and is
  complete, both under `fixedRuntime core f` (`soundAdvantage_recomputeGrind`,
  `complete_recomputeGrind`).

A succinct argument for the same circuit is what the scheme deploys; its soundness under `f` is
the named-reduction assumption of the security statement (`Statements/Security.lean`).
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### The grind as a pure function of `f` -/

/-- One grinding attempt evaluated with the fixed functions `f` (cf. `grindStep`). -/
def grindStepPure (f : HashFns core) (pk : PublicKeyCore core) (Is : Instances gp)
    (msg : List Byte) (W : core.W) (ctr : ℕ) :
    core.Y × Bytes gp.params.toParams.m × Option (Fin gp.params.B) :=
  let R := f (.inr (W, ctr))
  let digest := f (.inl (.hmsg R pk.pkSeed pk.pkRoot msg))
  (R, digest, Is.findSlot (splitDigest gp.params.toParams digest).forsInstance)

/-- The grind from counter `ctr` with `fuel` attempts, evaluated with `f` (cf. `grindFrom`). -/
def grindFromPure (f : HashFns core) (pk : PublicKeyCore core) (Is : Instances gp)
    (msg : List Byte) (W : core.W) :
    (ctr fuel : ℕ) → Option (ℕ × Fin gp.params.B × core.Y × Bytes gp.params.toParams.m)
  | _, 0 => none
  | ctr, fuel + 1 =>
      match grindStepPure core f pk Is msg W ctr with
      | (R, digest, some i) => some (ctr, i, R, digest)
      | (_, _, none) => grindFromPure f pk Is msg W (ctr + 1) fuel

/-- The language of first hits under `f`, as a pure predicate (cf. `grindLang`). -/
def grindLangPure (f : HashFns core) (x : GrindStatement gp core) : Bool :=
  match grindFromPure core f x.pk x.insts x.msg x.W 0 gp.params.L with
  | some (ctr, _, _, _) => decide (ctr = x.ctr)
  | none => false

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H_msg` as a primitive query of the scheme's world. -/
theorem hmsg_eq'' (R : core.Y) (s : core.PkSeed) (t : core.Y) (msg : List Byte) :
    (PublicHash.hmsg core R s t msg : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (.inl (.hmsg R s t msg)))) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A hash query simulated by `fixedImpl core f` is answered by `f`. -/
theorem simulateQ_fixedImpl_query (f : HashFns core) (t : (hashSpec core).Domain) :
    simulateQ (fixedImpl core f) (liftM ((romSpec core).query (.inr t))) = pure (f t) := by
  rw [simulateQ_spec_query]
  simp [fixedImpl]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_fixedImpl_grindStep (f : HashFns core) (pk : PublicKeyCore core)
    (Is : Instances gp) (msg : List Byte) (W : core.W) (ctr : ℕ) :
    simulateQ (fixedImpl core f) (grindStep core pk Is msg W ctr) =
      pure (grindStepPure core f pk Is msg W ctr) := by
  simp only [grindStep, hgrind_eq, hmsg_eq'', simulateQ_bind, simulateQ_pure]
  rw [simulateQ_fixedImpl_query, pure_bind, simulateQ_fixedImpl_query, pure_bind]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_fixedImpl_grindFrom (f : HashFns core) (pk : PublicKeyCore core)
    (Is : Instances gp) (msg : List Byte) (W : core.W) :
    ∀ ctr fuel, simulateQ (fixedImpl core f) (grindFrom core pk Is msg W ctr fuel) =
      pure (grindFromPure core f pk Is msg W ctr fuel)
  | _, 0 => by simp [grindFrom, grindFromPure]
  | ctr, fuel + 1 => by
      simp only [grindFrom, grindFromPure, simulateQ_bind, simulateQ_fixedImpl_grindStep,
        pure_bind]
      rcases grindStepPure core f pk Is msg W ctr with ⟨R, digest, _ | i⟩
      · exact simulateQ_fixedImpl_grindFrom f pk Is msg W (ctr + 1) fuel
      · simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **Under `f`, the language program is the pure predicate `grindLangPure`.** -/
theorem simulateQ_fixedImpl_grindLang (f : HashFns core) (x : GrindStatement gp core) :
    simulateQ (fixedImpl core f) (grindLang core x) = pure (grindLangPure core f x) := by
  simp only [grindLang, grind, grindLangPure, simulateQ_bind, simulateQ_fixedImpl_grindFrom,
    pure_bind]
  rcases grindFromPure core f x.pk x.insts x.msg x.W 0 gp.params.L with _ | ⟨ctr, i, R, d⟩ <;> simp

/-! ### The recompute argument for the language of first hits -/

/-- The non-succinct argument for the first-hit language under `f`: the verifier recomputes the
grind with `f`, proofs are empty. -/
def recomputeGrind (f : HashFns core) :
    NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Unit where
  prove _ := pure ()
  verify x _ := grindLangPure core f x

/-- **The soundness notion of the security statement is satisfiable:** the recompute argument
has soundness advantage zero for `grindLang` under `fixedRuntime core f`, against every
adversary. -/
theorem soundAdvantage_recomputeGrind (f : HashFns core)
    (adv : (recomputeGrind core f).SoundnessAdversary) :
    (recomputeGrind core f).soundAdvantage (grindLang core) (fixedRuntime core f) adv = 0 := by
  have h : simulateQ (fixedImpl core f) ((recomputeGrind core f).soundExperiment (grindLang core)
      adv) = simulateQ (fixedImpl core f) adv.main >>= fun _ => pure false := by
    simp only [NIArg.soundExperiment, recomputeGrind, simulateQ_bind,
      simulateQ_fixedImpl_grindLang, pure_bind, simulateQ_pure]
    refine bind_congr fun xπ => ?_
    simp [Bool.and_not_self]
  rw [NIArg.soundAdvantage, fixedRuntime_evalDist, h]
  simp only [evalDist_apply_singleton, probOutput_bind_eq_tsum, probOutput_pure]
  simp

/-- The recompute argument is complete for `grindLang` under `fixedRuntime core f`. -/
theorem complete_recomputeGrind (f : HashFns core) :
    (recomputeGrind core f).Complete (grindLang core) (fixedRuntime core f) := fun x => by
  have h : simulateQ (fixedImpl core f) ((recomputeGrind core f).completenessFailure
      (grindLang core) x) = (pure false : ProbComp Bool) := by
    simp only [NIArg.completenessFailure, recomputeGrind, simulateQ_bind,
      simulateQ_fixedImpl_grindLang, pure_bind, simulateQ_pure]
    simp [Bool.and_not_self]
  rw [fixedRuntime_evalDist, h]
  simp only [evalDist_apply_singleton, probOutput_pure]
  simp

end SphincsG.SW.Proof
