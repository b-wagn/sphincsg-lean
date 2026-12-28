import SphincsG.SW.Proof.Pure.Common
import SphincsG.SW.Proof.Pure.Reductions.ForsHt

/-!
# Faithfulness of B₃ (software-assisted): the FORS-HT game with `B₃` is the joint game's marginal

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

Port of the hardware-only `SphincsG.HW.Proof.Faithful.ForsHt` to the three-oracle protocol
(`Boot`, `Sig₀`, `Sig₁`). The FORS-HT experiment with `forsHtReductionPure core arg adv` nests the
game's oracles around `B₃`'s translation; composing and flattening gives a handler on
`HwStateSW × ForsHt.Log`, onto which the fresh-seed joint handler projects by
`projF s = (s.hst, (s.ht, s.fs))`.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- Projection of the joint state onto `B₃`'s state paired with the game's log. -/
def projF (s : JStateSW gp core) : HwStateSW gp core × ForsHt.Log gp core :=
  (s.hst, (s.ht, s.fs))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [DecidableEq core.Y] in
@[simp] lemma projF_seedUpd (s : JStateSW gp core) (Opt : core.Opt) (msg : List Byte)
    (W : core.W) :
    projF core (seedUpdSW core s Opt msg W) = projF core s := by simp [projF]

/-- The composed, flattened handler: `B₃`'s translation under the FORS-HT oracles. -/
noncomputable abbrev fhComposed (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwStateSW gp core × ForsHt.Log gp core) (OracleComp (romSpec core))) :=
  QueryImpl.flattenStateT
    (composeStateT
      (HAdd.hAdd (ambientImpl core (ForsHt.oracleSpec core) (σ := HwStateSW gp core))
        (fhsTranslatePure core arg pk))
      ((romSpec core).passthrough + ForsHt.oracles (spec := romSpec core) core sk))

/-- The joint handler of the fresh-seed world, with the ambient passthrough. -/
noncomputable abbrev jHandlerWSW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateSW gp core) (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + jImplWSW core arg pk sk

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The pre-signing fold of `jImplWithSW`'s `Boot` is the fold of `HtSign` oracle calls on the log
component of the state, the other components untouched. -/
theorem jBootFold_run_exact (sk : SecretKeyCore core) :
    ∀ {n : ℕ} (Isf : Fin n → ForsInstance gp.params.toParams) (s : JStateSW gp core),
    (Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk (Isf i))
        modify fun s => { s with ht := s.ht ++ [(Isf i, σ)] }
        pure σ : StateT (JStateSW gp core) (OracleComp (romSpec core)) _)).run s =
      (fun p : Vector (GeneralHypertree.Signature gp.slh core) n × ForsHt.Log gp core =>
        (p.1, { s with ht := p.2.1, fs := p.2.2 })) <$>
        (Vector.ofFnM fun i => ForsHt.oracles (spec := romSpec core) core sk (.inl (Isf i))).run
          (s.ht, s.fs)
  | 0, Isf, s => by simp
  | n + 1, Isf, s => by
      rw [Vector.ofFnM_succ', Vector.ofFnM_succ']
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
        ForsHt.oracles, liftM_run_StateT',monadLift_self, bind_assoc,
        pure_bind, map_bind, map_pure]
      refine bind_congr fun σ => ?_
      rw [jBootFold_run_exact sk (fun i => Isf i.succ)]
      simp only [bind_map_left]
      rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] [DecidableEq core.Y] [SampleableType core.Y] in
/-- Ambient queries pass through on both sides. -/
theorem fh_step_amb (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core).Domain) (s : JStateSW gp core) :
    Prod.map id (projF core) <$> (jHandlerWSW core arg pk sk (.inl t)).run s =
      (fhComposed core arg pk sk (.inl t)).run (projF core s) := by
  simp only [jHandlerWSW, fhComposed, QueryImpl.add_apply_inl, QueryImpl.flattenStateT,
    StateT.run_mk, composeStateT_run, ambientImpl, StateT.run_lift, simulateQ_bind,
    simulateQ_pure, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
    QueryImpl.id'_apply, liftM_run_StateT', StateT.run_bind, StateT.run_pure]
  simp [projF]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] [DecidableEq core.Y] [SampleableType core.Y] in
/-- The `Boot` step. -/
theorem fh_step_boot (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (s : JStateSW gp core) :
    Prod.map id (projF core) <$> (jHandlerWSW core arg pk sk (.inr (.inl ()))).run s =
      (fhComposed core arg pk sk (.inr (.inl ()))).run (projF core s) := by
  simp only [jHandlerWSW, fhComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    jImplWSW, jImplWithSW, fhsTranslatePure, fhBoot, QueryImpl.flattenStateT, StateT.run_mk,
    composeStateT_run, projF]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, StateT.run_set,
    bind_assoc, pure_bind, map_bind, map_pure, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
    QueryImpl.add_apply_inr, simulateQ_liftTarget, simulateQ_id', liftM_run_StateT',
    simulateQ_add_embed, monadLift_self, SphincsG.simulateQ_ofFnM]
  refine bind_congr fun Is => ?_
  rw [jBootFold_run_exact core sk (fun i => Is[i]) s]
  simp only [bind_map_left]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] [DecidableEq core.Y] [SampleableType core.Y] in
/-- The `Sig₀` step. -/
theorem fh_step_sig0 (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JStateSW gp core) :
    Prod.map id (projF core) <$> (jHandlerWSW core arg pk sk (.inr (.inr (.inl msg)))).run s =
      (fhComposed core arg pk sk (.inr (.inr (.inl msg)))).run (projF core s) := by
  simp only [jHandlerWSW, fhComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    jImplWSW, jImplWithSW, fhsTranslatePure, fhSeed, QueryImpl.flattenStateT, StateT.run_mk,
    composeStateT_run, jSeedWSW]
  rcases hp : s.hst.pending with _ | ⟨m, W₀⟩
  · simp [projF, hp]
    simp only [simulateQ_add_embed, simulateQ_liftTarget, simulateQ_id',
      liftM_run_StateT', monadLift_self, bind_assoc, pure_bind, map_bind, map_pure]
    simp [map_eq_bind_pure_comp]
  · simp [projF, hp]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] [SampleableType core.Y] [DecidableEq core.Y] in
/-- The `Sig₁` step. -/
theorem fh_step_sig1 (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (p₂ : ℕ × Pf)
    (s : JStateSW gp core) :
    Prod.map id (projF core) <$> (jHandlerWSW core arg pk sk (.inr (.inr (.inr p₂)))).run s =
      (fhComposed core arg pk sk (.inr (.inr (.inr p₂)))).run (projF core s) := by
  obtain ⟨ctr, π⟩ := p₂
  simp only [jHandlerWSW, fhComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    jImplWSW, jImplWithSW, fhsTranslatePure, fhPrepare, QueryImpl.flattenStateT, StateT.run_mk,
    composeStateT_run]
  rcases hp : s.hst.pending with _ | ⟨m, W⟩
  · simp [projF, hp]
  · simp only [projF]
    by_cases hc : ctr < gp.params.L
    · by_cases hv : arg.verify ⟨W, m, pk, insts s.hst.prep, ctr⟩ π
      · simp only [hp, hc, hv, ite_true, StateT.run_bind, StateT.run_lift, StateT.run_get,
          bind_assoc, pure_bind, map_bind, simulateQ_bind, simulateQ_liftTarget,
          simulateQ_id', liftM_run_StateT', simulateQ_add_embed, monadLift_self]
        refine bind_congr fun hit => ?_
        rcases hit with _ | ⟨_, i, R, digest⟩
        · simp [projF]
        · simp only [pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
            QueryImpl.add_apply_inr, simulateQ_add_embed, simulateQ_liftTarget, simulateQ_id',
            liftM_run_StateT', monadLift_self, ForsHt.oracles, StateT.run_bind, StateT.run_lift,
            StateT.run_modify, StateT.run_pure, StateT.run_set, map_bind, map_pure]
          refine bind_congr fun I' => ?_
          refine bind_congr fun forsSig => ?_
          refine bind_congr fun σHT' => ?_
          simp [projF]
      · simp [projF, hp, hc, hv]
    · simp [projF, hp, hc]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] [SampleableType core.Y] [DecidableEq core.Y] in
/-- All queries project. -/
theorem fh_step (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : JStateSW gp core) :
    Prod.map id (projF core) <$> (jHandlerWSW core arg pk sk t).run s =
      (fhComposed core arg pk sk t).run (projF core s) := by
  rcases t with t | t | msg | p₂
  · exact fh_step_amb core arg pk sk t s
  · exact fh_step_boot core arg pk sk s
  · exact fh_step_sig0 core arg pk sk msg s
  · exact fh_step_sig1 core arg pk sk p₂ s

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.toParams.m)] in
/-- **B₃ is faithful (syntactic form).** -/
theorem fh_experiment_eq (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) :
    ForsHt.experiment core (forsHtReductionPure core arg adv) =
      (fun b : Bool × Bool × Bool => b.2.2) <$> jointExperimentWSW core arg adv := by
  unfold ForsHt.experiment jointExperimentWSW jointExperimentWithSW
  simp only [forsHtReductionPure, map_bind, map_pure, simulateQ_bind, simulateQ_pure,
    simulateQ_add_embed, QueryImpl.passthrough_add, simulateQ_liftTarget, simulateQ_id',
    StateT.run_bind, liftM_run_StateT', monadLift_self, bind_assoc, pure_bind]
  refine bind_congr fun pksk => ?_
  rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT]
  have h := map_run_simulateQ_eq_of_query_map_eq _ _ (projF core) (fh_step core arg pksk.1 pksk.2)
    (withBootPure core arg adv pksk.1) (jInitSW core)
  simp only [fhComposed, jHandlerWSW, QueryImpl.passthrough_add] at h
  rw [show ((⟨dummyHst core, none⟩ : HwStateSW gp core), (([], []) : ForsHt.Log gp core)) =
    projF core (jInitSW core) from rfl, ← h]
  simp only [Functor.map_map, bind_map_left]
  refine bind_congr fun x => ?_
  simp [projF, winBitsSW]

open MeasureTheory in
omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₃ is faithful.** -/
theorem fh_advantage_eq (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (rt : ProbCompRuntime (OracleComp (romSpec core))) :
    ForsHt.advantage core rt (forsHtReductionPure core arg adv) =
      rt.evalDist (jointExperimentWSW core arg adv) {b | b.2.2 = true} := by
  unfold ForsHt.advantage
  rw [fh_experiment_eq]
  have hset : ({b | b.2.2 = true} : Set (Bool × Bool × Bool)) =
      (fun b : Bool × Bool × Bool => b.2.2) ⁻¹' {true} := rfl
  rw [hset, rt.evalDist_map _ Measurable.of_discrete, Measure.map_apply
    Measurable.of_discrete MeasurableSet.of_discrete]

end SphincsG.SW.Proof
