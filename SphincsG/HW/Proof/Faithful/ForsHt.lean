import SphincsG.HW.Proof.Common

/-!
# Faithfulness of B₃: the FORS-HT game with `B₃` is the joint game's FORS-HT marginal

As for `B₂`, the FORS-HT experiment with `forsHtReduction adv` nests the game's oracles around
`B₃`'s translation; composing and flattening gives a handler on `FhState × ForsHt.Log`, onto
which the fresh-seed joint handler `jImplW` projects by `projF s = (s.hst, (s.ht, s.fs))`. Here
the initial states already correspond and the final verification coincides, so the two
experiments are equal as programs.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.Proof

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- Projection of the joint state onto `B₃`'s state paired with the game's log. -/
def projF (s : JState gp core) : FhState core × ForsHt.Log gp core :=
  (s.hst, (s.ht, s.fs))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
@[simp] lemma projF_seedUpd (s : JState gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    projF core (seedUpd core s Opt msg W) = projF core s := by simp [projF]

/-- The composed, flattened handler: `B₃`'s translation under the FORS-HT oracles. -/
noncomputable abbrev fhComposed (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpec' core)
      (StateT (FhState core × ForsHt.Log gp core) (OracleComp (romSpec core))) :=
  QueryImpl.flattenStateT
    (composeStateT
      (HAdd.hAdd (ambientImpl core (ForsHt.oracleSpec core) (σ := FhState core))
        (fhTranslate core pk))
      ((romSpec core).passthrough + ForsHt.oracles (spec := romSpec core) core sk))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The pre-signing fold of `jImpl`'s `Boot` is the fold of `HtSign` oracle calls on the log
component of the state, the other components untouched. -/
theorem jBootFold_run_exact (sk : SecretKeyCore core) :
    ∀ {n : ℕ} (Isf : Fin n → ForsInstance gp.params.toParams) (s : JState gp core),
    (Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk (Isf i))
        modify fun s => { s with ht := s.ht ++ [(Isf i, σ)] }
        pure σ : StateT (JState gp core) (OracleComp (romSpec core)) _)).run s =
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

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] [SampleableType core.Y] in
/-- Ambient queries pass through on both sides. -/
theorem fh_step_amb (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core).Domain) (s : JState gp core) :
    Prod.map id (projF core) <$> (jHandlerW core pk sk (.inl t)).run s =
      (fhComposed core pk sk (.inl t)).run (projF core s) := by
  simp only [jHandlerW, fhComposed, QueryImpl.add_apply_inl, QueryImpl.flattenStateT,
    StateT.run_mk, composeStateT_run, ambientImpl, StateT.run_lift, simulateQ_bind,
    simulateQ_pure, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
    QueryImpl.id'_apply, liftM_run_StateT', StateT.run_bind, StateT.run_pure]
  simp [projF]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] [SampleableType core.Y] in
/-- The `Boot` step. -/
theorem fh_step_boot (pk : PublicKeyCore core) (sk : SecretKeyCore core) (s : JState gp core) :
    Prod.map id (projF core) <$> (jHandlerW core pk sk (.inr (.inl ()))).run s =
      (fhComposed core pk sk (.inr (.inl ()))).run (projF core s) := by
  simp only [jHandlerW, fhComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplW,
    jImplWith, fhTranslate, fhBoot, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run,
    projF]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, StateT.run_set,
    bind_assoc, pure_bind, map_bind, map_pure, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
    QueryImpl.add_apply_inr, simulateQ_liftTarget, simulateQ_id', liftM_run_StateT',
    simulateQ_add_embed, monadLift_self, simulateQ_ofFnM]
  refine bind_congr fun Is => ?_
  rw [jBootFold_run_exact core sk (fun i => Is[i]) s]
  simp only [bind_map_left]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] [DecidableEq core.Y] in
/-- The `SigUpd` step. -/
theorem fh_step_sig (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JState gp core) :
    Prod.map id (projF core) <$> (jHandlerW core pk sk (.inr (.inr msg))).run s =
      (fhComposed core pk sk (.inr (.inr msg))).run (projF core s) := by
  simp only [jHandlerW, fhComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplW,
    jImplWith, fhTranslate, fhSeed, fhPrepare, QueryImpl.flattenStateT, StateT.run_mk,
    composeStateT_run, jSeedW]
  simp only [StateT.run_bind, StateT.run_lift,StateT.run_get, StateT.run_mk, bind_assoc, pure_bind, map_bind,simulateQ_bind,simulateQ_liftTarget,
    simulateQ_id', liftM_run_StateT', simulateQ_add_embed, monadLift_self,seedUpd_hst]
  refine bind_congr fun Opt => ?_
  refine bind_congr fun W => ?_
  simp only [projF]
  refine bind_congr fun hit => ?_
  rcases hit with _ | ⟨i, R, digest⟩
  · simp [projF]
  · simp only [pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
      QueryImpl.add_apply_inr, simulateQ_add_embed, simulateQ_liftTarget, simulateQ_id',
      liftM_run_StateT', monadLift_self, ForsHt.oracles, StateT.run_bind, StateT.run_lift,
      StateT.run_modify, StateT.run_pure, StateT.run_set,map_bind, map_pure]
    refine bind_congr fun I' => ?_
    refine bind_congr fun forsSig => ?_
    refine bind_congr fun σHT' => ?_
    simp [projF]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] [DecidableEq core.Y] in
/-- All queries project. -/
theorem fh_step (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpec' core).Domain) (s : JState gp core) :
    Prod.map id (projF core) <$> (jHandlerW core pk sk t).run s =
      (fhComposed core pk sk t).run (projF core s) := by
  rcases t with t | t | msg
  · exact fh_step_amb core pk sk t s
  · exact fh_step_boot core pk sk s
  · exact fh_step_sig core pk sk msg s

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₃ is faithful (syntactic form).** -/
theorem fh_experiment_eq (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    ForsHt.experiment core (forsHtReduction core adv) =
      (fun b : Bool × Bool × Bool => b.2.2) <$> jointExperimentW core adv := by
  unfold ForsHt.experiment jointExperimentW jointExperimentWith
  simp only [forsHtReduction, map_bind, map_pure, simulateQ_bind, simulateQ_pure,
    simulateQ_add_embed, QueryImpl.passthrough_add, simulateQ_liftTarget, simulateQ_id',
    StateT.run_bind, liftM_run_StateT', monadLift_self, bind_assoc, pure_bind]
  refine bind_congr fun pksk => ?_
  rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT]
  have h := map_run_simulateQ_eq_of_query_map_eq _ _ (projF core) (fh_step core pksk.1 pksk.2)
    (withBoot core adv pksk.1) (jInit core)
  simp only [fhComposed, QueryImpl.passthrough_add] at h
  rw [show (dummyHst core, (([], []) : ForsHt.Log gp core)) =
    projF core (jInit core) from rfl, ← h]
  simp only [Functor.map_map, bind_map_left]
  refine bind_congr fun x => ?_
  simp [projF, winBits]

open MeasureTheory in
/-- **B₃ is faithful.** -/
theorem fh_advantage_eq (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    ForsHt.advantage core (runtime core) (forsHtReduction core adv) =
      (runtime core).evalDist (jointExperimentW core adv) {b | b.2.2 = true} := by
  unfold ForsHt.advantage
  rw [fh_experiment_eq]
  have hset : ({b | b.2.2 = true} : Set (Bool × Bool × Bool)) =
      (fun b : Bool × Bool × Bool => b.2.2) ⁻¹' {true} := rfl
  rw [hset, (runtime core).evalDist_map _ Measurable.of_discrete, Measure.map_apply
    Measurable.of_discrete MeasurableSet.of_discrete]

end SphincsG.Proof
