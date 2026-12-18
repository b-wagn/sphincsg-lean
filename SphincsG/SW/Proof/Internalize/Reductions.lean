import SphincsG.SW.Proof.Internalize.Simulation
import SphincsG.SW.Proof.Pure.PrfHop
import SphincsG.SW.Statements.Reductions.Itsr
import SphincsG.SW.Statements.Reductions.ForsHt

/-!
# The reductions of the statement are the pure-gate reductions on the internalized forger

The reductions `B₁`, `B₂`, `B₃` of the main theorem are defined directly
(`Statements/Reductions*.lean`): each simulates the argument's oracle by lazy sampling and runs
the verifier on its table. The pure-gate decomposition (`Proof/Pure/`), applied to the verdict
gate and the internalized forger (`Proof/Internalize/Device.lean`), speaks about the pure-gate
reductions on `internalize A`. This file shows that the two are **equal as programs**:

* `itsrsReductionSW_eq`, `forsHtReductionSW_eq`: the translation of the hardware oracles by the
  direct reduction is, query by query (`itsrs_sim_step`, `fhs_sim_step`), the translation by the
  pure-gate reduction of the queries of `internalize A`;
* `prfReductionSW_eq`: the forgery game of the hybrid scheme with the function-oracle seed, with
  the argument's oracle answered by lazy sampling, is the corresponding pure-gate game against
  `internalize A` (`prfWorldGame_internalize`, per query `prf_sim_step`).

So advantages and query bounds of the direct reductions are those given by the pure-gate
decomposition.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-! ### Generic facts -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A scheme-world program embedded in a reduction's world, simulated by a handler whose ambient
part forwards the scheme's queries, is the embedded program; the handler's state is untouched. -/
theorem ambientImpl_add_embed_run {κ₁ κ₂ : Type} {X : OracleSpec κ₁} {Y : OracleSpec κ₂}
    {σ α : Type} (h : QueryImpl Y (StateT σ (OracleComp (romSpec core + X))))
    (x : OracleComp (romSpec core) α) (s : σ) :
    (simulateQ (ambientImpl core X (σ := σ) + h) (embed core Y x)).run s =
      (fun y => (y, s)) <$> embed core X x := by
  rw [simulateQ_add_embed]
  induction x using OracleComp.inductionOn generalizing s with
  | pure a => simp [embed]
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, embed, map_bind]
      simp only [ambientImpl, StateT.run_lift, bind_assoc, pure_bind]
      refine bind_congr fun u => ?_
      have := ih u s
      simpa [embed] using this

/-! ### B₂ -/

/-- The state of `B₂` (hardware state and the argument's table) as a state of the internalized
forger inside the pure-gate `B₂`: the forger's table and tracked hardware state, and the
reduction's hardware state. -/
def embedTr (s : HwStateSW gp core × aSpec.QueryCache) :
    (aSpec.QueryCache × HwStateSW gp core) × HwStateSW gp core :=
  ((s.2, s.1), s.1)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The second move of the pure-gate `B₂` is the gate followed by `itsrsFinish`. -/
theorem itsrsTranslatePure_sig1_run
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (ctr : ℕ) (π : Pf)
    (s : HwStateSW gp core) :
    (itsrsTranslatePure core arg pk sk (.inr (.inr (ctr, π)))).run s =
      match s.pending with
      | none => pure (none, s)
      | some (msg, W) =>
          if ctr < gp.params.L then
            if arg.verify ⟨W, msg, pk, insts s.prep, ctr⟩ π then
              itsrsFinish core sk s >>= fun r =>
                match r with
                | none => pure (none, s)
                | some (p₃, s') => pure (some (p₃, s'), s')
            else pure (none, s)
          else pure (none, s) := by
  unfold itsrsTranslatePure itsrsFinish
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hp : s.pending with _ | ⟨msg, W⟩
  · simp
  · by_cases hL : ctr < gp.params.L
    · by_cases hV : arg.verify ⟨W, msg, pk, insts s.prep, ctr⟩ π = true
      · simp only [hL, hV, ite_true, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine bind_congr fun fin => ?_
        rcases fin with _ | ⟨R, y, i, I'⟩
        · simp
        · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
            bind_assoc, pure_bind]
      · simp [hL, hV]
    · simp [hL]

/-- The handler of `B₂`: ambient part and translation of the hardware oracles. -/
abbrev itsrsSimHandler (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwStateSW gp core × aSpec.QueryCache) (OracleComp (itsrsWorldSpec core))) :=
  HAdd.hAdd (ambientArgImpl core aSpec (itsrsOracleSpec core) (σ := HwStateSW gp core))
    (itsrsTranslate core aSpec arg pk sk)

/-- The handler of the pure-gate `B₂` with the verdict gate. -/
noncomputable abbrev itsrsHandlerPure (Pf : Type) [Nonempty Pf] (pk : PublicKeyCore core)
    (sk : SecretKeyCore core) :
    QueryImpl (internSpec gp core Pf)
      (StateT (HwStateSW gp core) (OracleComp (itsrsWorldSpec core))) :=
  HAdd.hAdd (ambientImpl core (itsrsOracleSpec core) (σ := HwStateSW gp core))
    (itsrsTranslatePure core (verdictArg core Pf) pk sk)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **One query of `B₂`'s simulation.** -/
theorem itsrs_sim_step [Nonempty Pf] (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (s : HwStateSW gp core × aSpec.QueryCache) :
    Prod.map id (embedTr core aSpec) <$> (itsrsSimHandler core aSpec arg pk sk t).run s =
      ((composeStateT (internImpl core aSpec arg pk)
        (itsrsHandlerPure core Pf pk sk)).flattenStateT t).run (embedTr core aSpec s) := by
  obtain ⟨h, a⟩ := s
  simp only [QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, embedTr]
  rcases t with (t | t) | ⟨⟩ | msg | ⟨ctr, π⟩
  · simp only [QueryImpl.add_apply_inl, ambientArgImpl, internImpl, ambientImpl, StateT.run_lift,
      simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure, map_bind, bind_assoc,
      pure_bind, map_pure, Prod.map, embedTr, id_eq]
  · simp only [QueryImpl.add_apply_inl, ambientArgImpl, internImpl, StateT.run_mk,
      simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
      Prod.map, embedTr, id_eq, ambientImpl_add_embed_run, bind_map_left]
  · simp only [QueryImpl.add_apply_inr, itsrsTranslate, itsrsTranslatePure, internImpl,
      StateT.run_mk, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, map_bind, map_pure, Prod.map,
      embedTr, id_eq]
  · simp only [QueryImpl.add_apply_inr, itsrsTranslate, itsrsTranslatePure, internImpl,
      StateT.run_mk, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind, simulateQ_bind,
      simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, map_bind]
    rcases hp : h.pending with _ | ⟨m₀, W₀⟩
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
      refine bind_congr fun _ => bind_congr fun w => ?_
      rcases w with _ | W <;>
        simp [StateT.run_modify, StateT.run_set, embedTr]
    · simp [embedTr]
  · simp only [QueryImpl.add_apply_inr, internImpl, StateT.run_mk, StateT.run_bind, simulateQ_bind,
      simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, map_bind, ambientImpl_add_embed_run, bind_map_left]
    rcases hp : h.pending with _ | ⟨msg, W⟩
    · simp only [itsrsTranslate, verdictRun, hp, StateT.run_bind, StateT.run_get, StateT.run_pure,
        pure_bind, map_pure, liftComp_pure, embed, simulateQ_pure, Prod.map, embedTr, id_eq]
      rw [itsrsTranslatePure_sig1_run]
      simp [hp]
    · by_cases hL : ctr < gp.params.L
      · simp only [itsrsTranslate, verdictRun, hp, hL, ite_true, lazyVerify, StateT.run_bind,
          StateT.run_get, StateT.run_mk, bind_assoc, pure_bind, map_bind]
        refine bind_congr fun v => ?_
        rw [itsrsTranslatePure_sig1_run]
        simp only [hp, hL, ite_true, verdictArg_verify_enc]
        rcases v with ⟨_ | _, a'⟩
        · simp [embedTr]
        · simp only [ite_true, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
          refine bind_congr fun r => ?_
          rcases r with _ | ⟨p₃, s'⟩ <;>
            simp [StateT.run_modify, embedTr]
      · simp only [itsrsTranslate, verdictRun, hp, hL, ite_false, StateT.run_bind, StateT.run_get,
          StateT.run_pure, pure_bind, map_pure, liftComp_pure, embed, simulateQ_pure, Prod.map,
          embedTr, id_eq]
        rw [itsrsTranslatePure_sig1_run]
        simp [hp, hL]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **`B₂` is the pure-gate `B₂` applied to the internalized forger.** -/
theorem itsrsReductionSW_eq [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    itsrsReductionSW core aSpec arg adv =
      itsrsReductionPure core (verdictArg core Pf) (internalize core aSpec arg adv) := by
  unfold itsrsReductionSW itsrsReductionPure internalize
  congr 1
  funext Prep₀
  refine bind_congr fun pksk => ?_
  obtain ⟨pk, sk⟩ := pksk
  refine bind_congr fun hst₀ => ?_
  dsimp only
  have h := map_run_simulateQ_eq_of_query_map_eq _ _ (embedTr core aSpec)
    (itsrs_sim_step core aSpec arg pk sk) (adv.main pk hst₀ ⟨hst₀, none⟩) (⟨hst₀, none⟩, ∅)
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, simulateQ_run_simulateQ,
    run_run_eq_map_flattenStateT]
  have h' : (simulateQ (composeStateT (internImpl core aSpec arg pk)
      (itsrsHandlerPure core Pf pk sk)).flattenStateT (adv.main pk hst₀ ⟨hst₀, none⟩)).run
      ((∅, ⟨hst₀, none⟩), ⟨hst₀, none⟩) = _ := h.symm
  rw [h']
  simp only [Functor.map_map, bind_map_left, Prod.map, embedTr, id_eq]

/-! ### B₃ -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The second move of the pure-gate `B₃` is the gate followed by `fhsFinish`. -/
theorem fhsTranslatePure_sig1_run
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (ctr : ℕ) (π : Pf) (s : HwStateSW gp core) :
    (fhsTranslatePure core arg pk (.inr (.inr (ctr, π)))).run s =
      match s.pending with
      | none => pure (none, s)
      | some (msg, W) =>
          if ctr < gp.params.L then
            if arg.verify ⟨W, msg, pk, insts s.prep, ctr⟩ π then
              fhsFinish core pk s msg W >>= fun r =>
                match r with
                | none => pure (none, s)
                | some (p₃, s') => pure (some (p₃, s'), s')
            else pure (none, s)
          else pure (none, s) := by
  unfold fhsTranslatePure fhsFinish
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hp : s.pending with _ | ⟨msg, W⟩
  · simp
  · by_cases hL : ctr < gp.params.L
    · by_cases hV : arg.verify ⟨W, msg, pk, insts s.prep, ctr⟩ π = true
      · simp only [hL, hV, ite_true, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine bind_congr fun hit => ?_
        rcases hit with _ | ⟨c', i, R, digest⟩
        · simp
        · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
            bind_assoc, pure_bind]
      · simp [hL, hV]
    · simp [hL]

/-- The handler of `B₃`: ambient part and translation of the hardware oracles. -/
abbrev fhsSimHandler (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) :
    QueryImpl ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwStateSW gp core × aSpec.QueryCache) (OracleComp (fhWorldSpec core))) :=
  HAdd.hAdd (ambientArgImpl core aSpec (ForsHt.oracleSpec core) (σ := HwStateSW gp core))
    (fhsTranslate core aSpec arg pk)

/-- The handler of the pure-gate `B₃` with the verdict gate. -/
noncomputable abbrev fhsHandlerPure (Pf : Type) [Nonempty Pf] (pk : PublicKeyCore core) :
    QueryImpl (internSpec gp core Pf)
      (StateT (HwStateSW gp core) (OracleComp (fhWorldSpec core))) :=
  HAdd.hAdd (ambientImpl core (ForsHt.oracleSpec core) (σ := HwStateSW gp core))
    (fhsTranslatePure core (verdictArg core Pf) pk)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **One query of `B₃`'s simulation.** -/
theorem fhs_sim_step [Nonempty Pf] (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core)
    (t : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (s : HwStateSW gp core × aSpec.QueryCache) :
    Prod.map id (embedTr core aSpec) <$> (fhsSimHandler core aSpec arg pk t).run s =
      ((composeStateT (internImpl core aSpec arg pk)
        (fhsHandlerPure core Pf pk)).flattenStateT t).run (embedTr core aSpec s) := by
  obtain ⟨h, a⟩ := s
  simp only [QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, embedTr]
  rcases t with (t | t) | ⟨⟩ | msg | ⟨ctr, π⟩
  · simp only [QueryImpl.add_apply_inl, ambientArgImpl, internImpl, ambientImpl, StateT.run_lift,
      simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure, map_bind, bind_assoc,
      pure_bind, map_pure, Prod.map, embedTr, id_eq]
  · simp only [QueryImpl.add_apply_inl, ambientArgImpl, internImpl, StateT.run_mk,
      simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
      Prod.map, embedTr, id_eq, ambientImpl_add_embed_run, bind_map_left]
  · simp only [QueryImpl.add_apply_inr, fhsTranslate, fhsTranslatePure, internImpl,
      StateT.run_mk, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, map_bind, map_pure, Prod.map,
      embedTr, id_eq]
  · simp only [QueryImpl.add_apply_inr, fhsTranslate, fhsTranslatePure, internImpl,
      StateT.run_mk, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind, simulateQ_bind,
      simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, map_bind]
    rcases hp : h.pending with _ | ⟨m₀, W₀⟩
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
      refine bind_congr fun W => ?_
      simp [StateT.run_modify, StateT.run_set, embedTr]
    · simp [embedTr]
  · simp only [QueryImpl.add_apply_inr, internImpl, StateT.run_mk, StateT.run_bind, simulateQ_bind,
      simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, map_bind, ambientImpl_add_embed_run, bind_map_left]
    rcases hp : h.pending with _ | ⟨msg, W⟩
    · simp only [fhsTranslate, verdictRun, hp, StateT.run_bind, StateT.run_get, StateT.run_pure,
        pure_bind, map_pure, liftComp_pure, embed, simulateQ_pure, Prod.map, embedTr, id_eq]
      rw [fhsTranslatePure_sig1_run]
      simp [hp]
    · by_cases hL : ctr < gp.params.L
      · simp only [fhsTranslate, verdictRun, hp, hL, ite_true, lazyVerify, StateT.run_bind,
          StateT.run_get, StateT.run_mk, bind_assoc, pure_bind, map_bind]
        refine bind_congr fun v => ?_
        rw [fhsTranslatePure_sig1_run]
        simp only [hp, hL, ite_true, verdictArg_verify_enc]
        rcases v with ⟨_ | _, a'⟩
        · simp [embedTr]
        · simp only [ite_true, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
          refine bind_congr fun r => ?_
          rcases r with _ | ⟨p₃, s'⟩ <;>
            simp [StateT.run_modify, embedTr]
      · simp only [fhsTranslate, verdictRun, hp, hL, ite_false, StateT.run_bind, StateT.run_get,
          StateT.run_pure, pure_bind, map_pure, liftComp_pure, embed, simulateQ_pure, Prod.map,
          embedTr, id_eq]
        rw [fhsTranslatePure_sig1_run]
        simp [hp, hL]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The internalized forger preceded by the initial `Boot` is the forger preceded by the initial
`Boot`, internalized (from any tracked hardware state: the `Boot` answer overwrites it). -/
theorem withBootPure_internalize [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (pk : PublicKeyCore core)
    (h₀ : HwStateSW gp core) :
    withBootPure core (verdictArg core Pf) (internalize core aSpec arg adv) pk =
      (simulateQ (internImpl core aSpec arg pk) (withBootSW core aSpec arg adv pk)).run' (∅,
        h₀) := by
  unfold withBootPure withBootSW internalize
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run'_eq, StateT.run_bind, map_bind, internImpl, StateT.run_mk, bind_assoc,
    pure_bind]
  exact bind_congr fun ⟨bm, hst₀⟩ => rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **`B₃` is the pure-gate `B₃` applied to the internalized forger.** -/
theorem forsHtReductionSW_eq [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    forsHtReductionSW core aSpec arg adv =
      forsHtReductionPure core (verdictArg core Pf) (internalize core aSpec arg adv) := by
  unfold forsHtReductionSW forsHtReductionPure
  congr 1
  funext pk
  have h := map_run_simulateQ_eq_of_query_map_eq _ _ (embedTr core aSpec)
    (fhs_sim_step core aSpec arg pk) (withBootSW core aSpec arg adv pk)
    ((⟨dummyHst core, none⟩ : HwStateSW gp core), ∅)
  rw [withBootPure_internalize core aSpec arg adv pk ⟨dummyHst core, none⟩, StateT.run'_eq,
    simulateQ_map, StateT.run_map, simulateQ_run_simulateQ, run_run_eq_map_flattenStateT]
  have h' : (simulateQ (composeStateT (internImpl core aSpec arg pk)
      (fhsHandlerPure core Pf pk)).flattenStateT (withBootSW core aSpec arg adv pk)).run
      ((∅, ⟨dummyHst core, none⟩), ⟨dummyHst core, none⟩) = _ := h.symm
  rw [h']
  simp only [Functor.map_map, bind_map_left, Prod.map, embedTr, id_eq]

/-! ### B₁ -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `embed` commutes with bind. -/
theorem embed_bind {κ' : Type} (X : OracleSpec κ') {α β : Type} (x : OracleComp (romSpec core) α)
    (f : α → OracleComp (romSpec core) β) :
    embed core X (x >>= f) = embed core X x >>= fun a => embed core X (f a) := by
  simp [embed]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `embed` commutes with map. -/
theorem embed_map {κ' : Type} (X : OracleSpec κ') {α β : Type} (x : OracleComp (romSpec core) α)
    (f : α → β) : embed core X (f <$> x) = f <$> embed core X x := by
  simp [embed]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Interpreting the argument's oracle commutes with moving to the PRF distinguisher's world. -/
theorem prfArgImpl_embedPrfArg_run {α : Type} (x : OracleComp (romSpec core + aSpec) α)
    (a : aSpec.QueryCache) :
    (simulateQ (prfArgImpl core aSpec) (embedPrfArg core aSpec x)).run a =
      embed core (prfSpec core) ((simulateQ (roInImpl core aSpec) x).run a) := by
  unfold embedPrfArg
  rw [← QueryImpl.simulateQ_compose]
  induction x using OracleComp.inductionOn generalizing a with
  | pure y => simp [embed]
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, embed_bind]
      rcases t with t | t
      · rw [roInImpl_inl_run]
        simp only [QueryImpl.compose, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, prfArgImpl, StateT.run_lift, embed_map, bind_assoc,
          pure_bind, bind_map_left]
        simp only [embed, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map]
        exact bind_congr fun u => ih u a
      · rw [roInImpl_inr_run]
        simp only [QueryImpl.compose, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, prfArgImpl, StateT.run_mk]
        exact bind_congr fun p => ih p.1 p.2

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A program of the PRF distinguisher's world is interpreted as itself; the argument's table
is untouched. -/
theorem prfArgImpl_embedPrfLeft_run {α : Type} (y : OracleComp (prfWorldSpec core) α)
    (a : aSpec.QueryCache) :
    (simulateQ (prfArgImpl core aSpec) (embedPrfLeft core aSpec y)).run a =
      (fun z => (z, a)) <$> y := by
  unfold embedPrfLeft
  rw [← QueryImpl.simulateQ_compose]
  induction y using OracleComp.inductionOn generalizing a with
  | pure z => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      simp only [QueryImpl.compose, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, prfArgImpl, StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u a

/-- The query map of `embedHwPrfArg`. -/
def hwMapPrfArg :
    QueryImpl ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf))
      (OracleComp ((prfWorldSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf))) :=
  fun t => match t with
    | .inl (.inl t) => liftM (((prfWorldSpec core + aSpec) +
        hwSpecSW (gp := gp) core (Pf := Pf)).query (.inl (.inl (.inl t))))
    | .inl (.inr t) => liftM (((prfWorldSpec core + aSpec) +
        hwSpecSW (gp := gp) core (Pf := Pf)).query (.inl (.inr t)))
    | .inr t => liftM (((prfWorldSpec core + aSpec) +
        hwSpecSW (gp := gp) core (Pf := Pf)).query (.inr t))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
theorem embedHwPrfArg_eq {α : Type}
    (oa : OracleComp ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)) α) :
    embedHwPrfArg core aSpec oa = simulateQ (hwMapPrfArg core aSpec) oa := rfl

/-- The handler of the forgery game of the hybrid scheme in the PRF distinguisher's world. -/
abbrev prfHandler (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    QueryImpl ((prfWorldSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwQ gp core) (OracleComp (prfWorldSpec core + aSpec))) :=
  HAdd.hAdd (prfWorldSpec core + aSpec).passthrough
    (WSSHS.hwOracles (schemeOracleSeedSW core aSpec arg) sk)

/-- The handler of the forgery game of the pure-gate hybrid scheme with the verdict gate in the
PRF distinguisher's world. -/
noncomputable abbrev prfHandlerPure (Pf : Type) [Nonempty Pf] (sk : SecretKeyCore core) :
    QueryImpl (prfWorldSpec core + hwSpecSW (gp := gp) core (Pf := Pf × Bool))
      (StateT (HwQ gp core) (OracleComp (prfWorldSpec core))) :=
  (prfWorldSpec core).passthrough +
    WSSHS.hwOracles (schemeOracleSeedPure core (verdictArg core Pf)) sk

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A scheme-world program issued by the internalized forger reaches the PRF distinguisher's
world unchanged; the game state is untouched. -/
theorem prfHandlerPure_embed_run [Nonempty Pf] (sk : SecretKeyCore core) {α : Type}
    (y : OracleComp (romSpec core) α) (s : HwQ gp core) :
    (simulateQ (prfHandlerPure core Pf sk ∘ₛ hwMapSW core (prfSpec core))
      (embed core (hwSpecSW (gp := gp) core (Pf := Pf × Bool)) y)).run s =
      (fun z => (z, s)) <$> embed core (prfSpec core) y := by
  induction y using OracleComp.inductionOn generalizing s with
  | pure z => simp [embed]
  | query_bind t k ih =>
      simp only [embed_bind, simulateQ_bind, StateT.run_bind, map_bind]
      simp only [embed, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        QueryImpl.compose, hwMapSW, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT', bind_assoc, pure_bind]
      refine bind_congr fun u => ?_
      have := ih u s
      simpa [embed] using this

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **One query of the forgery game in the PRF distinguisher's world.** -/
theorem prf_sim_step [Nonempty Pf] (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (s : HwQ gp core × aSpec.QueryCache) :
    Prod.map id (embedSt core aSpec) <$>
        ((composeStateT (prfHandler core aSpec arg sk ∘ₛ hwMapPrfArg core aSpec)
          (prfArgImpl core aSpec)).flattenStateT t).run s =
      ((composeStateT (internImpl core aSpec arg (SecretKeyCore.pk core sk))
        (prfHandlerPure core Pf sk ∘ₛ hwMapSW core (prfSpec core))).flattenStateT t).run
        (embedSt core aSpec s) := by
  obtain ⟨⟨hst, Q⟩, a⟩ := s
  simp only [QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, embedSt]
  rcases t with (t | t) | ⟨⟩ | msg | ⟨ctr, π⟩
  · simp only [QueryImpl.compose, hwMapPrfArg, hwMapSW, internImpl, prfArgImpl, simulateQ_bind,
      simulateQ_pure, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', StateT.run_lift, StateT.run_bind, StateT.run_pure,
      bind_assoc, pure_bind, map_bind, map_pure, Prod.map, embedSt, id_eq, liftM_self]
  · simp only [internImpl, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, prfHandlerPure_embed_run, bind_map_left, map_bind, map_pure]
    simp only [QueryImpl.compose, hwMapPrfArg, prfArgImpl, simulateQ_bind,
      simulateQ_pure, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', StateT.run_mk, StateT.run_bind, StateT.run_pure,
      map_bind, map_pure, Prod.map, embedSt, id_eq, liftM_self]
    rfl
  · simp only [internImpl, StateT.run_mk, simulateQ_bind, simulateQ_pure, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind, StateT.run_pure,
      QueryImpl.compose, hwMapSW, hwMapPrfArg, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
      WSSHS.hwOracles, prfOS_hwBoot, schemeOracleSeedSW, scheme, liftM_run_StateT',
      StateT.run_modify, bind_assoc, pure_bind, map_bind, map_pure,
      prfArgImpl_embedPrfArg_run, roInImpl_embed_run, embed_map, bind_map_left, Prod.map,
      embedSt, id_eq, liftM_self]
  · simp only [internImpl, StateT.run_mk, simulateQ_bind, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, QueryImpl.compose,
      hwMapSW, hwMapPrfArg, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
      WSSHS.hwOracles, prfOS_hwSign₀, schemeOracleSeedSW, liftM_run_StateT', StateT.run_get,
      bind_assoc, pure_bind, map_bind, prfArgImpl_embedPrfLeft_run, bind_map_left, liftM_self]
    refine bind_congr fun r => ?_
    rcases r with _ | ⟨W, hst'⟩ <;>
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure,
        map_pure, Prod.map, embedSt, id_eq]
  · simp only [internImpl, StateT.run_mk, simulateQ_bind, StateT.run_bind,
      prfHandlerPure_embed_run, bind_map_left, map_bind]
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      QueryImpl.compose, hwMapSW, hwMapPrfArg, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
      WSSHS.hwOracles, prfOS_hwSign₁, schemeOracleSeedSW, liftM_run_StateT', StateT.run_get,
      StateT.run_bind, simulateQ_bind, bind_assoc, pure_bind, map_bind,
      prfArgImpl_embedPrfArg_run, hwSign₁Hybrid, hwSign₁HybridPure, roInImpl_hwSign₁With_run,
      embed_bind, embed_map, bind_map_left, liftM_self]
    refine bind_congr fun v => bind_congr fun r => ?_
    rcases r with _ | ⟨p₃, pred, hst'⟩ <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure,
        map_pure, Prod.map, embedSt, id_eq]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
@[simp] lemma schemeOS_keygen (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) :
    (schemeOracleSeedSW core aSpec arg).keygen =
      embedPrfArg core aSpec (embed core aSpec (keygen core)) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
@[simp] lemma schemeOS_hwBoot (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    (schemeOracleSeedSW core aSpec arg).hwBoot sk =
      embedPrfArg core aSpec (embed core aSpec (hwBoot core sk)) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
@[simp] lemma schemeOS_verify (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (msg : List Byte) (σ : SignatureCore gp.params.toParams core) :
    (schemeOracleSeedSW core aSpec arg).verify pk msg σ =
      embedPrfArg core aSpec (embed core aSpec (verify core pk msg σ)) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Key generation, embedded in a reduction's world, returns the public key carried in the
secret key. -/
theorem embed_keygen_bind {κ' : Type} (X : OracleSpec κ') {α : Type}
    (F : PublicKeyCore core × SecretKeyCore core → OracleComp (romSpec core + X) α) :
    embed core X (keygen core) >>= F =
      embed core X (keygen core) >>= fun x => F (SecretKeyCore.pk core x.2, x.2) := by
  have h : keygen (m := OracleComp (romSpec core)) core =
      keygen core >>= fun x => pure (SecretKeyCore.pk core x.2, x.2) := by
    simpa using keygen_bind core (pure : _ → OracleComp (romSpec core) _)
  conv_lhs => rw [h]
  simp [embed]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The forgery game of the hybrid scheme in the PRF distinguisher's world**, with the
argument's oracle answered by lazy sampling, is the corresponding game of the pure-gate
development against the internalized forger. -/
theorem prfWorldGame_internalize [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    (simulateQ (prfArgImpl core aSpec) (prfWorldGameSW core aSpec arg adv)).run' ∅ =
      prfWorldGamePure core (verdictArg core Pf) (internalize core aSpec arg adv) := by
  unfold prfWorldGameSW prfWorldGamePure WSSHS.forgeExperiment WSSHS.runWithHwOracles internalize
  simp only [schemeOS_keygen, schemeOS_hwBoot, schemeOS_verify, prfOS_keygen, prfOS_hwBoot,
    prfOS_verify, simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind,
    StateT.run_pure, prfArgImpl_embedPrfArg_run, roInImpl_embed_run, embed_map, map_bind,
    map_pure, bind_map_left]
  rw [embed_keygen_bind]
  conv_rhs => rw [embed_keygen_bind]
  refine bind_congr fun pksk => ?_
  refine bind_congr fun r₀ => ?_
  obtain ⟨bm, hst₀⟩ := r₀
  dsimp only
  have h := map_run_simulateQ_eq_of_query_map_eq _ _ (embedSt core aSpec)
    (prf_sim_step core aSpec arg pksk.2) (adv.main (SecretKeyCore.pk core pksk.2) bm hst₀)
    ((hst₀, []), ∅)
  rw [embedHwPrfArg_eq, ← QueryImpl.simulateQ_compose, simulateQ_run_simulateQ,
    run_run_eq_map_flattenStateT, embedHwSW_eq, ← QueryImpl.simulateQ_compose, simulateQ_map,
    StateT.run_map, simulateQ_run_simulateQ, run_run_eq_map_flattenStateT]
  have h' : (simulateQ (composeStateT (internImpl core aSpec arg (SecretKeyCore.pk core pksk.2))
      (prfHandlerPure core Pf pksk.2 ∘ₛ hwMapSW core (prfSpec core))).flattenStateT
      (adv.main (SecretKeyCore.pk core pksk.2) bm hst₀)).run ((∅, hst₀), hst₀, []) = _ := h.symm
  rw [h']
  simp only [Functor.map_map, bind_map_left, Prod.map, embedSt, id_eq]

/-- **`B₁` is the pure-gate `B₁` applied to the internalized forger.** -/
theorem prfReductionSW_eq [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (c : (hashSpec core).QueryCache) :
    prfReductionSW core aSpec arg adv c =
      prfReductionPure core (verdictArg core Pf) (internalize core aSpec arg adv) c := by
  unfold prfReductionSW prfReductionPure
  rw [prfWorldGame_internalize]

end SphincsG.SW.Proof
