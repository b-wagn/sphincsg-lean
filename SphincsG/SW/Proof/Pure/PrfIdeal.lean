import SphincsG.SW.Proof.Pure.PrfHop
import SphincsG.HW.Proof.PrfIdeal

/-!
# The PRF hop (software-assisted), ideal world: B₁'s ideal world is the joint game's forge marginal

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

Port of the hardware-only `SphincsG.HW.Proof.PrfIdeal` to the three-oracle protocol. In the ideal
PRF world the function oracle is a lazily sampled table `f`. Composing B₁'s hash simulation with
the ideal handler and flattening gives the handler `Hideal` on the pair of caches
`(hash cache, seed table)` (reused verbatim from the hardware-only development together with
`Hideal_run_eq` and the explicit-table handler `tableImpl`, all of which are stated over
`prfWorldSpec core`, which the two developments share).

The joint game `jointExperimentSW` keeps the seed table inside its handler state, so the two
worlds are related by the projection `s ↦ ((s.hst, s.Q), s.f)` of the joint state onto the
forgery game's oracle state paired with the table, exactly as for `B₂` and `B₃`.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- The PRF world game with the seed table as explicit state, in the scheme's world. -/
noncomputable def midGameSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) :
    OracleComp (romSpec core) Bool :=
  (simulateQ (tableImpl core) (prfWorldGamePure core arg adv)).run' ∅

/-- **I1.** B₁'s ideal world is the ROM run of `midGameSW`. -/
theorem ideal_eq_midSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (c : (hashSpec core).QueryCache) :
    PRFScheme.prfIdealExperiment (prfReductionPure core arg adv c) =
      (simulateQ (Hrom core) (midGameSW core arg adv)).run' c := by
  unfold PRFScheme.prfIdealExperiment prfReductionPure midGameSW
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map]
  rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, Hideal_run_eq]
  simp only [Functor.map_map]

/-! ### `midGameSW` is the forge marginal of the joint game -/

/-- Projection of the joint state onto the forgery game's oracle state paired with the table. -/
def projPSW (s : JStateSW gp core) :
    (HwStateSW gp core × List (List Byte × SignatureCore gp.params.toParams core)) ×
      SeedTable core :=
  ((s.hst, s.Q), s.f)

/-- The forgery game's handler in the PRF world (projections stated by `rfl`, since the generic
`QueryImpl.add_apply_*` lemmas do not fire on this handler). -/
abbrev pHwHandlerSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    QueryImpl (prfWorldSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core)
        (HwStateSW gp core)) (OracleComp (prfWorldSpec core))) :=
  (prfWorldSpec core).passthrough + WSSHS.hwOracles (schemeOracleSeedPure core arg) sk

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma pHwHandlerSW_inl_run
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (t : (prfWorldSpec core).Domain)
    (st : WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core)
      (HwStateSW gp core)) :
    (pHwHandlerSW core arg sk (.inl t)).run st =
      (liftM ((prfWorldSpec core).query t) : OracleComp (prfWorldSpec core) _) >>=
        fun a => pure (a, st) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma pHwHandlerSW_inr
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (t : (hwSpecSW (gp := gp) core (Pf := Pf)).Domain) :
    pHwHandlerSW core arg sk (.inr t) = WSSHS.hwOracles (schemeOracleSeedPure core arg) sk t := rfl

/-- The composed, flattened handler: the forgery game's hardware oracles for the oracle-seeded
hybrid scheme, with the table as explicit state. -/
noncomputable abbrev pComposedSW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT ((HwStateSW gp core × List (List Byte × SignatureCore gp.params.toParams core)) ×
        SeedTable core) (OracleComp (romSpec core))) :=
  QueryImpl.flattenStateT
    (composeStateT (pHwHandlerSW core arg sk ∘ₛ hwMapSW core (prfSpec core)) (tableImpl core))

/-- The joint handler of the table world, with the ambient passthrough. -/
noncomputable abbrev pHandlerSW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateSW gp core) (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + jImplSW core arg pk sk

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The pre-signing fold of `jImplSW`'s `Boot`, projected. -/
theorem jBootFoldSW_run_P (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) (s : JStateSW gp core) :
    Prod.map id (projPSW core) <$>
      (Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ : StateT (JStateSW gp core) (OracleComp (romSpec core)) _)).run s =
      (fun σs => (σs, projPSW core s)) <$> Vector.ofFnM fun i => htSign core sk Is[i] := by
  refine (Vector.ofFnM_run_map_eq_of_map_eq (projPSW core)
    (fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ : StateT (JStateSW gp core) (OracleComp (romSpec core)) _))
    (fun i => (StateT.lift (htSign core sk Is[i]) :
      StateT _ (OracleComp (romSpec core)) (GeneralHypertree.Signature gp.slh core)))
    (fun i s => ?_) s).trans ?_
  · simp [StateT.run_bind, StateT.run_lift, StateT.run_modify, projPSW]
  · exact ofFnM_lift_run _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- Ambient queries pass through on both sides. -/
theorem p_step_ambSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (t : (romSpec core).Domain) (s : JStateSW gp core) :
    Prod.map id (projPSW core) <$>
        (pHandlerSW core arg (SecretKeyCore.pk core sk) sk (.inl t)).run s =
      (pComposedSW core arg sk (.inl t)).run (projPSW core s) := by
  simp only [pHandlerSW, pComposedSW, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run,
    QueryImpl.compose, hwMapSW, simulateQ_spec_query]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
    QueryImpl.id'_apply, liftM_run_StateT', StateT.run_bind, StateT.run_pure, liftM_self,
    simulateQ_spec_query, simulateQ_bind, simulateQ_pure, tableImpl_inl, map_bind, map_pure]
  rw [tableAmb_run]
  simp [projPSW]

/-- The continuation of the `Boot` step after the pre-signing fold. -/
def pBootKSW (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (σs : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B)
    (p : (HwStateSW gp core × List (List Byte × SignatureCore gp.params.toParams core)) ×
      SeedTable core) :
    OracleComp (romSpec core) ((HwState gp core × HwStateSW gp core) ×
      (HwStateSW gp core × List (List Byte × SignatureCore gp.params.toParams core)) ×
        SeedTable core) :=
  pure ((Vector.ofFn fun i => ⟨Is[i], σs[i]⟩, ⟨Vector.ofFn fun i => ⟨Is[i], σs[i]⟩, none⟩),
    ((⟨Vector.ofFn fun i => ⟨Is[i], σs[i]⟩, none⟩, p.1.2), p.2))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The `Boot` step. -/
theorem p_step_bootSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (s : JStateSW gp core) :
    Prod.map id (projPSW core) <$>
        (pHandlerSW core arg (SecretKeyCore.pk core sk) sk (.inr (.inl ()))).run s =
      (pComposedSW core arg sk (.inr (.inl ()))).run (projPSW core s) := by
  simp only [pHandlerSW, pComposedSW, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplSW,
    jImplWithSW, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, QueryImpl.compose,
    hwMapSW, simulateQ_spec_query, WSSHS.hwOracles, prfOS_hwBoot, hwBoot, boot, prepareAll]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
    pure_bind, map_bind, map_pure, simulateQ_bind, simulateQ_pure, simulateQ_tableImpl_embed,
    simulateQ_tableAmb_run, liftM_run_StateT', monadLift_self, bind_map_left]
  refine bind_congr (m := OracleComp (romSpec core)) fun Is => ?_
  have hL : ∀ a : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B × JStateSW gp core,
      (pure (Prod.map id (projPSW core)
        (((Vector.ofFn fun i => (⟨Is[i], a.1[i]⟩ : Prepared gp core)),
          (⟨Vector.ofFn fun i => ⟨Is[i], a.1[i]⟩, none⟩ : HwStateSW gp core)),
          ({ hst := ⟨Vector.ofFn fun i => ⟨Is[i], a.1[i]⟩, none⟩, Q := a.2.Q, f := a.2.f,
             Qi := a.2.Qi, ht := a.2.ht, fs := a.2.fs } : JStateSW gp core))) :
          OracleComp (romSpec core) _) = pBootKSW core Is a.1 (projPSW core a.2) := by
    intro a
    simp [projPSW, pBootKSW]
  simp only [hL]
  rw [bind_of_map_eq (jBootFoldSW_run_P core sk Is s)]
  simp [pBootKSW, projPSW]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The `Sig₀` step. -/
theorem p_step_sig0SW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (msg : List Byte) (s : JStateSW gp core) :
    Prod.map id (projPSW core) <$>
        (pHandlerSW core arg (SecretKeyCore.pk core sk) sk (.inr (.inr (.inl msg)))).run s =
      (pComposedSW core arg sk (.inr (.inr (.inl msg)))).run (projPSW core s) := by
  simp only [pHandlerSW, pComposedSW, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplSW,
    jImplWithSW, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, QueryImpl.compose,
    hwMapSW, simulateQ_spec_query, WSSHS.hwOracles, prfOS_hwSign₀, hwSign₀With, seedOracle,
    jSeedSW, projPSW]
  rcases hp : s.hst.pending with _ | ⟨m, W₀⟩
  · simp only [hp, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_mk,
      StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind, map_bind, map_pure,
      simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, simulateQ_tableImpl_embed, simulateQ_tableAmb_run,
      tableImpl_inr, tableOracle, liftM_run_StateT', monadLift_self, bind_map_left]
    refine bind_congr (m := OracleComp (romSpec core)) fun Opt => ?_
    refine bind_congr fun x => ?_
    simp [projPSW]
  · simp [hp, projPSW]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The `Sig₁` step. -/
theorem p_step_sig1SW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (p₂ : ℕ × Pf) (s : JStateSW gp core) :
    Prod.map id (projPSW core) <$>
        (pHandlerSW core arg (SecretKeyCore.pk core sk) sk (.inr (.inr (.inr p₂)))).run s =
      (pComposedSW core arg sk (.inr (.inr (.inr p₂)))).run (projPSW core s) := by
  obtain ⟨ctr, π⟩ := p₂
  simp only [pHandlerSW, pComposedSW, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplSW,
    jImplWithSW, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, QueryImpl.compose,
    hwMapSW, simulateQ_spec_query, WSSHS.hwOracles, prfOS_hwSign₁, hwSign₁HybridPure, hwSign₁WithPure,
    locateFirst, prepare, projPSW]
  rcases hp : s.hst.pending with _ | ⟨m, W⟩
  · simp [hp, projPSW]
  · by_cases hc : ctr < gp.params.L
    · by_cases hv : arg.verify ⟨W, m, SecretKeyCore.pk core sk, insts s.hst.prep, ctr⟩ π
      · simp only [hp, hc, hv, ite_true, StateT.run_bind, StateT.run_lift, StateT.run_get,
          bind_assoc, pure_bind, map_bind, simulateQ_bind, simulateQ_tableImpl_embed,
          simulateQ_tableAmb_run, liftM_run_StateT', monadLift_self, bind_map_left]
        refine bind_congr fun hit => ?_
        rcases hit with _ | ⟨_, i, R, digest⟩
        · simp [projPSW]
        · simp only [Option.map_some, pure_bind, bind_assoc, map_bind, map_pure, StateT.run_bind,
            StateT.run_lift, StateT.run_modify, StateT.run_pure, StateT.run_set, simulateQ_pure]
          refine bind_congr fun I' => ?_
          refine bind_congr fun forsSig => ?_
          refine bind_congr fun σHT' => ?_
          simp [projPSW]
      · simp [hp, hc, hv, projPSW]
    · simp [hp, hc, projPSW]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- All queries project. -/
theorem p_stepSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : JStateSW gp core) :
    Prod.map id (projPSW core) <$> (pHandlerSW core arg (SecretKeyCore.pk core sk) sk t).run s =
      (pComposedSW core arg sk t).run (projPSW core s) := by
  rcases t with t | t | msg | p₂
  · exact p_step_ambSW core arg sk t s
  · exact p_step_bootSW core arg sk s
  · exact p_step_sig0SW core arg sk msg s
  · exact p_step_sig1SW core arg sk p₂ s

/-- The tail of the forgery game after the adversary: verify and test pair freshness against the
projected oracle state. -/
def pKSW (pk : PublicKeyCore core) (out : List Byte × SignatureCore gp.params.toParams core)
    (p : (HwStateSW gp core × List (List Byte × SignatureCore gp.params.toParams core)) ×
      SeedTable core) : OracleComp (romSpec core) Bool := do
  let digest ← PublicHash.hmsg core out.2.randomness pk.pkSeed pk.pkRoot out.1
  let parts := splitDigest gp.params.toParams digest
  let v ← forsHtVerify core pk parts.forsInstance parts.md out.2.fors out.2.hypertree
  return !decide ((out.1, out.2) ∈ p.1.2) && v

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **I2.** `midGameSW` is the forge marginal of the joint game. -/
theorem mid_eq_jointSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) :
    midGameSW core arg adv =
      (fun b : Bool × Bool × Bool => b.1) <$> jointExperimentSW core arg adv := by
  unfold midGameSW prfWorldGamePure WSSHS.forgeExperiment jointExperimentSW jointExperimentWithSW
  simp only [WSSHS.runWithHwOracles, prfOS_keygen, prfOS_hwBoot, prfOS_verify, StateT.run'_eq,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, simulateQ_tableImpl_embed,
    simulateQ_tableAmb_run, map_bind, map_pure, bind_map_left]
  rw [keygen_bind]
  conv_rhs => rw [keygen_bind]
  refine bind_congr fun pksk => ?_
  dsimp only
  set pk := SecretKeyCore.pk core pksk.2 with hpk
  set sk := pksk.2 with hsk
  have h := map_run_simulateQ_eq_of_query_map_eq _ _ (projPSW core) (p_stepSW core arg sk)
    (withBootPure core arg adv pk) (jInitSW core)
  have hR : ∀ a : (List Byte × SignatureCore gp.params.toParams core) × JStateSW gp core,
      (do
        let d ← PublicHash.hmsg core a.1.2.randomness pk.pkSeed pk.pkRoot a.1.1
        let v ← forsHtVerify core pk (splitDigest gp.params.toParams d).forsInstance
          (splitDigest gp.params.toParams d).md a.1.2.fors a.1.2.hypertree
        pure (winBitsSW core pk a.2 a.1.1 a.1.2 d v).1) = pKSW core pk a.1 (projPSW core a.2) := by
    intro a
    rfl
  simp only [hR]
  rw [bind_of_map_eq h (pKSW core pk)]
  simp only [withBootPure, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
  simp only [pComposedSW, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run,
    QueryImpl.compose, hwMapSW, simulateQ_spec_query, pHwHandlerSW_inr, WSSHS.hwOracles,
    prfOS_hwBoot, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_bind,
    simulateQ_pure, simulateQ_tableImpl_embed, simulateQ_tableAmb_run, map_bind, map_pure,
    bind_map_left, pure_bind, projPSW, jInitSW, bind_assoc, liftM_run_StateT', liftM_self]
  refine bind_congr (m := OracleComp (romSpec core)) fun r₀ => ?_
  rcases r₀ with ⟨bm, hst₀⟩
  dsimp only
  rw [embedHwSW_eq, ← QueryImpl.simulateQ_compose, simulateQ_run_simulateQ,
    run_run_eq_map_flattenStateT]
  simp only [bind_map_left]
  refine bind_congr fun a => ?_
  rw [verify_eq]
  simp only [pKSW, bind_assoc]
  refine bind_congr fun d => bind_congr fun v => ?_
  congr

open MeasureTheory in
/-- **E2.** B₁'s ideal-world success probability is the forge marginal of the joint game. -/
theorem prfIdeal_eq_jointForge
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (c : (hashSpec core).QueryCache) :
    𝒟[PRFScheme.prfIdealExperiment (prfReductionPure core arg adv c)] {true} =
      (romRuntime core c).evalDist (jointExperimentSW core arg adv) {b | b.1 = true} := by
  rw [ideal_eq_midSW, mid_eq_jointSW]
  unfold romRuntime
  rw [← ProbCompRuntime.rom_evalDist]
  have hset : ({b | b.1 = true} : Set (Bool × Bool × Bool)) =
      (fun b : Bool × Bool × Bool => b.1) ⁻¹' {true} := rfl
  rw [hset, (ProbCompRuntime.rom (hashSpec core) c).evalDist_map _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]

end SphincsG.SW.Proof
