import SphincsG.SW.Proof.ITSR.Rom.Game
import SphincsG.HW.Proof.ITSR.Rom.Game

/-!
# Dropping the flag and the ghosts recovers the eager handler

The flagged handler `KG` (`Game.lean`) and the eager handler `eK` (`Eager.lean`) agree after
projecting away the flag and the ghost list (`GState.real`), so the eager experiment's advantage
is the probability, under `KG`, that the adversary's output wins (`advantage_eq`). The hash-only
grinding loop `gLoop` changes only the cache and runs as the scheme's `grindFrom` under the
random oracle (`gLoop_run`), mirroring the hardware proof's `fLoop_proj`.
-/

open OracleComp OracleSpec SLHDSA ENNReal MeasureTheory

namespace SphincsG.SW.Proof.ITSR

open SphincsG SphincsG.SW SphincsG.SW.Proof SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H^grind` as a primitive query. -/
theorem hgrindQ (W : core.W) (ctr : ℕ) :
    (hgrind core W ctr : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (gIdx core W ctr))) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H_msg` as a primitive query, with the eager loop's hash input. -/
theorem hmsgQ (R : core.Y) (M : HmsgInput core) :
    (PublicHash.hmsg core R (pkOf core M).pkSeed (pkOf core M).pkRoot M.2.2 :
      OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (hIdx core R M))) := rfl

/-- One lazily sampled step changes only the cache. -/
theorem gStep_run' (t : (hashSpec core).Domain) (g : GState core) :
    (gStep core t).run g =
      (fun p => (p.1, { g with cache := p.2 })) <$> (((hashSpec core).randomOracle t).run g.cache) := by
  rw [gStep_run, randomOracle.run_eq]
  rcases h : g.cache t with _ | u <;> simp [Functor.map_map]

/-- **One attempt changes only the cache and runs as `grindStep`** under the random oracle. -/
theorem gAttempt_run (M : HmsgInput core) (W : core.W) (ctr : ℕ) (g : GState core) :
    (gAttempt core M W ctr).run g =
      (fun p => (p.1, { g with cache := p.2 })) <$>
        (simulateQ (Hrom core) (grindStep core (pkOf core M) g.Prep M.2.2 W ctr)).run g.cache := by
  simp only [gAttempt, grindStep, hgrindQ, hmsgQ, StateT.run_bind, simulateQ_bind,
    simulateQ_spec_query, Hrom_inr, gStep_run', randomOracle.run_eq]
  rcases hR : g.cache (gIdx core W ctr) with _ | R
  · simp only [map_bind, bind_map_left, bind_assoc, pure_bind]
    refine bind_congr fun R => ?_
    rcases hy : (g.cache.cacheQuery (gIdx core W ctr) R) (hIdx core R M) with _ | y
    · simp only [bind_assoc, pure_bind, StateT.run_get,
        StateT.run_pure, map_pure, simulateQ_pure, instOf]
    · simp only [map_pure, pure_bind, StateT.run_get, StateT.run_pure, simulateQ_pure, instOf]
  · simp only [map_pure, pure_bind, map_bind, bind_map_left]
    rcases hy : g.cache (hIdx core R M) with _ | y
    · simp only [bind_assoc, pure_bind, StateT.run_get,
        StateT.run_pure, map_pure, simulateQ_pure, instOf]
    · simp only [map_pure, pure_bind, StateT.run_get, StateT.run_pure, simulateQ_pure, instOf]

/-- **The hash-only grinding loop changes only the cache and runs as `grindFrom`** under the
random oracle. -/
theorem gLoop_run (M : HmsgInput core) (W : core.W) :
    ∀ (fuel ctr : ℕ) (g : GState core),
      (gLoop core M W ctr fuel).run g =
        (fun p => (p.1, { g with cache := p.2 })) <$>
          (simulateQ (Hrom core) (grindFrom core (pkOf core M) g.Prep M.2.2 W ctr fuel)).run g.cache
  | 0, ctr, g => by simp [gLoop, grindFrom]
  | fuel + 1, ctr, g => by
      show ((gAttempt core M W ctr).run g >>= fun z =>
          (match z.1.2.2 with
            | some i => (pure (some (ctr, i, z.1.1, z.1.2.1)) :
                StateT (GState core) ProbComp (Option (EHit gp core)))
            | none => gLoop core M W (ctr + 1) fuel).run z.2) = _
      rw [gAttempt_run, show grindFrom core (pkOf core M) g.Prep M.2.2 W ctr (fuel + 1) =
          (grindStep core (pkOf core M) g.Prep M.2.2 W ctr >>= fun z =>
            match z.2.2 with
            | some i => (pure (some (ctr, i, z.1, z.2.1)) :
                OracleComp (romSpec core) (Option (EHit gp core)))
            | none => grindFrom core (pkOf core M) g.Prep M.2.2 W (ctr + 1) fuel) from rfl]
      simp only [simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]
      refine bind_congr fun w => ?_
      obtain ⟨⟨R, y, slot?⟩, c'⟩ := w
      rcases slot? with _ | i
      · have h' := gLoop_run M W fuel (ctr + 1) { g with cache := c' }
        rw [h']
      · simp [simulateQ_pure, StateT.run_pure]

/-- The projected run of the grinding loop is the random-oracle run of `grindFrom`. -/
theorem gLoop_proj (M : HmsgInput core) (W : core.W) (fuel ctr : ℕ) (g : GState core) :
    Prod.map id GState.real <$> (gLoop core M W ctr fuel).run g =
      (fun p : Option (EHit gp core) × Cache core => (p.1, (g.Prep, g.Q, g.sess), p.2)) <$>
        (simulateQ (Hrom core) (grindFrom core (pkOf core M) g.Prep M.2.2 W ctr fuel)).run g.cache := by
  rw [gLoop_run]
  simp [Functor.map_map, GState.real]

/-! ### Dropping the flag and the ghosts recovers the eager handler -/

theorem KG_proj_unif (n : ℕ) (g : GState core) :
    Prod.map id GState.real <$> (KG core (.inl (.inl n))).run g = (eK core (.inl (.inl n))).run g.real := by
  obtain ⟨P, Q, c, flag, G, sess⟩ := g
  simp only [KG, eK_run, GState.real, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT', StateT.run_lift,
    simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure, liftM_self]
  have h := unifFwdImpl.simulateQ_run (hashSpec := hashSpec core)
    (unifSpec.query n : ProbComp (Fin (n + 1))) c
  rw [simulateQ_spec_query] at h
  rw [h]
  simp [Functor.map_map, GState.real]

theorem KG_proj_hash (t : (hashSpec core).Domain) (g : GState core) :
    Prod.map id GState.real <$> (KG core (.inl (.inr t))).run g = (eK core (.inl (.inr t))).run g.real := by
  obtain ⟨P, Q, c, flag, G, sess⟩ := g
  rw [eK_run]
  simp only [KG]
  rw [gStep_run']
  simp only [GState.real, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT', simulateQ_bind,
    simulateQ_spec_query, StateT.run_bind, map_bind,
    liftM_self, Functor.map_map]
  rw [Hrom_inr]
  rcases h : c t with _ | u <;> simp [h, Functor.map_map, GState.real]

theorem KG_proj_reset (g : GState core) :
    Prod.map id GState.real <$> (KG core (.inr (.inl ()))).run g = (eK core (.inr (.inl ()))).run g.real := by
  obtain ⟨P, Q, c, flag, G, sess⟩ := g
  rw [eK_run]
  simp only [KG, gReset, GState.real, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    eagerOracles, ITSRGRC.samplePrepared, StateT.run_bind, StateT.run_modify, StateT.run_pure,
    liftM_run_StateT', liftM_self, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, map_bind,
    map_pure]
  rw [OracleSpec.simulateQ_romImpl_liftM_run]
  simp [Functor.map_map, GState.real]

theorem KG_proj_finish (g : GState core) :
    Prod.map id GState.real <$> (KG core (.inr (.inr (.inr ())))).run g =
      (eK core (.inr (.inr (.inr ())))).run g.real := by
  obtain ⟨P, Q, c, flag, G, sess⟩ := g
  rw [eK_run]
  simp only [KG, gFinish, GState.real, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    eagerOracles, StateT.run_bind, StateT.run_get, pure_bind]
  rcases sess with _ | ⟨M, W, hit?⟩
  · simp [StateT.run_pure, simulateQ_pure, GState.real]
  · rcases hit? with _ | ⟨ctr, i, R, y⟩
    · simp [StateT.run_set, StateT.run_pure, simulateQ_pure, GState.real]
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, liftM_run_StateT', liftM_self,
        bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
      rw [OracleSpec.simulateQ_romImpl_liftM_run]
      simp [Functor.map_map, GState.real]

theorem KG_proj_start (M : HmsgInput core) (g : GState core) :
    Prod.map id GState.real <$> (KG core (.inr (.inr (.inl M)))).run g =
      (eK core (.inr (.inr (.inl M)))).run g.real := by
  obtain ⟨P, Q, c, flag, G, sess⟩ := g
  rw [eK_run]
  simp only [KG, gStart, GState.real, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    eagerOracles, StateT.run_bind, StateT.run_get, pure_bind]
  rcases sess with _ | ⟨M', W, hit?⟩
  · simp only [StateT.run_bind, liftM_run_StateT', liftM_self, bind_assoc, pure_bind,
      simulateQ_bind, map_bind]
    rw [OracleSpec.simulateQ_romImpl_liftM_run]
    simp only [bind_map_left]
    refine bind_congr fun W => ?_
    -- reduce the eager body (lift of `eagerGrind`, then `modify`/`pure`)
    simp only [eagerGrind, grind, StateT.run_modify,
      StateT.run_pure, pure_bind,
      simulateQ_pure, map_pure]
    -- LHS reduction, for any flag value
    have hLHS : ∀ b : Bool,
        Prod.map id GState.real <$>
          ((gLoop core M W 0 gp.params.L >>= fun hit? =>
            (modify fun g => ({ g with sess := some (M, W, hit?) } : GState core) :
              StateT (GState core) ProbComp Unit) >>= fun _ => pure (some W)).run
            ⟨P, Q, c, b, G, none⟩) =
          (simulateQ (Hrom core) (grindFrom core (pkOf core M) P M.2.2 W 0 gp.params.L)).run c >>=
            fun w => pure (some W, (((P, Q, some (M, W, w.1)) : EState gp core), w.2)) := by
      intro b
      rw [StateT.run_bind, map_bind, gLoop_run]
      simp only [bind_map_left, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        map_pure, GState.real, Prod.map_apply, id_eq]
    by_cases hk : KnownSeed core c W
    · rw [if_pos hk]
      show Prod.map id GState.real <$>
          ((gLoop core M W 0 gp.params.L >>= fun hit? =>
            (modify fun g => ({ g with sess := some (M, W, hit?) } : GState core) :
              StateT (GState core) ProbComp Unit) >>= fun _ => pure (some W)).run
            ⟨P, Q, c, true, G, none⟩) = _
      rw [hLHS true]
    · rw [if_neg hk]
      show Prod.map id GState.real <$>
          ((gLoop core M W 0 gp.params.L >>= fun hit? =>
            (modify fun g => ({ g with sess := some (M, W, hit?) } : GState core) :
              StateT (GState core) ProbComp Unit) >>= fun _ => pure (some W)).run
            ⟨P, Q, c, flag, G, none⟩) = _
      rw [hLHS flag]
  · simp [StateT.run_pure, simulateQ_pure, GState.real]

/-- **Dropping the flag and the ghosts recovers the eager handler.** -/
theorem KG_proj (t : (advSpec gp core).Domain) (g : GState core) :
    Prod.map id GState.real <$> (KG core t).run g = (eK core t).run g.real := by
  rcases t with (n | t) | (⟨⟩ | (M | ⟨⟩))
  · exact KG_proj_unif core n g
  · exact KG_proj_hash core t g
  · exact KG_proj_reset core g
  · exact KG_proj_start core M g
  · exact KG_proj_finish core g


/-! ### The eager experiment as one simulation under the flagged handler -/

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- The eager ITSR-GRCS experiment, with the final hash folded into the simulated program. -/
theorem eager_experiment_eq (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L) :
    eagerExperiment core adv = (do
      let Prep₀ ← (liftM ($ᵗ Prep gp) : OracleComp (romSpec core) _)
      let r ← (simulateQ ((romSpec core).passthrough + eagerOracles core) (extG core adv Prep₀)).run
        (Prep₀, [], (none : ESession gp core))
      return decide (ITSRGRC.Wins (hmsgProblem core) r.2.2.1 r.1.1 r.1.2.1 r.1.2.2)) := by
  unfold eagerExperiment extG
  simp only [ITSRGRC.samplePrepared, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, bind_assoc, pure_bind, simulateQ_spec_query, QueryImpl.passthrough_add,
    QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT',
    hmsgProblem_hash]
  refine bind_congr fun Prep₀ => bind_congr fun r => ?_
  obtain ⟨⟨R, M⟩, Prep, Q, sess⟩ := r
  rfl

open MeasureTheory in
/-- **The ITSR-GRCS advantage as a probability under the flagged handler**, averaged over the
initial prepared list. -/
theorem advantage_eq (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L) :
    ITSRGRCS.advantage (runtime core) adv =
      ∑' Prep₀, Pr[= Prep₀ | $ᵗ Prep gp] *
        Pr[WinsAtG | (simulateQ (KG core) (extG core adv Prep₀)).run (initG core Prep₀)] := by
  rw [ITSRGRCS.advantage, experiment_eq_eager]
  unfold runtime
  rw [ProbCompRuntime.rom_evalDist, evalDist_apply _ MeasurableSet.of_discrete, eager_experiment_eq]
  rw [simulateQ_bind, roSim.run'_liftM_bind, probEvent_bind_eq_tsum]
  refine tsum_congr fun Prep₀ => ?_
  congr 1
  rw [simulateQ_bind, StateT.run'_eq, simulateQ_run_simulateQ, StateT.run_bind,
    run_run_eq_map_flattenStateT]
  have hproj : Prod.map id GState.real <$> (simulateQ (KG core) (extG core adv Prep₀)).run
      (initG core Prep₀) =
      (simulateQ (QueryImpl.flattenStateT
        (composeStateT ((romSpec core).passthrough + eagerOracles core) (Hrom core)))
        (extG core adv Prep₀)).run ((Prep₀, [], (none : ESession gp core)), ∅) := by
    refine map_run_simulateQ_eq_of_query_map_eq (KG core) _ GState.real ?_ (extG core adv Prep₀)
      (initG core Prep₀)
    intro t g
    rw [KG_proj core t g]
  rw [← hproj]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, Functor.map_map, probEvent_map]
  congr 1
  funext z
  simp only [WinsAtG, Set.mem_singleton_iff, Function.comp_apply]
  exact propext ⟨of_decide_eq_true, decide_eq_true⟩


end SphincsG.SW.Proof.ITSR
