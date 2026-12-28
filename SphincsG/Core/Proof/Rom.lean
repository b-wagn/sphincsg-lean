import SphincsG.Core.Oracles

/-!
# Lazy random-oracle facts shared by the proofs

Three generic facts about the lazy random-oracle handler `hashSpec.romImpl` that the
software-assisted decomposition needs and the hardware-only one did not:

* **Dead queries.** A hash query whose answer is discarded does not change the output
  distribution of what follows (`evalDist_randomOracle_dead`), hence neither does a whole
  discarded prefix computation (`evalDist_run'_dead_prefix`). This is lazy sampling: a value
  sampled early and never read is distributed like a value sampled when first read. The
  soundness hop instruments the real second move with a *dead grind* whose only effect is a flag;
  this lemma removes it again.
* **Replay.** A computation that only queries the hash oracles is deterministic once its queries
  are cached: if a run from cache `c` ends in `(r, c₁)`, then from any cache extending `c₁` it
  returns `r` and leaves the cache unchanged (`randomOracle_replay` for one query; the grind
  versions are in `Replay.lean`).
* **Step-to-simulation.** A per-query distribution equality between two handlers (for every
  continuation, under the random-oracle handler) lifts to whole simulations
  (`evalDist_simulateQ_run'_eq_of_step`). It is the tool that turns the dead-query lemma into a
  statement about the instrumented games.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace SphincsG

variable {ι : Type} [DecidableEq ι] {hashSpec : OracleSpec ι}
  [∀ t, SampleableType (hashSpec.Range t)]

/-! ### One query -/

/-- A cached query is answered from the cache, which is left unchanged. -/
theorem randomOracle_run_cached (t : hashSpec.Domain) (c : hashSpec.QueryCache)
    {u : hashSpec.Range t} (h : c t = some u) :
    (hashSpec.randomOracle t).run c = pure (u, c) := by
  rw [randomOracle.run_eq, h]

/-- An uncached query samples its answer and caches it. -/
theorem randomOracle_run_uncached (t : hashSpec.Domain) (c : hashSpec.QueryCache)
    (h : c t = none) :
    (hashSpec.randomOracle t).run c =
      ($ᵗ hashSpec.Range t) >>= fun u => pure (u, c.cacheQuery t u) := by
  rw [randomOracle.run_eq, h]

/-- **Replay of one query.** After a query returned `u` with final cache `c₁`, the query is
answered by `u` from every cache extending `c₁`, without changing the cache. -/
theorem randomOracle_replay {t : hashSpec.Domain} {c : hashSpec.QueryCache}
    {z : hashSpec.Range t × hashSpec.QueryCache}
    (hz : z ∈ support ((hashSpec.randomOracle t).run c)) {c' : hashSpec.QueryCache}
    (hc' : z.2 ≤ c') : (hashSpec.randomOracle t).run c' = pure (z.1, c') := by
  have h := mem_support_randomOracle_run_generic hz
  exact randomOracle_run_cached t c' (QueryCache.le_def.1 hc' h.1)
where
  /-- One random-oracle query returns the value cached afterwards and only extends the cache. -/
  mem_support_randomOracle_run_generic {t : hashSpec.Domain} {c : hashSpec.QueryCache}
      {z : hashSpec.Range t × hashSpec.QueryCache}
      (hz : z ∈ support ((hashSpec.randomOracle t).run c)) : z.2 t = some z.1 ∧ c ≤ z.2 := by
    rw [randomOracle.run_eq] at hz
    split at hz
    · rename_i u hu
      rw [mem_support_pure_iff] at hz
      subst hz
      exact ⟨hu, le_rfl⟩
    · rename_i hnone
      obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      rw [mem_support_pure_iff] at hz
      subst hz
      exact ⟨QueryCache.cacheQuery_self _ _ _, QueryCache.le_cacheQuery _ hnone⟩

/-! ### Dead queries -/

/-- A fresh uniform entry added to the cache at an uncached input is invisible to any program:
the auxiliary form of the dead-query lemma, by induction on the program. -/
theorem evalDist_cacheQuery_uniform_run' (t : hashSpec.Domain) {β : Type} [MeasurableSpace β]
    (ob : OracleComp (unifSpec + hashSpec) β) :
    ∀ (c : hashSpec.QueryCache), c t = none →
      𝒟[($ᵗ hashSpec.Range t : ProbComp _) >>= fun u =>
          (simulateQ hashSpec.romImpl ob).run' (c.cacheQuery t u)] =
        𝒟[(simulateQ hashSpec.romImpl ob).run' c] := by
  induction ob using OracleComp.inductionOn with
  | pure x =>
      intro c _
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      rw [OracleComp.evalDist_bind_const]
  | query_bind t' k ih =>
      intro c hc
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run'_eq, StateT.run_bind, map_bind]
      rcases t' with n | h
      · -- a uniform query: swap it with the dead sample
        simp only [roSim.run_apply_inl, bind_map_left]
        rw [OracleComp.evalDist_bind_bind_swap]
        refine evalDist_bind_congr _ _ _ fun v => ?_
        simpa only [StateT.run'_eq] using ih v c hc
      · simp only [OracleSpec.romImpl_apply_inr]
        by_cases hht : h = t
        · subst hht
          -- the dead entry is read: both sides sample the same fresh value
          rw [randomOracle_run_uncached h c hc]
          simp only [bind_assoc, pure_bind]
          refine evalDist_bind_congr _ _ _ fun u => ?_
          rw [randomOracle_run_cached h _ (QueryCache.cacheQuery_self c h u)]
          simp
        · rcases hh : c h with _ | v
          · -- two fresh entries: commute them
            have hc' : ∀ u, (c.cacheQuery t u) h = none := fun u => by
              rw [QueryCache.cacheQuery_of_ne _ _ hht, hh]
            simp only [randomOracle_run_uncached h _ (hc' _), randomOracle_run_uncached h c hh,
              bind_assoc, pure_bind]
            rw [OracleComp.evalDist_bind_bind_swap]
            refine evalDist_bind_congr _ _ _ fun v => ?_
            have hct : (c.cacheQuery h v) t = none := by
              rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hht), hc]
            have := ih v (c.cacheQuery h v) hct
            simp only [StateT.run'_eq] at this
            rw [← this]
            refine evalDist_bind_congr _ _ _ fun u => ?_
            rw [QueryCache.cacheQuery_comm c hht]
          · -- an entry present on both sides
            have hc' : ∀ u, (c.cacheQuery t u) h = some v := fun u => by
              rw [QueryCache.cacheQuery_of_ne _ _ hht, hh]
            simp only [randomOracle_run_cached h _ (hc' _), randomOracle_run_cached h c hh,
              pure_bind]
            simpa only [StateT.run'_eq] using ih v c hc

/-- **A dead query is a no-op.** Issuing a hash query and discarding its answer does not change
the output distribution of the computation that follows. -/
theorem evalDist_randomOracle_dead (t : hashSpec.Domain) (c : hashSpec.QueryCache) {β : Type}
    [MeasurableSpace β] (ob : OracleComp (unifSpec + hashSpec) β) :
    𝒟[(hashSpec.randomOracle t).run c >>= fun p => (simulateQ hashSpec.romImpl ob).run' p.2] =
      𝒟[(simulateQ hashSpec.romImpl ob).run' c] := by
  rcases hc : c t with _ | u
  · rw [randomOracle_run_uncached t c hc]
    simp only [bind_assoc, pure_bind]
    exact evalDist_cacheQuery_uniform_run' t ob c hc
  · rw [randomOracle_run_cached t c hc, pure_bind]

/-- **A dead prefix is a no-op.** A computation whose result is discarded does not change the
output distribution of what follows, under the lazy random-oracle handler. -/
theorem evalDist_run'_dead_prefix {α β : Type} [MeasurableSpace β]
    (oa : OracleComp (unifSpec + hashSpec) α) (ob : OracleComp (unifSpec + hashSpec) β) :
    ∀ (c : hashSpec.QueryCache),
      𝒟[(simulateQ hashSpec.romImpl (oa >>= fun _ => ob)).run' c] =
        𝒟[(simulateQ hashSpec.romImpl ob).run' c] := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro c; simp
  | query_bind t k ih =>
      intro c
      rw [bind_assoc]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run'_eq, StateT.run_bind, map_bind]
      have hk : ∀ p : (unifSpec + hashSpec).Range t × hashSpec.QueryCache,
          𝒟[(simulateQ hashSpec.romImpl (k p.1 >>= fun _ => ob)).run' p.2] =
            𝒟[(simulateQ hashSpec.romImpl ob).run' p.2] := fun p => ih p.1 p.2
      simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind] at hk
      refine (evalDist_bind_congr _ _ _ hk).trans ?_
      rcases t with n | h
      · simp only [roSim.run_apply_inl, bind_map_left]
        rw [OracleComp.evalDist_bind_const]
      · simp only [OracleSpec.romImpl_apply_inr]
        have := evalDist_randomOracle_dead h c ob
        simp only [StateT.run'_eq] at this
        exact this

/-! ### From steps to simulations -/

/-- **Step-to-simulation.** If two stateful handlers (over the scheme's oracle world) agree, per
query and for every continuation, as output distributions under the random-oracle handler after
projecting the first handler's state, then so do their simulations of any program. -/
theorem evalDist_simulateQ_run'_eq_of_step {κ : Type} {spec : OracleSpec κ} {σ₁ σ₂ : Type}
    (K₁ : QueryImpl spec (StateT σ₁ (OracleComp (unifSpec + hashSpec))))
    (K₂ : QueryImpl spec (StateT σ₂ (OracleComp (unifSpec + hashSpec)))) (proj : σ₁ → σ₂)
    {β : Type} [MeasurableSpace β]
    (hstep : ∀ (t : spec.Domain) (s : σ₁)
      (cont : spec.Range t → σ₂ → OracleComp (unifSpec + hashSpec) β) (c : hashSpec.QueryCache),
      𝒟[(simulateQ hashSpec.romImpl ((K₁ t).run s >>= fun p => cont p.1 (proj p.2))).run' c] =
        𝒟[(simulateQ hashSpec.romImpl ((K₂ t).run (proj s) >>= fun p => cont p.1 p.2)).run' c])
    {α : Type} (oa : OracleComp spec α) :
    ∀ (s : σ₁) (k : α → σ₂ → OracleComp (unifSpec + hashSpec) β) (c : hashSpec.QueryCache),
      𝒟[(simulateQ hashSpec.romImpl
          ((simulateQ K₁ oa).run s >>= fun p => k p.1 (proj p.2))).run' c] =
        𝒟[(simulateQ hashSpec.romImpl
          ((simulateQ K₂ oa).run (proj s) >>= fun p => k p.1 p.2)).run' c] := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro s k c; simp
  | query_bind t oa ih =>
      intro s k c
      have h := hstep t s (fun u s₂ => (simulateQ K₂ (oa u)).run s₂ >>= fun q => k q.1 q.2) c
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, bind_assoc, StateT.run'_eq, map_bind] at h ⊢
      refine Eq.trans ?_ h
      -- rewrite the continuation of the first game by the induction hypothesis
      refine evalDist_bind_congr _ _ _ fun p => ?_
      have := ih p.1.1 p.1.2 k p.2
      simp only [simulateQ_bind, StateT.run_bind, StateT.run'_eq, map_bind] at this
      exact this

end SphincsG


open SLHDSA

namespace SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- Any program only extends the cache. -/
theorem cache_le_of_mem {α : Type} {oa : OracleComp (romSpec core) α}
    {c : (hashSpec core).QueryCache} {z : α × (hashSpec core).QueryCache}
    (hz : z ∈ support ((simulateQ (Hrom core) oa).run c)) : c ≤ z.2 :=
  OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl oa hz

end SphincsG
