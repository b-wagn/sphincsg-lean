import SphincsG.SW.Proof.Rom

/-!
# Replay of the verifier on the argument's table

The verifier of an argument system in the random-oracle model is a computation over the
argument's oracle alone (`NIArg.verify`, `Scheme/Argument.lean`), so under the lazy random
oracle it is deterministic once its queries are in the table:

* `answers_of_mem_support`: after a run that returned `r` with final table `a'`, the computation
  is *answered by* `a'` with result `r` (`Answers a' oa r`): re-running it from `a'` returns `r`
  without sampling and without changing the table;
* `Answers.mono`: being answered by a table is preserved when the table grows.

This is what makes a soundness break recorded during the game still a break at the end of the
game, when the soundness experiment runs the verifier again on the final table.
-/

open OracleComp OracleSpec

namespace SphincsG.SW.Proof

variable {κ : Type} [DecidableEq κ] {aSpec : OracleSpec κ} [∀ t, SampleableType (aSpec.Range t)]
  {α : Type}

/-- A run of the lazy random oracle only extends its table. -/
theorem le_of_mem_support_randomOracle_run (oa : OracleComp aSpec α) (a : aSpec.QueryCache) :
    ∀ z ∈ support ((simulateQ aSpec.randomOracle oa).run a), a ≤ z.2 :=
  OracleComp.simulateQ_run_preservesInv _ (a ≤ ·)
    (QueryImpl.PreservesInv.withCaching_le _ a) oa a le_rfl

/-- The computation `oa` is answered by the table `a` with result `r`: run on the lazy random
oracle from `a`, it returns `r` without sampling and leaves the table unchanged. -/
def Answers (a : aSpec.QueryCache) (oa : OracleComp aSpec α) (r : α) : Prop :=
  (simulateQ aSpec.randomOracle oa).run a = pure (r, a)

/-- **Replay.** After a run of `oa` that returned `z.1` with final table `z.2`, the computation is
answered by the final table with the same result. -/
theorem answers_of_mem_support {oa : OracleComp aSpec α} {a : aSpec.QueryCache}
    {z : α × aSpec.QueryCache} (hz : z ∈ support ((simulateQ aSpec.randomOracle oa).run a)) :
    Answers z.2 oa z.1 := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [Answers]
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨p, hp, hz⟩ := hz
      have h1 := randomOracle_replay.mem_support_randomOracle_run_generic hp
      have h2 := le_of_mem_support_randomOracle_run (k p.1) p.2 z hz
      have h3 : z.2 t = some p.1 := QueryCache.le_def.1 h2 h1.1
      unfold Answers
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      rw [randomOracle_run_cached t z.2 h3, pure_bind]
      exact ih p.1 hz

/-- Being answered by a table is preserved when the table grows. -/
theorem Answers.mono {oa : OracleComp aSpec α} {a a' : aSpec.QueryCache} {r : α}
    (h : Answers a oa r) (hle : a ≤ a') : Answers a' oa r := by
  induction oa using OracleComp.inductionOn generalizing a a' with
  | pure x =>
      unfold Answers at h ⊢
      simp only [simulateQ_pure, StateT.run_pure] at h ⊢
      have := congrArg support h
      simp only [support_pure, Set.singleton_eq_singleton_iff, Prod.mk.injEq] at this
      rw [this.1]
  | query_bind t k ih =>
      unfold Answers at h ⊢
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind] at h ⊢
      rcases hc : a t with _ | u
      · exfalso
        rw [randomOracle_run_uncached t a hc] at h
        simp only [bind_assoc, pure_bind] at h
        have hmem : (r, a) ∈ support (($ᵗ aSpec.Range t) >>= fun u =>
            (simulateQ aSpec.randomOracle (k u)).run (a.cacheQuery t u)) := by
          rw [h]; simp
        obtain ⟨u, -, hu⟩ := (mem_support_bind_iff _ _ _).1 hmem
        have hle' := le_of_mem_support_randomOracle_run (k u) _ _ hu
        have := QueryCache.le_def.1 hle' (QueryCache.cacheQuery_self a t u)
        rw [hc] at this
        cases this
      · rw [randomOracle_run_cached t a hc, pure_bind] at h
        rw [randomOracle_run_cached t a' (QueryCache.le_def.1 hle hc), pure_bind]
        exact ih u h hle

end SphincsG.SW.Proof
