import SphincsG.SW.Proof.ITSR.Rom.Ghost
import SphincsG.SW.Proof.ITSR.Rom.GameProj

/-!
# The step inequalities, except `Start`

For every query of the adversary, the expected potential after the flagged handler's step is at
most the potential before, the budget of the query's class being consumed
(`probEvent_le_potential_budget`'s `hstep`). This file treats the queries whose step is a
cache-only or bookkeeping-only change of the state, by the per-`pot₀` lemmas
`pot₀_cacheQuery_other`, `pot₀_cacheQuery_grind_le`, `pot₀_hmsg_le`, `pot₀_reset_le` and
`pot₀_finish_le`; `Start.lean` treats the grinding loop.

* uniform sampling and hash queries other than `H_msg`/`H^grind`: the bookkeeping is unchanged;
* `H^grind`: at most one new known seed, paid by the `H^grind` budget;
* `H_msg`: a fresh digest is a new candidate (the hardware `newCand_le`/`sum_newCandBound`), and
  every ghost's own term takes the same Pascal step (`candT_cq_le`, `sum_qInst_ghostB_le`);
* `Reset`: the multiplicities are redrawn, `B` presence draws are consumed, and a pending hit
  becomes a ghost (the potential already averaged over its refill);
* `Finish`: the pending hit is committed, which only removes its own term; the step costs no
  budget.

The potential is `⊤` on states violating the invariant `Good`, so the step from such a state is
trivial, and every step preserves `Good` (`KG_good`); flagged states stay flagged (`KG_flag`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.SW.Proof.ITSR

open SphincsG SphincsG.SW SphincsG.SW.Proof SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Query classes and costs -/

/-- `Reset` queries. -/
abbrev IsResetQ : (advSpec gp core).Domain → Prop := fun t => t matches .inr (.inl _)

/-- `Start` queries. -/
abbrev IsStartQ : (advSpec gp core).Domain → Prop := fun t => t matches .inr (.inr (.inl _))

/-- The budget consumed by a query (`Finish` is free). -/
abbrev cost (t : (advSpec gp core).Domain) : Budget :=
  queryCost (IsHmsgQuery core) (IsGrindQuery core) (IsResetQ core) (IsStartQ core) t

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma cost_unif (n : ℕ) : cost core (.inl (.inl n)) = 0 := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
lemma cost_hash_other (t : (hashSpec core).Domain) (h1 : NotHmsg core t) (h2 : NotGrind core t) :
    cost core (.inl (.inr t)) = 0 := by
  rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
  · simp [cost, queryCost, IsHmsgQuery, IsGrindQuery]
  · exact absurd rfl (h1 R (pk, r, m))
  · exact absurd rfl (h2 W ctr)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma cost_hmsg (R : core.Y) (M : HmsgInput core) :
    cost core (.inl (.inr (hIdx core R M))) = (1, 0, 0, 0) := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery, hIdx]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma cost_grind (W : core.W) (ctr : ℕ) :
    cost core (.inl (.inr (gIdx core W ctr))) = (0, 1, 0, 0) := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery, gIdx]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma cost_reset : cost core (.inr (.inl ())) = (0, 0, 1, 0) := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma cost_start (M : HmsgInput core) : cost core (.inr (.inr (.inl M))) = (0, 0, 0, 1) := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma cost_finish : cost core (.inr (.inr (.inr ()))) = 0 := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery]

/-! ### Run shapes and supports -/

theorem gStep_support (t : (hashSpec core).Domain) (g : GState core) (z)
    (hz : z ∈ support ((gStep core t).run g)) :
    ∃ c', z.2 = { g with cache := c' } ∧ g.cache ≤ c' ∧ c' t = some z.1 := by
  rw [gStep_run] at hz
  split at hz
  · rename_i u hu
    rw [mem_support_pure_iff] at hz; subst hz
    exact ⟨g.cache, rfl, le_rfl, hu⟩
  · rename_i hn
    obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz; subst hz
    exact ⟨_, rfl, QueryCache.le_cacheQuery _ hn, QueryCache.cacheQuery_self _ _ _⟩

theorem gLoop_support (M : HmsgInput core) (W : core.W) (fuel ctr : ℕ) (g : GState core) (z)
    (hz : z ∈ support ((gLoop core M W ctr fuel).run g)) :
    ∃ c', z.2 = { g with cache := c' } ∧ g.cache ≤ c' := by
  rw [gLoop_run, support_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact ⟨p.2, rfl, cache_le_of_mem core hp⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gReset_run (g : GState core) :
    (gReset core).run g = ($ᵗ Prep gp : ProbComp _) >>= fun P =>
      pure (P, { g with Prep := P, ghosts := g.ghosts ++ sessGhost core g.sess, sess := none }) := by
  simp [gReset, StateT.run_bind, StateT.run_modify]

theorem gStart_run_open (M : HmsgInput core) (g : GState core) {x} (hs : g.sess = some x) :
    (gStart core M).run g = pure (none, g) := by
  simp [gStart, StateT.run_bind, StateT.run_get, hs]

theorem gStart_run_closed (M : HmsgInput core) (g : GState core) (hs : g.sess = none) :
    (gStart core M).run g = ($ᵗ core.W : ProbComp _) >>= fun W =>
      (gLoop core M W 0 gp.params.L).run (if KnownSeed core g.cache W then { g with flag := true } else g)
        >>= fun p => pure (some W, { p.2 with sess := some (M, W, p.1) }) := by
  obtain ⟨P, Q, c, flag, G, sess⟩ := g
  simp only at hs
  subst hs
  simp only [gStart, StateT.run_bind, StateT.run_get, pure_bind, liftM_run_StateT', liftM_self,
    bind_assoc]
  refine bind_congr fun W => ?_
  split_ifs with hk
  · simp [gFlag, StateT.run_bind, StateT.run_modify]
  · simp [StateT.run_bind, StateT.run_modify]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gFinish_run_none (g : GState core) (hs : g.sess = none) :
    (gFinish core).run g = pure (none, g) := by
  simp [gFinish, StateT.run_bind, StateT.run_get, hs]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gFinish_run_miss (g : GState core) {M : HmsgInput core} {W : core.W}
    (hs : g.sess = some (M, W, none)) :
    (gFinish core).run g = pure (none, { g with sess := none }) := by
  simp [gFinish, StateT.run_bind, StateT.run_get, StateT.run_set, hs]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gFinish_run_hit (g : GState core) {M : HmsgInput core} {W : core.W} {ctr : ℕ}
    {i : Fin gp.params.B} {R : core.Y} {y : Dig gp} (hs : g.sess = some (M, W, some (ctr, i, R, y))) :
    (gFinish core).run g = ($ᵗ Inst gp : ProbComp _) >>= fun I' =>
      pure (some (R, y, i, I'), { g with Prep := g.Prep.set i I', Q := g.Q ++ [(R, M, y)], sess := none }) := by
  simp [gFinish, StateT.run_bind, StateT.run_get, StateT.run_set, hs]

/-! ### Flags and the invariant are preserved -/

theorem KG_flag (t : (advSpec gp core).Domain) (g : GState core) (z)
    (hz : z ∈ support ((KG core t).run g)) (hs : g.flag = true) : z.2.flag = true := by
  rcases t with (n | t) | (⟨⟩ | (M | ⟨⟩))
  · simp only [KG, StateT.run_lift] at hz
    obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz; subst hz; exact hs
  · obtain ⟨c', hz, -, -⟩ := gStep_support core t g z hz
    rw [hz]; exact hs
  · simp only [KG] at hz
    rw [gReset_run] at hz
    obtain ⟨P, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz; subst hz; exact hs
  · simp only [KG] at hz
    rcases hsess : g.sess with _ | x
    · rw [gStart_run_closed core M g hsess] at hz
      obtain ⟨W, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      rw [mem_support_pure_iff] at hz; subst hz
      obtain ⟨c', hp, -⟩ := gLoop_support core M W _ _ _ p hp
      show p.2.flag = true
      rw [hp]
      split_ifs <;> simp [hs]
    · rw [gStart_run_open core M g hsess] at hz
      rw [mem_support_pure_iff] at hz; subst hz; exact hs
  · simp only [KG] at hz
    rcases hsess : g.sess with _ | ⟨M, W, _ | ⟨ctr, i, R, y⟩⟩
    · rw [gFinish_run_none core g hsess, mem_support_pure_iff] at hz; subst hz; exact hs
    · rw [gFinish_run_miss core g hsess, mem_support_pure_iff] at hz; subst hz; exact hs
    · rw [gFinish_run_hit core g hsess] at hz
      obtain ⟨I', -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      rw [mem_support_pure_iff] at hz; subst hz; exact hs

/-- A flagged state has expected potential at most `1` after any query. -/
theorem expect_KG_flag (t : (advSpec gp core).Domain) (b : Budget) (g : GState core)
    (hs : g.flag = true) : expect ((KG core t).run g) (fun z => pot core b z.2) ≤ 1 :=
  expect_le_of_le fun z hz => (pot_flag core b (KG_flag core t g z hz hs)).le

/-- The step inequality reduces to unflagged states satisfying the invariant. -/
theorem step_of_good (t : (advSpec gp core).Domain) (b : Budget) (g : GState core)
    (h : g.flag = false → Good core g →
      expect ((KG core t).run g) (fun z => pot core b z.2) ≤ pot core (b + cost core t) g) :
    expect ((KG core t).run g) (fun z => pot core b z.2) ≤ pot core (b + cost core t) g := by
  by_cases hf : g.flag = true
  · exact (expect_KG_flag core t b g hf).trans (pot_flag core _ hf).ge
  · have hf' : g.flag = false := by simpa using hf
    by_cases hg : Good core g
    · exact h hf' hg
    · rw [pot_of_bad core _ hf' hg]; exact le_top

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem good_cache {g : GState core} (hg : Good core g) {c' : Cache core} (hc : g.cache ≤ c') :
    Good core { g with cache := c' } :=
  Cached.mono core hc hg

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem good_reset {g : GState core} (hg : Good core g) (P : Prep gp) :
    Good core { g with Prep := P, ghosts := g.ghosts ++ sessGhost core g.sess, sess := none } := by
  refine cached_of_mem_iff core (fun t => ?_) hg
  simp [sessGhost, List.mem_append]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cached_of_subset {c : Cache core} {Q Q' : Trans gp core} (h : ∀ t ∈ Q', t ∈ Q)
    (hQ : Cached core c Q) : Cached core c Q' :=
  fun t ht => hQ t (h t ht)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem good_closeSess {g : GState core} (hg : Good core g) : Good core { g with sess := none } := by
  refine cached_of_subset core (fun t ht => ?_) hg
  simp only [sessGhost, List.append_nil, List.mem_append] at ht ⊢
  tauto

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem good_commit {g : GState core} (hg : Good core g) {M : HmsgInput core} {W : core.W} {ctr : ℕ}
    {i : Fin gp.params.B} {R : core.Y} {y : Dig gp} (hs : g.sess = some (M, W, some (ctr, i, R, y)))
    (I' : Inst gp) :
    Good core { g with Prep := g.Prep.set i I', Q := g.Q ++ [(R, M, y)], sess := none } := by
  refine cached_of_mem_iff core (fun t => ?_) hg
  simp [sessGhost, hs, List.mem_append]
  tauto

/-! ### Cache-only steps of `pot₀` -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem coreE_congr_cache (P : Prep gp) (Q G : Trans gp core) {c c' : Cache core}
    (hc : ∀ R M, c' (hIdx core R M) = c (hIdx core R M)) (E : Finset (core.Y × HmsgInput core))
    (w : ℝ≥0∞) (n F : ℕ) : coreE core P Q G c' E w n F = coreE core P Q G c E w n F := by
  unfold coreE mainE candSumT avgA ghostSum ghostT
  rw [Finset.sum_congr rfl fun RM _ => candT_congr core (s := mk core P (Q ++ G) c)
      (s' := mk core P (Q ++ G) c') rfl rfl hc E w n F RM,
    Finset.sum_congr rfl fun I _ => instA_congr core (s := mk core P (Q ++ G) c)
      (s' := mk core P (Q ++ G) c') rfl rfl hc E w n F I,
    Finset.sum_congr rfl fun p _ => candT_congr core (s := mk core P (Qminus core (Q ++ G) p) c)
      (s' := mk core P (Qminus core (Q ++ G) p) c') rfl rfl hc E w n F p]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The potential ignores cache entries other than `H_msg` and `H^grind`. -/
theorem pot₀_cacheQuery_other (b : Budget) (P : Prep gp) (Q G : Trans gp core) (c : Cache core)
    {t : (hashSpec core).Domain} (u : (hashSpec core).Range t) (h1 : NotHmsg core t)
    (h2 : NotGrind core t) : pot₀ core b P Q G (c.cacheQuery t u) = pot₀ core b P Q G c := by
  by_cases hfin : (hmsgSet core c).Finite
  · have hfin' : (hmsgSet core (c.cacheQuery t u)).Finite :=
      (finite_cacheQuery_of_notHmsg core u h1).2 hfin
    rw [pot₀_of_finite core b P Q G hfin', pot₀_of_finite core b P Q G hfin,
      toFinset_cacheQuery_of_notHmsg core h1 hfin hfin',
      coreE_congr_cache core P Q G (fun R M => QueryCache.cacheQuery_of_ne _ _ (h1 R M).symm)]
    unfold res
    rw [seeds_cacheQuery_of_notGrind core _ u h2]
  · rw [pot₀_of_infinite core b P Q G (c := c.cacheQuery t u)
      (fun h => hfin ((finite_cacheQuery_of_notHmsg core (c := c) u h1).1 h)),
      pot₀_of_infinite core b P Q G hfin]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem res_grind_le (b : Budget) (c : Cache core) (W : core.W) (ctr : ℕ) (R : core.Y) :
    res core b (c.cacheQuery (gIdx core W ctr) R) ≤ res core (b + (0, 1, 0, 0)) c := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [res, Budget.grind, Budget.target, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
  refine add_le_add (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left ?_ zero_le) _) le_rfl
  calc seeds core (c.cacheQuery (gIdx core W ctr) R) + b2 ≤ seeds core c + 1 + b2 := by
        gcongr
        exact seeds_cacheQuery_grind_le core _ W ctr R
    _ = seeds core c + (b2 + 1) := by ring

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H^grind` queries: at most one new known seed. -/
theorem pot₀_cacheQuery_grind_le (b : Budget) (P : Prep gp) (Q G : Trans gp core) (c : Cache core)
    (W : core.W) (ctr : ℕ) (R : core.Y) :
    pot₀ core b P Q G (c.cacheQuery (gIdx core W ctr) R) ≤ pot₀ core (b + (0, 1, 0, 0)) P Q G c := by
  have h1 := notHmsg_gIdx core W ctr
  by_cases hfin : (hmsgSet core c).Finite
  · have hfin' : (hmsgSet core (c.cacheQuery (gIdx core W ctr) R)).Finite :=
      (finite_cacheQuery_of_notHmsg core (t := gIdx core W ctr) R h1).2 hfin
    rw [pot₀_of_finite core b P Q G hfin', pot₀_of_finite core _ P Q G hfin,
      toFinset_cacheQuery_of_notHmsg core h1 hfin hfin', wgt_add_grind, nDraws_add_grind,
      Fcnt_add_grind,
      coreE_congr_cache core P Q G (fun R' M' => QueryCache.cacheQuery_of_ne _ _ (h1 R' M').symm)]
    exact add_le_add le_rfl (res_grind_le core b c W ctr R)
  · rw [pot₀_of_infinite core b P Q G (c := c.cacheQuery (gIdx core W ctr) R)
      (fun h => hfin ((finite_cacheQuery_of_notHmsg core (c := c) (t := gIdx core W ctr) R h1).1 h)),
      pot₀_of_infinite core _ P Q G hfin]

/-! ### A fresh `H_msg` digest -/

omit [SampleableType (Bytes gp.params.m)] in
theorem sum_digest_finset_sum {ι : Type} (T : Finset ι)
    (X : Inst gp → (Fin gp.params.toParams.k → LeafIdx gp) → ι → ℝ≥0∞) :
    ∑ I₀ : Inst gp, ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * ∑ p ∈ T, X I₀ ℓ p =
      ∑ p ∈ T, ∑ I₀ : Inst gp, qInst gp * ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * X I₀ ℓ p := by
  calc ∑ I₀ : Inst gp, ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * ∑ p ∈ T, X I₀ ℓ p
      = ∑ I₀ : Inst gp, ∑ p ∈ T, ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
          qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * X I₀ ℓ p :=
        Finset.sum_congr rfl fun I₀ _ => by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ p ∈ T, ∑ I₀ : Inst gp, ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
          qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * X I₀ ℓ p := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun I₀ _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ℓ _ => by ring

omit [SampleableType (Bytes gp.params.m)] in
theorem sum_digest_const (x : ℝ≥0∞) :
    ∑ _I₀ : Inst gp, ∑ _ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * x = x := by
  have h : ∑ _ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * x = qInst gp * x := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_prod_pLeaf, mul_one]
  simp_rw [h]
  exact sum_qInst_const x

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem res_add_hmsg (b : Budget) (c : Cache core) : res core (b + (1, 0, 0, 0)) c = res core b c := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp [res, Budget.grind, Budget.target]

omit [SampleableType core.Y] in
/-- **`H_msg` queries**, for every ghost list whose pairs are cached. -/
theorem pot₀_hmsg_le (b : Budget) (P : Prep gp) (Q G : Trans gp core) (c : Cache core) (R : core.Y)
    (M : HmsgInput core) (hRM : c (hIdx core R M) = none) (hG : Cached core c G) :
    expect ($ᵗ Dig gp) (fun y => pot₀ core b P Q G (c.cacheQuery (hIdx core R M) y)) ≤
      pot₀ core (b + (1, 0, 0, 0)) P Q G c := by
  by_cases hfin : (hmsgSet core c).Finite
  · have hfin' : ∀ y : Dig gp, (hmsgSet core (c.cacheQuery (hIdx core R M) y)).Finite :=
      fun y => (finite_cacheQuery_hmsg core R M y).2 hfin
    have hE : (R, M) ∉ hfin.toFinset := by rw [mem_toFinset_hmsgSet, hRM]; simp
    set E := hfin.toFinset with hEdef
    set w := wgt core b
    set n := nDraws gp b
    set F := Fcnt gp b
    set s : FState core := mk core P (Q ++ G) c with hsdef
    -- ghost pairs are entries other than the new one
    have hGP : ∀ p ∈ ghostPairs core Q G, p ∈ E := fun p hp => by
      rw [hEdef, Set.Finite.mem_toFinset]
      exact mem_hmsgSet_of_mem_pairs core hG (Finset.mem_sdiff.1 hp).1
    -- the pointwise bound
    let Gg : Inst gp → (Fin gp.params.toParams.k → LeafIdx gp) → ℝ≥0∞ := fun I₀ ℓ =>
      ∑ p ∈ ghostPairs core Q G, (candT core (mk core P (Qminus core (Q ++ G) p) c) E w n F p +
        candTx core (mk core P (Qminus core (Q ++ G) p) c) E w n F I₀ ℓ p)
    let Gf : Inst gp → (Fin gp.params.toParams.k → LeafIdx gp) → ℝ≥0∞ := fun I₀ ℓ =>
      newCandBound core s E w n F I₀ ℓ + Gg I₀ ℓ
    have hpt : ∀ y : Dig gp, pot₀ core b P Q G (c.cacheQuery (hIdx core R M) y) ≤
        Gf (instOf y) (leafVec y) + res core b c := by
      intro y
      rw [pot₀_of_finite core b P Q G (hfin' y), toFinset_cacheQuery_hmsg core hfin (hfin' y)]
      unfold coreE ghostSum ghostT
      have hres : res core b (c.cacheQuery (hIdx core R M) y) = res core b c := by
        unfold res
        rw [seeds_cacheQuery_of_notGrind core _ (t := hIdx core R M) y (notGrind_hIdx core R M)]
      rw [hres]
      refine add_le_add (add_le_add ?_ ?_) le_rfl
      · exact newCand_le core s R M y hE w n F
      · refine Finset.sum_le_sum fun p hp => ?_
        exact candT_cq_le core (mk core P (Qminus core (Q ++ G) p) c) R M y hE w n F (hGP p hp)
    refine (expect_mono fun y _ => hpt y).trans ?_
    rw [expect_add]
    refine le_trans (add_le_add (le_refl (expect ($ᵗ Dig gp) fun y => Gf (instOf y) (leafVec y)))
      (expect_const_le _ (res core b c))) ?_
    rw [expect_uniform, sum_uniform_digest]
    simp only [Gf, mul_add, Finset.sum_add_distrib]
    simp only [Gg]
    rw [sum_digest_finset_sum]
    rw [pot₀_of_finite core _ P Q G hfin, wgt_add_hmsg, nDraws_add_hmsg, Fcnt_add_hmsg, res_add_hmsg]
    unfold coreE
    refine add_le_add (add_le_add ?_ ?_) le_rfl
    · have := sum_newCandBound core s (E := E) w n F
      unfold mainE
      push_cast
      exact this
    · unfold ghostSum ghostT
      refine Finset.sum_le_sum (s := ghostPairs core Q G) fun p _ => ?_
      simp_rw [sum_pLeaf_candTx]
      exact sum_qInst_ghostB_le core _ E w n F p
  · have : ∀ y : Dig gp, pot₀ core b P Q G (c.cacheQuery (hIdx core R M) y) = 1 := fun y =>
      pot₀_of_infinite core b P Q G (fun h => hfin ((finite_cacheQuery_hmsg core R M y).1 h))
    simp_rw [this]
    rw [pot₀_of_infinite core _ P Q G hfin]
    exact expect_const_le _ _

/-! ### `Reset` -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem expect_candT_prepared (Q' : Trans gp core) (c : Cache core)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (RM : core.Y × HmsgInput core)
    (P' : Prep gp) :
    expect ($ᵗ Prep gp) (fun P => candT core (mk core P Q' c) E w n F RM) ≤
      candT core (mk core P' Q' c) E w (n + gp.params.B) F RM := by
  unfold candT
  rw [expect_powSum]
  refine powSum_mono_g fun S _ => ?_
  rcases hy : c (hIdx core RM.1 RM.2) with _ | y
  · rw [gC_of_none core (mk core P' Q' c) w _ F RM hy S]
    refine expect_le_of_le fun P _ => ?_
    rw [gC_of_none core (mk core P Q' c) w n F RM hy S]
  · rw [gC_of_some core (mk core P' Q' c) w _ F RM hy S]
    by_cases hfr : Fresh3 core Q' RM y
    · have h1 : (fun P => gC core (mk core P Q' c) w n F RM S) = fun P =>
          cind core (mk core P' Q' c) (instOf y) S *
            Fterm (pLeaf gp) (qInst gp) (σS core (mk core P' Q' c) S y) (uCount P (instOf y)) n
              (xw gp w) F := by
        funext P
        rw [gC_of_some core (mk core P Q' c) w n F RM hy S, ite_eq_left hfr]
        rfl
      rw [h1, ite_eq_left hfr, expect_mul_left]
      exact mul_le_mul_of_nonneg_left (expect_Fterm_prepared (gp := gp) _ _ _ _ _ _) zero_le
    · rw [ite_eq_right hfr]
      refine expect_le_of_le fun P _ => ?_
      rw [gC_of_some core (mk core P Q' c) w n F RM hy S, ite_eq_right hfr]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem expect_instA_prepared (Q' : Trans gp core) (c : Cache core)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) (P' : Prep gp) :
    expect ($ᵗ Prep gp) (fun P => instA core (mk core P Q' c) E w n F I) ≤
      instA core (mk core P' Q' c) E w (n + gp.params.B) F I := by
  unfold instA
  rw [expect_powSum]
  refine powSum_mono_g fun S _ => ?_
  have h1 : (fun P => gI core (mk core P Q' c) w n F I S) = fun P =>
      cind core (mk core P' Q' c) I S *
        Fterm (pLeaf gp) (qInst gp) (σIS core (mk core P' Q' c) I S) (uCount P I) n (xw gp w) F := rfl
  rw [h1, expect_mul_left]
  exact mul_le_mul_of_nonneg_left (expect_Fterm_prepared (gp := gp) _ _ _ _ _ _) zero_le

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem res_add_reset (b : Budget) (c : Cache core) : res core (b + (0, 0, 1, 0)) c = res core b c := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp [res, Budget.grind, Budget.target]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **`Reset`**: the expected potential at a fresh prepared list is below the potential at any
prepared list, with `B` presence draws consumed. -/
theorem pot₀_reset_le (b : Budget) (Q G : Trans gp core) (c : Cache core) (P' : Prep gp) :
    expect ($ᵗ Prep gp) (fun P => pot₀ core b P Q G c) ≤ pot₀ core (b + (0, 0, 1, 0)) P' Q G c := by
  by_cases hfin : (hmsgSet core c).Finite
  · have hP : ∀ P, pot₀ core b P Q G c =
        coreE core P Q G c hfin.toFinset (wgt core b) (nDraws gp b) (Fcnt gp b) + res core b c :=
      fun P => pot₀_of_finite core b P Q G hfin
    simp_rw [hP]
    rw [pot₀_of_finite core _ P' Q G hfin, wgt_add_reset, nDraws_add_reset, Fcnt_add_reset,
      res_add_reset]
    unfold coreE mainE candSumT avgA ghostSum ghostT
    simp only [expect_add, expect_mul_left, expect_finset_sum]
    refine add_le_add (add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le)) ?_) (expect_const_le _ _)
    · exact Finset.sum_le_sum fun RM _ => expect_candT_prepared core _ c _ _ _ _ RM P'
    · exact Finset.sum_le_sum fun I _ => expect_instA_prepared core _ c _ _ _ _ I P'
    · exact Finset.sum_le_sum fun p _ => expect_candT_prepared core _ c _ _ _ _ p P'
  · have : ∀ P, pot₀ core b P Q G c = 1 := fun P => pot₀_of_infinite core b P Q G hfin
    simp_rw [this]
    rw [pot₀_of_infinite core _ P' Q G hfin]
    exact expect_const_le _ _

/-! ### `Finish` -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Committing a ghost only removes its own term. -/
theorem pot₀_finish_le (b : Budget) (P : Prep gp) (Q G : Trans gp core) (c : Cache core)
    (t : Tgt gp core) : pot₀ core b P (Q ++ [t]) G c ≤ pot₀ core b P Q (G ++ [t]) c := by
  by_cases hfin : (hmsgSet core c).Finite
  · rw [pot₀_of_finite core b _ _ _ hfin, pot₀_of_finite core b _ _ _ hfin]
    refine add_le_add ?_ le_rfl
    unfold coreE
    have hmem : ∀ x, x ∈ Q ++ [t] ++ G ↔ x ∈ Q ++ (G ++ [t]) := by
      intro x
      simp only [List.mem_append, List.mem_singleton]
      tauto
    refine add_le_add (le_of_eq (mainE_congr_mem core (s := mk core P (Q ++ (G ++ [t])) c)
      (s' := mk core P (Q ++ [t] ++ G) c) rfl rfl hmem _ _ _ _)) ?_
    unfold ghostSum
    calc ∑ p ∈ ghostPairs core (Q ++ [t]) G, ghostT core P (Q ++ [t] ++ G) c _ _ _ _ p
        = ∑ p ∈ ghostPairs core (Q ++ [t]) G, ghostT core P (Q ++ (G ++ [t])) c _ _ _ _ p :=
          Finset.sum_congr rfl fun p _ => ghostT_congr_mem core P hmem c _ _ _ _ p
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => zero_le
          simp only [ghostPairs, Finset.mem_sdiff, pairs_append, Finset.mem_union] at hp ⊢
          exact ⟨Or.inl hp.1, fun h => hp.2 (Or.inl h)⟩
  · rw [pot₀_of_infinite core b _ _ _ hfin, pot₀_of_infinite core b _ _ _ hfin]

/-! ### The steps -/

/-- One lazily sampled oracle step, bounded pointwise. -/
theorem expect_gStep_le (t : (hashSpec core).Domain) (g : GState core) (f : GState core → ℝ≥0∞)
    (x : ℝ≥0∞) (hsome : ∀ u, g.cache t = some u → f g ≤ x)
    (hnone : g.cache t = none → ∀ u, f { g with cache := g.cache.cacheQuery t u } ≤ x) :
    expect ((gStep core t).run g) (fun z => f z.2) ≤ x := by
  rw [gStep_run]
  rcases h : g.cache t with _ | u
  · simp only [expect_bind, expect_pure]
    exact expect_le_of_le fun u _ => hnone h u
  · simp only [expect_pure]
    exact hsome u h

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The potential of a cache-only successor, from a pointwise bound on `pot₀`. -/
theorem pot₁_cache_le (b b' : Budget) (g : GState core) (c' : Cache core)
    (h : ∀ P G, pot₀ core b P g.Q G c' ≤ pot₀ core b' P g.Q G g.cache) :
    pot₁ core b { g with cache := c' } ≤ pot₁ core b' g := by
  obtain ⟨P, Q, c, flag, G, sess⟩ := g
  simp only at h
  rcases sess with _ | ⟨M, W, _ | ⟨ctr, i, R, y⟩⟩
  · simp only [pot₁]; exact h _ _
  · simp only [pot₁]; exact h _ _
  · simp only [pot₁]
    exact Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left (h _ _) zero_le

/-- Uniform sampling. -/
theorem step_unif (n : ℕ) (b : Budget) (g : GState core) :
    expect ((KG core (.inl (.inl n))).run g) (fun z => pot core b z.2) ≤
      pot core (b + cost core (.inl (.inl n))) g := by
  rw [cost_unif, add_zero]
  simp only [KG, StateT.run_lift, expect_bind, expect_pure]
  exact expect_const_le _ _

/-- Hash queries other than `H_msg` and `H^grind`. -/
theorem step_hash_other (t : (hashSpec core).Domain) (h1 : NotHmsg core t) (h2 : NotGrind core t)
    (b : Budget) (g : GState core) :
    expect ((KG core (.inl (.inr t))).run g) (fun z => pot core b z.2) ≤
      pot core (b + cost core (.inl (.inr t))) g := by
  refine step_of_good core _ b g fun hf hg => ?_
  rw [cost_hash_other core t h1 h2, add_zero]
  simp only [KG]
  refine expect_gStep_le core t g (pot core b) _ (fun _ _ => le_rfl) fun hn u => ?_
  rw [pot_of_good core b (g := { g with cache := g.cache.cacheQuery t u }) hf
      (good_cache core hg (QueryCache.le_cacheQuery _ hn)), pot_of_good core b hf hg]
  exact pot₁_cache_le core b b g _ fun P G => (pot₀_cacheQuery_other core b P g.Q G g.cache u h1 h2).le

/-- `H^grind` queries. -/
theorem step_grind (W : core.W) (ctr : ℕ) (b : Budget) (g : GState core) :
    expect ((KG core (.inl (.inr (gIdx core W ctr)))).run g) (fun z => pot core b z.2) ≤
      pot core (b + cost core (.inl (.inr (gIdx core W ctr)))) g := by
  refine step_of_good core _ b g fun hf hg => ?_
  rw [cost_grind]
  simp only [KG]
  refine expect_gStep_le core _ g (pot core b) _ (fun _ _ => pot_mono core _ _ _ ?_) fun hn R => ?_
  · obtain ⟨b1, b2, b3, b4⟩ := b; simp [Prod.le_def]
  · rw [pot_of_good core b (g := { g with cache := g.cache.cacheQuery (gIdx core W ctr) R }) hf
        (good_cache core hg (QueryCache.le_cacheQuery _ hn)), pot_of_good core _ hf hg]
    exact pot₁_cache_le core b _ g _ fun P G => pot₀_cacheQuery_grind_le core b P g.Q G g.cache W ctr R

/-- `H_msg` queries. -/
theorem step_hmsg (R : core.Y) (M : HmsgInput core) (b : Budget) (g : GState core) :
    expect ((KG core (.inl (.inr (hIdx core R M)))).run g) (fun z => pot core b z.2) ≤
      pot core (b + cost core (.inl (.inr (hIdx core R M)))) g := by
  refine step_of_good core _ b g fun hf hg => ?_
  rw [cost_hmsg]
  simp only [KG]
  have hmono : b ≤ b + (1, 0, 0, 0) := by obtain ⟨b1, b2, b3, b4⟩ := b; simp [Prod.le_def]
  rw [gStep_run]
  rcases h : g.cache (hIdx core R M) with _ | y
  · simp only [expect_bind, expect_pure, uniform_range_hIdx]
    obtain ⟨P, Q, c, flag, G, sess⟩ := g
    simp only at hf h
    subst hf
    have hcached : Cached core c (Q ++ G ++ sessGhost core sess) := hg
    rw [cached_append, cached_append] at hcached
    have hpg : ∀ y : Dig gp, pot core b ⟨P, Q, c.cacheQuery (hIdx core R M) y, false, G, sess⟩ =
        pot₁ core b ⟨P, Q, c.cacheQuery (hIdx core R M) y, false, G, sess⟩ := fun y =>
      pot_of_good core b rfl (good_cache core hg (QueryCache.le_cacheQuery _ h))
    simp_rw [hpg]
    rw [pot_of_good core _ rfl hg]
    rcases sess with _ | ⟨M', W, _ | ⟨ctr, i, R', y'⟩⟩
    · simp only [pot₁]
      exact pot₀_hmsg_le core b _ _ _ _ R M h hcached.1.2
    · simp only [pot₁]
      exact pot₀_hmsg_le core b _ _ _ _ R M h hcached.1.2
    · simp only [pot₁]
      rw [expect_sum]
      refine Finset.sum_le_sum fun I' _ => ?_
      rw [expect_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine pot₀_hmsg_le core b _ _ _ _ R M h ?_
      rw [cached_append]
      exact ⟨hcached.1.2, hcached.2⟩
  · simp only [expect_pure]
    exact pot_mono core _ _ _ hmono

/-- `Reset` queries. -/
theorem step_reset (b : Budget) (g : GState core) :
    expect ((KG core (.inr (.inl ()))).run g) (fun z => pot core b z.2) ≤
      pot core (b + cost core (.inr (.inl ()))) g := by
  refine step_of_good core _ b g fun hf hg => ?_
  rw [cost_reset]
  simp only [KG]
  rw [gReset_run]
  simp only [expect_bind, expect_pure]
  obtain ⟨P₀, Q, c, flag, G, sess⟩ := g
  simp only at hf
  subst hf
  have hgood : ∀ P, pot core b ⟨P, Q, c, false, G ++ sessGhost core sess, none⟩ =
      pot₀ core b P Q (G ++ sessGhost core sess) c := by
    intro P
    rw [pot_of_good core b rfl (good_reset core hg P), pot₁_of_closed core b rfl]
  simp_rw [hgood]
  rw [pot_of_good core _ rfl hg]
  rcases sess with _ | ⟨M, W, _ | ⟨ctr, i, R, y⟩⟩
  · simp only [pot₁, sessGhost, List.append_nil]
    exact pot₀_reset_le core b _ _ _ _
  · simp only [pot₁, sessGhost, List.append_nil]
    exact pot₀_reset_le core b _ _ _ _
  · simp only [pot₁, sessGhost]
    calc _ = ∑ _I' : Inst gp, qInst gp *
          expect ($ᵗ Prep gp) (fun P => pot₀ core b P Q (G ++ [(R, M, y)]) c) :=
          (sum_qInst_const _).symm
      _ ≤ _ := Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
          (pot₀_reset_le core b _ _ _ _) zero_le

/-- `Finish` queries cost nothing. -/
theorem step_finish (b : Budget) (g : GState core) :
    expect ((KG core (.inr (.inr (.inr ())))).run g) (fun z => pot core b z.2) ≤
      pot core (b + cost core (.inr (.inr (.inr ())))) g := by
  refine step_of_good core _ b g fun hf hg => ?_
  rw [cost_finish, add_zero]
  simp only [KG]
  obtain ⟨P, Q, c, flag, G, sess⟩ := g
  simp only at hf
  subst hf
  rcases sess with _ | ⟨M, W, _ | ⟨ctr, i, R, y⟩⟩
  · rw [gFinish_run_none core _ rfl, expect_pure]
  · rw [gFinish_run_miss core _ rfl, expect_pure, pot_of_good core b rfl (good_closeSess core hg),
      pot_of_good core b rfl hg]
    simp only [pot₁]
    exact le_rfl
  · rw [gFinish_run_hit core _ rfl]
    simp only [expect_bind, expect_pure]
    have hgood : ∀ I', pot core b ⟨P.set i I', Q ++ [(R, M, y)], c, false, G, none⟩ =
        pot₀ core b (P.set i I') (Q ++ [(R, M, y)]) G c := by
      intro I'
      rw [pot_of_good core b rfl (good_commit core hg rfl I'), pot₁_of_closed core b rfl]
    simp_rw [hgood]
    rw [expect_uniform, pot_of_good core b rfl hg]
    simp only [pot₁]
    exact Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
      (pot₀_finish_le core b _ _ _ _ _) zero_le

end SphincsG.SW.Proof.ITSR
