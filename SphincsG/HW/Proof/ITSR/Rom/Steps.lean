import SphincsG.HW.Proof.ITSR.Rom.Updates

/-!
# The step inequalities

For every query of the adversary, the expected potential after the flagged handler's step is at
most the potential before, the budget of the query's class being consumed
(`probEvent_le_potential_budget`'s `hstep`). The queries:

* uniform sampling and hash queries other than `H_msg`/`H^grind`: the bookkeeping is unchanged;
* `H^grind`: at most one new known seed, paid by the `H^grind` budget;
* `H_msg`: a fresh digest is a new candidate; its own expected term is `avgA`, and the
  coincidences it may later cause are paid by the Pascal recursion `Fterm_succ` (one future
  candidate becomes a present one);
* `Reset`: the multiplicities are redrawn, `B` presence draws are consumed;
* `Target`: the known-seed flag is paid from the seed reserve; a fresh attempt digest is a hidden
  candidate (as for `H_msg`) or a hit, which is a martingale step (`Fterm_hit_expect`); a
  *landing* of the attempt's randomizer on a cached pair `c'` turns `c'` into a target, which is
  paid by the `S ∋ c'` summands of the candidates on its instance (`powSum_add_le`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.Proof.ITSR

open SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### Query classes and costs -/

/-- `Reset` queries. -/
abbrev IsResetQ : (advSpec core).Domain → Prop := fun t => t matches .inr (.inl _)

/-- `Target` queries. -/
abbrev IsTargetQ : (advSpec core).Domain → Prop := fun t => t matches .inr (.inr _)

/-- The budget consumed by a query. -/
abbrev cost (t : (advSpec core).Domain) : Budget :=
  queryCost (IsHmsgQuery core) (IsGrindQuery core) (IsResetQ core) (IsTargetQ core) t

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] lemma cost_unif (n : ℕ) : cost core (.inl (.inl n)) = 0 := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
lemma cost_hash_other (t : (hashSpec core).Domain) (h1 : NotHmsg core t) (h2 : NotGrind core t) :
    cost core (.inl (.inr t)) = 0 := by
  rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
  · simp [cost, queryCost, IsHmsgQuery, IsGrindQuery]
  · exact absurd rfl (h1 R (pk, r, m))
  · exact absurd rfl (h2 W ctr)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] lemma cost_hmsg (R : core.Y) (M : HmsgInput core) :
    cost core (.inl (.inr (hIdx core R M))) = (1, 0, 0, 0) := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery, hIdx]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] lemma cost_grind (W : core.W) (ctr : ℕ) :
    cost core (.inl (.inr (gIdx core W ctr))) = (0, 1, 0, 0) := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery, gIdx]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] lemma cost_reset : cost core (.inr (.inl ())) = (0, 0, 1, 0) := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] lemma cost_target (M : HmsgInput core) : cost core (.inr (.inr M)) = (0, 0, 0, 1) := by
  simp [cost, queryCost, IsHmsgQuery, IsGrindQuery]

/-! ### Budget arithmetic -/

omit [SampleableType (Bytes gp.params.m)] in
lemma nDraws_add_hmsg (b : Budget) : nDraws gp (b + (1, 0, 0, 0)) = nDraws gp b := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [nDraws, Budget.reset, Budget.target]

omit [SampleableType (Bytes gp.params.m)] in
lemma nDraws_add_grind (b : Budget) : nDraws gp (b + (0, 1, 0, 0)) = nDraws gp b := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [nDraws, Budget.reset, Budget.target]

omit [SampleableType (Bytes gp.params.m)] in
lemma nDraws_add_reset (b : Budget) : nDraws gp (b + (0, 0, 1, 0)) = nDraws gp b + gp.params.B := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [nDraws, Budget.reset, Budget.target]; ring

omit [SampleableType (Bytes gp.params.m)] in
lemma nDraws_add_target (b : Budget) : nDraws gp (b + (0, 0, 0, 1)) = nDraws gp b + 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [nDraws, Budget.reset, Budget.target]; omega

omit [SampleableType (Bytes gp.params.m)] in
lemma Fcnt_add_hmsg (b : Budget) : Fcnt gp (b + (1, 0, 0, 0)) = Fcnt gp b + 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [Fcnt, Budget.hmsg, Budget.target]; omega

omit [SampleableType (Bytes gp.params.m)] in
lemma Fcnt_add_grind (b : Budget) : Fcnt gp (b + (0, 1, 0, 0)) = Fcnt gp b := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [Fcnt, Budget.hmsg, Budget.target]

omit [SampleableType (Bytes gp.params.m)] in
lemma Fcnt_add_reset (b : Budget) : Fcnt gp (b + (0, 0, 1, 0)) = Fcnt gp b := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [Fcnt, Budget.hmsg, Budget.target]

omit [SampleableType (Bytes gp.params.m)] in
lemma Fcnt_add_target (b : Budget) :
    Fcnt gp (b + (0, 0, 0, 1)) = b.hmsg + gp.params.L + gp.params.L * b.target := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [Fcnt, Budget.hmsg, Budget.target]; ring

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
lemma wgt_add_hmsg (b : Budget) : wgt core (b + (1, 0, 0, 0)) = wgt core b := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [wgt, Budget.target]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
lemma wgt_add_grind (b : Budget) : wgt core (b + (0, 1, 0, 0)) = wgt core b := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [wgt, Budget.target]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
lemma wgt_add_reset (b : Budget) : wgt core (b + (0, 0, 1, 0)) = wgt core b := by
  obtain ⟨b1, b2, b3, b4⟩ := b; simp [wgt, Budget.target]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
lemma wgt_add_target (b : Budget) : wgt core (b + (0, 0, 0, 1)) = wgtIn core gp.params.L b := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [wgt, wgtIn, Budget.target, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1; ring

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
lemma wgtIn_zero (b : Budget) : wgtIn core 0 b = wgt core b := by
  simp [wgtIn, wgt]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
lemma wgtIn_mono {f f' : ℕ} (h : f ≤ f') (b : Budget) : wgtIn core f b ≤ wgtIn core f' b := by
  unfold wgtIn
  have : (f : ℝ≥0∞) ≤ f' := by exact_mod_cast h
  gcongr

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
lemma wgtIn_succ (f : ℕ) (b : Budget) : wgtIn core (f + 1) b = wgtIn core f b + (cardY core)⁻¹ := by
  unfold wgtIn
  rw [div_eq_mul_inv, div_eq_mul_inv]
  push_cast
  ring

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
lemma seedTerm_mono (b : Budget) (c : Cache core) (W : core.W) :
    (b.target : ℝ≥0∞) * (seeds core c + b.grind + b.target) / cardW core ≤
      (b.target : ℝ≥0∞) * (seedsW core c W + b.grind + b.target) / cardW core :=
  ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (seeds_le_seedsW core _ W) le_rfl) le_rfl) zero_le) _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] in
/-- The sampler of an `H_msg` answer is the digest sampler. -/
lemma uniform_range_hIdx (R : core.Y) (M : HmsgInput core) :
    ($ᵗ (hashSpec core).Range (hIdx core R M) : ProbComp _) = ($ᵗ Dig gp : ProbComp _) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The sampler of an `H^grind` answer is the randomizer sampler. -/
lemma uniform_range_gIdx (W : core.W) (ctr : ℕ) :
    ($ᵗ (hashSpec core).Range (gIdx core W ctr) : ProbComp _) = ($ᵗ core.Y : ProbComp _) := rfl

/-! ### The slot lookup -/

omit [SampleableType (Bytes gp.params.m)] in
theorem findSlot_some {Prep : ITSRGRC.Prepared (Inst gp) gp.params.B} {I : Inst gp}
    {i : Fin gp.params.B} (h : ITSRGRC.Prepared.findSlot gp.params.B Prep I = some i) :
    Prep[i] = I := by
  unfold ITSRGRC.Prepared.findSlot at h
  have h' := congrArg (Option.map (Fin.cast Prep.size_toArray.symm)) h
  rw [← Vector.findFinIdx?_toArray] at h'
  simp only [Option.map_some] at h'
  rw [Array.findFinIdx?_eq_some_iff] at h'
  simpa using h'.1

omit [SampleableType (Bytes gp.params.m)] in
theorem findSlot_none {Prep : ITSRGRC.Prepared (Inst gp) gp.params.B} {I : Inst gp}
    (h : ITSRGRC.Prepared.findSlot gp.params.B Prep I = none) (i : Fin gp.params.B) :
    Prep[i] ≠ I := by
  unfold ITSRGRC.Prepared.findSlot at h
  rw [Vector.findFinIdx?_eq_none_iff] at h
  have := h Prep[i] (Vector.mem_iff_getElem.2 ⟨i, i.isLt, rfl⟩)
  simpa using this

/-! ### Expectation helpers -/

theorem expect_tsum {α ι : Type} (x : ProbComp α) (f : ι → α → ℝ≥0∞) :
    expect x (fun a => ∑' i, f i a) = ∑' i, expect x (fun a => f i a) := by
  unfold expect
  simp_rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

theorem expect_sum {α ι : Type} [Fintype ι] (x : ProbComp α) (f : ι → α → ℝ≥0∞) :
    expect x (fun a => ∑ i, f i a) = ∑ i, expect x (fun a => f i a) := by
  have h1 : (fun a => ∑ i, f i a) = fun a => ∑' i, f i a := by
    funext a; exact (tsum_fintype _).symm
  rw [h1, expect_tsum, tsum_fintype]

theorem expect_finset_sum {α ι : Type} (t : Finset ι) (x : ProbComp α) (f : ι → α → ℝ≥0∞) :
    expect x (fun a => ∑ i ∈ t, f i a) = ∑ i ∈ t, expect x (fun a => f i a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [expect]
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      rw [← ih]
      unfold expect
      simp_rw [mul_add]
      exact ENNReal.tsum_add

theorem expect_add {α : Type} (x : ProbComp α) (f g : α → ℝ≥0∞) :
    expect x (fun a => f a + g a) = expect x f + expect x g := by
  unfold expect
  simp_rw [mul_add]
  exact ENNReal.tsum_add

theorem expect_mul_left {α : Type} (x : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expect x (fun a => c * f a) = c * expect x f := by
  unfold expect
  simp_rw [mul_left_comm _ c]
  exact ENNReal.tsum_mul_left

theorem expect_powSum {α β : Type} [DecidableEq β] (x : ProbComp α) (w : ℝ≥0∞) (T : Finset β)
    (g : α → Finset β → ℝ≥0∞) :
    expect x (fun a => powSum w T (g a)) = powSum w T (fun S => expect x (fun a => g a S)) := by
  unfold powSum
  rw [expect_finset_sum]
  exact Finset.sum_congr rfl fun S _ => expect_mul_left x _ _

omit [SampleableType (Bytes gp.params.m)] in
/-- The product weights of the leaf vectors sum to one. -/
theorem sum_prod_pLeaf :
    ∑ _ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) = 1 := by
  unfold pLeaf
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, ← mul_pow,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (natCast_ne_top _), one_pow]

omit [SampleableType (Bytes gp.params.m)] in
/-- The expected unrevealed indicator of a uniform leaf is the unrevealed fraction. -/
theorem sum_indicator_mem (S : Finset (LeafIdx gp)) :
    ∑ v : LeafIdx gp, pLeaf gp * (1 - if v ∈ S then (1 : ℝ≥0∞) else 0) =
      1 - (S.card : ℝ≥0∞) * pLeaf gp := by
  have : ∀ v : LeafIdx gp, pLeaf gp * (1 - if v ∈ S then (1 : ℝ≥0∞) else 0) =
      if v ∈ S then 0 else pLeaf gp := by
    intro v
    by_cases hv : v ∈ S <;> simp [hv]
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun v : LeafIdx gp => v ∉ S).card =
      Fintype.card (LeafIdx gp) - S.card := by
    have h : (Finset.univ.filter fun v : LeafIdx gp => v ∉ S) = Sᶜ := by ext v; simp
    rw [h, Finset.card_compl]
  rw [hc]
  exact cast_sub_mul_inv Fintype.card_pos (Finset.card_le_univ S)

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem sum_cardY_inv : ∑ _R : core.Y, (Fintype.card core.Y : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (natCast_ne_top _)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
theorem sum_cardW_inv : ∑ _W : core.W, (Fintype.card core.W : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (natCast_ne_top _)

omit [SampleableType (Bytes gp.params.m)] in
theorem sum_qInst : ∑ _I : Inst gp, qInst gp = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (natCast_ne_top _)

omit [SampleableType (Bytes gp.params.m)] in
theorem ite_mem_le_one (S : Finset (LeafIdx gp)) (l : LeafIdx gp) :
    (if l ∈ S then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  split_ifs <;> first | exact le_rfl | exact zero_le

/-! ### The easy steps -/

omit [Fintype core.Y] [Fintype core.W] in
/-- Uniform sampling. -/
theorem step_unif (n : ℕ) (b : Budget) (s : FState core) :
    expect ((KF core (.inl (.inl n))).run s) (fun z => Φ core b z.2) ≤
      Φ core (b + cost core (.inl (.inl n))) s := by
  rw [cost_unif, add_zero]
  simp only [KF, StateT.run_lift, expect_bind, expect_pure]
  exact expect_const_le _ _

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The potential ignores cache entries other than `H_msg` and `H^grind`. -/
theorem Φ_cacheQuery_other (b : Budget) (s : FState core) {t : (hashSpec core).Domain}
    (u : (hashSpec core).Range t) (h1 : NotHmsg core t) (h2 : NotGrind core t) :
    Φ core b { s with cache := s.cache.cacheQuery t u } = Φ core b s := by
  by_cases hf : s.flag = true
  · rw [Φ_flag core b (s := { s with cache := s.cache.cacheQuery t u }) hf, Φ_flag core b hf]
  · have hf' : s.flag = false := by simpa using hf
    by_cases hfin : (hmsgSet core s.cache).Finite
    · have hfin' : (hmsgSet core (s.cache.cacheQuery t u)).Finite :=
        (finite_cacheQuery_of_notHmsg core u h1).2 hfin
      rw [Φ_of_finite core b (s := { s with cache := s.cache.cacheQuery t u }) hf' hfin',
        Φ_of_finite core b hf' hfin, toFinset_cacheQuery_of_notHmsg core h1 hfin hfin']
      exact ΦE_congr core (s := s) (s' := { s with cache := s.cache.cacheQuery t u }) rfl rfl
        (fun R M => QueryCache.cacheQuery_of_ne _ _ (h1 R M).symm)
        (seeds_cacheQuery_of_notGrind core _ u h2) b _ _ _ _
    · rw [Φ_of_infinite core b (s := { s with cache := s.cache.cacheQuery t u })
        (fun h => hfin ((finite_cacheQuery_of_notHmsg core u h1).1 h)), Φ_of_infinite core b hfin]

omit [Fintype core.Y] [Fintype core.W] in
/-- One lazily sampled oracle step, bounded pointwise. -/
theorem expect_roStep_le (t : (hashSpec core).Domain) (s : FState core) (g : FState core → ℝ≥0∞)
    (c : ℝ≥0∞) (hsome : ∀ u, s.cache t = some u → g s ≤ c)
    (hnone : s.cache t = none → ∀ u, g { s with cache := s.cache.cacheQuery t u } ≤ c) :
    expect ((roStep core t).run s) (fun z => g z.2) ≤ c := by
  rw [roStep_run]
  rcases h : s.cache t with _ | u
  · simp only [expect_bind, expect_pure]
    exact expect_le_of_le fun u _ => hnone h u
  · simp only [expect_pure]
    exact hsome u h

omit [Fintype core.Y] [Fintype core.W] in
/-- Hash queries other than `H_msg` and `H^grind`. -/
theorem step_hash_other (t : (hashSpec core).Domain) (h1 : NotHmsg core t) (h2 : NotGrind core t)
    (b : Budget) (s : FState core) :
    expect ((KF core (.inl (.inr t))).run s) (fun z => Φ core b z.2) ≤
      Φ core (b + cost core (.inl (.inr t))) s := by
  rw [cost_hash_other core t h1 h2, add_zero]
  simp only [KF]
  refine expect_roStep_le core t s (Φ core b) _ (fun _ _ => le_rfl) fun _ u => ?_
  rw [Φ_cacheQuery_other core b s u h1 h2]

omit [Fintype core.Y] [Fintype core.W] in
/-- `H^grind` queries. -/
theorem step_grind (W : core.W) (ctr : ℕ) (b : Budget) (s : FState core) :
    expect ((KF core (.inl (.inr (gIdx core W ctr)))).run s) (fun z => Φ core b z.2) ≤
      Φ core (b + cost core (.inl (.inr (gIdx core W ctr)))) s := by
  rw [cost_grind]
  simp only [KF]
  refine expect_roStep_le core _ s (Φ core b) _ (fun _ _ => Φ_mono core _ _ _ ?_) fun _ R => ?_
  · obtain ⟨b1, b2, b3, b4⟩ := b; simp [Prod.le_def]
  · have h1 := notHmsg_gIdx core W ctr
    by_cases hf : s.flag = true
    · rw [Φ_flag core b (s := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R }) hf,
        Φ_flag core _ hf]
    · have hf' : s.flag = false := by simpa using hf
      by_cases hfin : (hmsgSet core s.cache).Finite
      · have hfin' : (hmsgSet core (s.cache.cacheQuery (gIdx core W ctr) R)).Finite :=
          (finite_cacheQuery_of_notHmsg core R h1).2 hfin
        rw [Φ_of_finite core b (s := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R }) hf' hfin',
          Φ_of_finite core _ hf' hfin, toFinset_cacheQuery_of_notHmsg core h1 hfin hfin',
          wgt_add_grind, nDraws_add_grind, Fcnt_add_grind]
        unfold ΦE candSumT avgA
        rw [Finset.sum_congr rfl fun RM _ => candT_congr core (s := s)
          (s' := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R }) rfl rfl
          (fun R' M' => QueryCache.cacheQuery_of_ne _ _ (h1 R' M').symm) _ _ _ _ RM,
          Finset.sum_congr rfl fun I _ => instA_congr core (s := s)
          (s' := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R }) rfl rfl
          (fun R' M' => QueryCache.cacheQuery_of_ne _ _ (h1 R' M').symm) _ _ _ _ I]
        obtain ⟨b1, b2, b3, b4⟩ := b
        simp only [Budget.grind, Budget.target, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
        refine add_le_add le_rfl (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left ?_ zero_le) _)
        calc seeds core (s.cache.cacheQuery (gIdx core W ctr) R) + b2 + b4
            ≤ seeds core s.cache + 1 + b2 + b4 := by
              gcongr
              exact seeds_cacheQuery_grind_le core _ W ctr R
          _ = seeds core s.cache + (b2 + 1) + b4 := by ring
      · rw [Φ_of_infinite core b (s := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R })
          (fun h => hfin ((finite_cacheQuery_of_notHmsg core R h1).1 h)), Φ_of_infinite core _ hfin]

/-! ### `Reset` -/

omit [SampleableType (Bytes gp.params.m)] in
/-- The expectation of a shifted term over a uniform prepared list. -/
theorem expect_Fterm_prepared (σ : Fin gp.params.toParams.k → ℝ≥0∞) (n : ℕ) (x : ℝ≥0∞) (F : ℕ)
    (I : Inst gp) (u : ℕ) :
    expect ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B : ProbComp (ITSRGRC.Prepared (Inst gp) gp.params.B))
        (fun P => Fterm (pLeaf gp) (qInst gp) σ (uCount P I) n x F) ≤
      Fterm (pLeaf gp) (qInst gp) σ u (n + gp.params.B) x F := by
  unfold Fterm
  rw [expect_finset_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [expect_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold expect
  rw [tsum_fintype]
  have h := sum_uniform_prepared (gp := gp) (fun v => term (pLeaf gp) (qInst gp) σ (v + t) n) I
  beta_reduce at h
  rw [h]
  have h2 : binomExp gp.params.B (qInst gp) (fun v => term (pLeaf gp) (qInst gp) σ (v + t) n) =
      term (pLeaf gp) (qInst gp) σ t (n + gp.params.B) := by
    rw [term_shift_add]
    congr 1
    funext γ
    rw [add_comm]
  rw [h2]
  exact term_mono_u σ (Nat.le_add_left t u) _

omit [Fintype core.Y] [Fintype core.W] in
/-- `Reset` queries. -/
theorem step_reset (b : Budget) (s : FState core) :
    expect ((KF core (.inr (.inl ()))).run s) (fun z => Φ core b z.2) ≤
      Φ core (b + cost core (.inr (.inl ()))) s := by
  rw [cost_reset]
  simp only [KF, fReset, StateT.run_bind, liftM_run_StateT', StateT.run_modify, StateT.run_pure,
    bind_assoc, pure_bind, expect_bind, expect_pure]
  by_cases hf : s.flag = true
  · refine (expect_le_of_le fun P _ => Φ_le_one_of_flag core b (by simpa using hf)).trans ?_
    rw [Φ_flag core _ hf]
  · have hf' : s.flag = false := by simpa using hf
    by_cases hfin : (hmsgSet core s.cache).Finite
    · have hΦ : ∀ P, Φ core b { s with Prep := P } =
          ΦE core b { s with Prep := P } hfin.toFinset (wgt core b) (nDraws gp b) (Fcnt gp b) :=
        fun P => Φ_of_finite core b (s := { s with Prep := P }) hf' hfin
      simp_rw [hΦ]
      rw [Φ_of_finite core _ hf' hfin, wgt_add_reset, nDraws_add_reset, Fcnt_add_reset]
      set E := hfin.toFinset
      set w := wgt core b
      set n := nDraws gp b
      set F := Fcnt gp b
      unfold ΦE candSumT avgA
      simp only [liftM_self, expect_add, expect_mul_left, expect_finset_sum]
      have hb : ((b + (0, 0, 1, 0)).grind : ℝ≥0∞) = b.grind ∧
          ((b + (0, 0, 1, 0)).target : ℝ≥0∞) = b.target := by
        obtain ⟨b1, b2, b3, b4⟩ := b; simp [Budget.grind, Budget.target]
      rw [hb.1, hb.2]
      refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le)) (expect_const_le _ _)
      · -- candidates
        refine Finset.sum_le_sum fun RM _ => ?_
        unfold candT
        rw [expect_powSum]
        refine powSum_mono_g fun S _ => ?_
        rcases hy : s.cache (hIdx core RM.1 RM.2) with _ | y
        · rw [gC_of_none core s w _ F RM hy S]
          refine expect_le_of_le fun P _ => ?_
          rw [gC_of_none core { s with Prep := P } w n F RM hy S]
        · rw [gC_of_some core s w _ F RM hy S]
          by_cases hfr : Fresh3 core s.Q RM y
          · have h1 : (fun P => gC core { s with Prep := P } w n F RM S) = fun P =>
                cind core s (instOf y) S *
                  Fterm (pLeaf gp) (qInst gp) (σS core s S y) (uCount P (instOf y)) n (xw gp w) F := by
              funext P
              rw [gC_of_some core { s with Prep := P } w n F RM hy S, if_pos hfr]
              rfl
            rw [h1, if_pos hfr, expect_mul_left]
            exact mul_le_mul_of_nonneg_left (expect_Fterm_prepared (gp := gp) _ _ _ _ _ _) zero_le
          · rw [if_neg hfr]
            refine expect_le_of_le fun P _ => ?_
            rw [gC_of_some core { s with Prep := P } w n F RM hy S, if_neg hfr]
      · -- instances
        refine Finset.sum_le_sum fun I _ => ?_
        unfold instA
        rw [expect_powSum]
        refine powSum_mono_g fun S _ => ?_
        unfold gI
        simp only [cind_prep, σIS_prep]
        rw [expect_mul_left]
        exact mul_le_mul_of_nonneg_left (expect_Fterm_prepared (gp := gp) _ _ _ _ _ _) zero_le
    · have : ∀ P, Φ core b { s with Prep := P } = 1 :=
        fun P => Φ_of_infinite core b (s := { s with Prep := P }) hfin
      simp_rw [this]
      rw [Φ_of_infinite core _ hfin]
      exact expect_const_le _ _

end SphincsG.Proof.ITSR
