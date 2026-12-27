import SphincsG.ITSR.ITSRGRC.Proof.Rom.Target

/-!
# The grinding loop and the `Target` step

* `fAfterR_le`: one attempt with randomizer `R` is bounded by `Ψ` (the pieces at the landing
  weight `w_f` with one more future candidate) plus, if `(R, M)` is cached, the landing increase
  `D`;
* `fLoop_bound`: averaging over the uniform `R`, each cached pair contributes `D / |Y|`, which the
  binomial inequality absorbs into the step `w_f → w_{f+1}`;
* `step_target`: the known-seed flag is paid from the seed reserve;
* `step_all`: the step inequality for every query.

States with infinitely many entries have potential `1` and stay so (the entry set only grows).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof



variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### The entry set only grows -/

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hmsgSet_subset_cacheQuery (c : Cache core) (t : (hashSpec core).Domain)
    (u : (hashSpec core).Range t) : hmsgSet core c ⊆ hmsgSet core (c.cacheQuery t u) := by
  intro RM h
  rw [mem_hmsgSet] at h ⊢
  exact cache_isSome_cacheQuery core c t _ u h

omit [Fintype core.Y] [Fintype core.W] in
theorem roStep_hmsgSet (t : (hashSpec core).Domain) (s : FState core) (z)
    (hz : z ∈ support ((roStep core t).run s)) : hmsgSet core s.cache ⊆ hmsgSet core z.2.cache := by
  rw [roStep_run] at hz
  split at hz
  · rw [mem_support_pure_iff] at hz; subst hz; exact le_rfl
  · obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz; subst hz
    exact hmsgSet_subset_cacheQuery core _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem fAfterY_hmsgSet (M : HmsgInput core) (R : core.Y) (y : Dig gp) (cont) (s : FState core)
    (hcont : ∀ s' z, z ∈ support (cont.run s') → hmsgSet core s'.cache ⊆ hmsgSet core z.2.cache) (z)
    (hz : z ∈ support ((fAfterY core M R y cont).run s)) :
    hmsgSet core s.cache ⊆ hmsgSet core z.2.cache := by
  simp only [fAfterY, StateT.run_bind, StateT.run_get, pure_bind] at hz
  split at hz
  · simp only [StateT.run_bind, liftM_run_StateT', StateT.run_set, StateT.run_pure, bind_assoc,
      pure_bind] at hz
    obtain ⟨I', -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz; subst hz; exact le_rfl
  · exact hcont s z hz

omit [Fintype core.Y] [Fintype core.W] in
theorem fAfterR_hmsgSet (M : HmsgInput core) (R : core.Y) (cont) (s : FState core)
    (hcont : ∀ s' z, z ∈ support (cont.run s') → hmsgSet core s'.cache ⊆ hmsgSet core z.2.cache) (z)
    (hz : z ∈ support ((fAfterR core M R cont).run s)) :
    hmsgSet core s.cache ⊆ hmsgSet core z.2.cache := by
  simp only [fAfterR, StateT.run_bind] at hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  exact (roStep_hmsgSet core _ _ p hp).trans (fAfterY_hmsgSet core M R p.1 cont p.2 hcont z hz)

omit [Fintype core.Y] [Fintype core.W] in
theorem fLoop_hmsgSet (M : HmsgInput core) (W : core.W) :
    ∀ (fuel ctr : ℕ) (s : FState core) (z), z ∈ support ((fLoop core M W ctr fuel).run s) →
      hmsgSet core s.cache ⊆ hmsgSet core z.2.cache
  | 0, ctr, s, z, hz => by
      simp only [fLoop, StateT.run_pure, mem_support_pure_iff] at hz; subst hz; exact le_rfl
  | fuel + 1, ctr, s, z, hz => by
      simp only [fLoop, StateT.run_bind] at hz
      obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      exact (roStep_hmsgSet core _ _ p hp).trans
        (fAfterR_hmsgSet core M p.1 _ p.2 (fLoop_hmsgSet M W fuel (ctr + 1)) z hz)

omit [Fintype core.Y] [Fintype core.W] in
theorem fTarget_hmsgSet (M : HmsgInput core) (s : FState core) (z)
    (hz : z ∈ support ((fTarget core M).run s)) : hmsgSet core s.cache ⊆ hmsgSet core z.2.cache := by
  simp only [fTarget, StateT.run_bind,liftM_run_StateT', StateT.run_get,
    bind_assoc, pure_bind] at hz
  obtain ⟨W, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  split_ifs at hz
  · simp only [setFlag, StateT.run_bind, StateT.run_modify, pure_bind] at hz
    exact fLoop_hmsgSet core M W gp.params.L 0 { s with flag := true } z hz
  · exact fLoop_hmsgSet core M W gp.params.L 0 s z hz

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- From a state with infinitely many entries, the potential stays `1`. -/
theorem Φ_eq_one_of_infinite_subset (b : Budget) {s : FState core} {c : Cache core}
    (hinf : ¬ (hmsgSet core c).Finite) (hsub : hmsgSet core c ⊆ hmsgSet core s.cache) :
    Φ core b s = 1 :=
  Φ_of_infinite core b fun h => hinf (h.subset hsub)

omit [SampleableType (Bytes gp.params.m)] in
theorem sum_card_inv_inst : ∑ _I : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ = 1 := sum_qInst

/-! ### The digest test, bounded pointwise -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The digest test, bounded pointwise. -/
theorem fAfterY_bound (M : HmsgInput core) (R : core.Y) (y : Dig gp)
    (cont : StateT (FState core) ProbComp _) (s₂ : FState core) (b : Budget) (c : ℝ≥0∞)
    (hcont : expect (cont.run s₂) (fun z => Φ core b z.2) ≤ c) :
    expect ((fAfterY core M R y cont).run s₂) (fun z => Φ core b z.2) ≤
      (ITSRGRC.Prepared.findSlot gp.params.B s₂.Prep (instOf y)).elim c fun i =>
        expect ($ᵗ Inst gp)
          (fun I' => Φ core b ⟨s₂.Prep.set i I', s₂.Q ++ [(R, M, y)], s₂.cache, s₂.flag⟩) := by
  unfold fAfterY
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases h : ITSRGRC.Prepared.findSlot gp.params.B s₂.Prep (instOf y) with _ | i
  · simpa [h] using hcont
  · simp only [Option.elim_some, StateT.run_bind, liftM_run_StateT', StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind, expect_bind, expect_pure]
    exact le_rfl

/-! ### The attempt bound -/

/-- The number of future candidates after `f` more attempts, plus one. -/
abbrev Fat (gp : ValidatedParams) (f : ℕ) (b : Budget) : ℕ := b.hmsg + f + gp.params.L * b.target

/-- The bound on one attempt: the pieces at landing weight `w_f` with `F_f + 1` future
candidates and `n + 1` draws, with the seed `W` counted as known. -/
noncomputable def Ψ (W : core.W) (f : ℕ) (b : Budget) (s : FState core)
    (E : Finset (core.Y × HmsgInput core)) : ℝ≥0∞ :=
  candSumT core s E (wgtIn core f b) (nDraws gp b + 1) (Fat gp f b + 1) +
    ((Fat gp f b + 1 : ℕ) : ℝ≥0∞) * avgA core s E (wgtIn core f b) (nDraws gp b + 1) (Fat gp f b + 1) +
    (b.target : ℝ≥0∞) * (seedsW core s.cache W + b.grind + b.target) / cardW core

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Φin_le_Ψ (W : core.W) (f : ℕ) (b : Budget) {s : FState core} (hf : s.flag = false)
    (hfin : (hmsgSet core s.cache).Finite) : Φin core W f b s ≤ Ψ core W f b s hfin.toFinset := by
  rw [Φin_of_finite core W f b hf hfin]
  unfold ΦinE Ψ
  have hF : ((Fat gp f b : ℕ) : ℝ≥0∞) ≤ ((Fat gp f b + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ _
  gcongr
  · exact candSumT_mono core s _ le_rfl le_rfl (Nat.le_succ _)
  · exact avgA_mono core s _ le_rfl le_rfl (Nat.le_succ _)

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The potential after a hit from the extended state, in terms of `hitVal`. -/
theorem Φ_hs_le (b : Budget) {s : FState core} (hf : s.flag = false)
    (hfin : (hmsgSet core s.cache).Finite) (R : core.Y) (M : HmsgInput core)
    (hRM : s.cache (hIdx core R M) = none) (y : Dig gp) (i : Fin gp.params.B) (I' : Inst gp)
    (w : ℝ≥0∞) (hw : wgt core b ≤ w) (F : ℕ) (hF : Fcnt gp b ≤ F) :
    Φ core b (hs core s R M y i I') ≤
      hitVal core s i I' hfin.toFinset w (nDraws gp b) F (instOf y) (leafVec y) +
        (b.target : ℝ≥0∞) * (seeds core s.cache + b.grind + b.target) / cardW core := by
  have hfin' : (hmsgSet core (hs core s R M y i I').cache).Finite :=
    (finite_cacheQuery_hmsg core R M y).2 hfin
  have hE : (R, M) ∉ hfin.toFinset := by rw [mem_toFinset_hmsgSet, hRM]; simp
  rw [Φ_of_finite core b (s := hs core s R M y i I') hf hfin',
    toFinset_cacheQuery_hmsg core hfin hfin']
  unfold ΦE
  rw [← hit_pieces core s R M y i I' hE w (nDraws gp b) F]
  have hseeds : seeds core (hs core s R M y i I').cache = seeds core s.cache :=
    seeds_cacheQuery_of_notGrind core _ (t := hIdx core R M) y (notGrind_hIdx core R M)
  rw [hseeds]
  have hF' : ((Fcnt gp b : ℕ) : ℝ≥0∞) ≤ (F : ℝ≥0∞) := by exact_mod_cast hF
  gcongr
  · exact candSumT_mono core _ _ hw le_rfl hF
  · exact avgA_mono core _ _ hw le_rfl hF

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The potential after a landing hit, in terms of the refilled state. -/
theorem Φ_hl_le (b : Budget) {s : FState core} (hf : s.flag = false)
    (hfin : (hmsgSet core s.cache).Finite) (R : core.Y) (M : HmsgInput core) (y' : Dig gp)
    (i : Fin gp.params.B) (I' : Inst gp) (w : ℝ≥0∞) (hw : wgt core b ≤ w) (F : ℕ) (hF : Fcnt gp b ≤ F) :
    Φ core b (hl core s R M y' i I') ≤
      candSumT core (hl core s R M y' i I') hfin.toFinset w (nDraws gp b) F +
        (F : ℝ≥0∞) * avgA core (hl core s R M y' i I') hfin.toFinset w (nDraws gp b) F +
        (b.target : ℝ≥0∞) * (seeds core s.cache + b.grind + b.target) / cardW core := by
  have hfin' : (hmsgSet core (hl core s R M y' i I').cache).Finite := hfin
  rw [Φ_of_finite core b (s := hl core s R M y' i I') hf hfin']
  unfold ΦE
  have hF' : ((Fcnt gp b : ℕ) : ℝ≥0∞) ≤ (F : ℝ≥0∞) := by exact_mod_cast hF
  gcongr
  · exact candSumT_mono core _ _ hw le_rfl hF
  · exact avgA_mono core _ _ hw le_rfl hF

omit [Fintype core.Y] [Fintype core.W] in
/-- **One attempt** with randomizer `R`. -/
theorem fAfterR_le (M : HmsgInput core) (R : core.Y) (W : core.W) (f : ℕ) (b : Budget)
    (cont : StateT (FState core) ProbComp _) {s : FState core} (hf : s.flag = false)
    (hfin : (hmsgSet core s.cache).Finite)
    (hcont0 : expect (cont.run s) (fun z => Φ core b z.2) ≤ Φin core W f b s)
    (hcont : ∀ y, expect (cont.run (cq core s R M y)) (fun z => Φ core b z.2) ≤
      Φin core W f b (cq core s R M y)) :
    expect ((fAfterR core M R cont).run s) (fun z => Φ core b z.2) ≤
      Ψ core W f b s hfin.toFinset +
        if (s.cache (hIdx core R M)).isSome then
          D core s hfin.toFinset (wgtIn core f b) (nDraws gp b + 1) (Fat gp f b + 1) (R, M)
        else 0 := by
  have hw : wgt core b ≤ wgtIn core f b := by
    rw [← wgtIn_zero]; exact wgtIn_mono core (Nat.zero_le f) b
  have hF : Fcnt gp b ≤ Fat gp f b := by unfold Fcnt Fat; omega
  set E := hfin.toFinset with hEdef
  set w := wgtIn core f b with hwdef
  set n := nDraws gp b with hndef
  set F := Fat gp f b with hFdef
  have hseedW : (b.target : ℝ≥0∞) * (seeds core s.cache + b.grind + b.target) / cardW core ≤
      (b.target : ℝ≥0∞) * (seedsW core s.cache W + b.grind + b.target) / cardW core :=
    seedTerm_mono core b s.cache W
  unfold fAfterR
  rw [StateT.run_bind, roStep_run]
  rcases hc : s.cache (hIdx core R M) with _ | y'
  · -- a fresh pair
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, add_zero, expect_bind, expect_pure,
      uniform_range_hIdx]
    have hE : (R, M) ∉ E := by rw [hEdef, mem_toFinset_hmsgSet, hc]; simp
    -- the bound as a function of the digest's instance and leaves
    let G' : Inst gp → (Fin gp.params.toParams.k → LeafIdx gp) → ℝ≥0∞ := fun I₀ ℓ =>
      (ITSRGRC.Prepared.findSlot gp.params.B s.Prep I₀).elim
        (newCandBound core s E w (n + 1) F I₀ ℓ)
        (fun i => ∑ I' : Inst gp, qInst gp * hitVal core s i I' E w n F I₀ ℓ)
    have hG : ∀ y : Dig gp,
        expect ((fAfterY core M R y cont).run (cq core s R M y)) (fun z => Φ core b z.2) ≤
          G' (instOf y) (leafVec y) +
            (b.target : ℝ≥0∞) * (seedsW core s.cache W + b.grind + b.target) / cardW core := by
      intro y
      refine (fAfterY_bound core M R y cont _ b _ (hcont y)).trans ?_
      simp only [G']
      rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B s.Prep (instOf y) with _ | i
      · simp only [Option.elim_none]
        have hfin' : (hmsgSet core (cq core s R M y).cache).Finite :=
          (finite_cacheQuery_hmsg core R M y).2 hfin
        rw [Φin_of_finite core W f b (s := cq core s R M y) hf hfin',
          toFinset_cacheQuery_hmsg core hfin hfin']
        unfold ΦinE
        rw [seedsW_cacheQuery_of_notGrind core _ (t := hIdx core R M) y (notGrind_hIdx core R M)]
        exact add_le_add (newCand_le core s R M y hE w (n + 1) F) le_rfl
      · simp only [Option.elim_some]
        rw [expect_uniform]
        have hI : ∀ I' : Inst gp,
            Φ core b ⟨(cq core s R M y).Prep.set i I', (cq core s R M y).Q ++ [(R, M, y)],
              (cq core s R M y).cache, (cq core s R M y).flag⟩ ≤
            hitVal core s i I' E w n F (instOf y) (leafVec y) +
              (b.target : ℝ≥0∞) * (seedsW core s.cache W + b.grind + b.target) / cardW core :=
          fun I' => (Φ_hs_le core b hf hfin R M hc y i I' w hw F hF).trans (add_le_add le_rfl hseedW)
        refine (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left (hI I') zero_le).trans ?_
        simp_rw [mul_add (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_card_inv_inst, one_mul]
    refine (expect_mono fun y _ => hG y).trans ?_
    rw [expect_add, expect_uniform, sum_uniform_digest]
    refine (add_le_add le_rfl (expect_const_le _ _)).trans ?_
    simp only [Ψ,← hwdef, ← hndef, ← hFdef]
    refine add_le_add ?_ le_rfl
    -- per instance
    have hper : ∀ I₀ : Inst gp,
        ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
          qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * G' I₀ ℓ ≤
          qInst gp * innerB core s E w (n + 1) F I₀ := by
      intro I₀
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      simp only [G']
      rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B s.Prep I₀ with _ | i
      · simp only [Option.elim_none]
        exact (sum_newCandBound_inner core s w (n + 1) F I₀).le
      · simp only [Option.elim_some]
        rw [sum_hitVal core s i I₀ (findSlot_some hslot) E w n F]
        exact main_le_innerB core s w (n + 1) F I₀
    refine (Finset.sum_le_sum fun I₀ _ => hper I₀).trans ?_
    have := sum_qInst_innerB core s (E := E) w (n + 1) F
    push_cast
    exact this
  · -- a landing
    simp only [Option.isSome_some, ite_true]
    have hE : (R, M) ∈ E := by rw [hEdef, mem_toFinset_hmsgSet, hc]; rfl
    refine (fAfterY_bound core M R y' cont s b _ hcont0).trans ?_
    rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B s.Prep (instOf y') with _ | i
    · simp only [Option.elim_none]
      exact (Φin_le_Ψ core W f b hf hfin).trans le_self_add
    · simp only [Option.elim_some]
      have hi : s.Prep[i] = instOf y' := findSlot_some hslot
      rw [expect_uniform]
      set X : Inst gp → ℝ≥0∞ := fun I' => candSumT core (hl core s R M y' i I') E w n (F + 1) +
        ((F + 1 : ℕ) : ℝ≥0∞) * avgA core (hl core s R M y' i I') E w n (F + 1) with hX
      have hI : ∀ I' : Inst gp, Φ core b ⟨s.Prep.set i I',
          s.Q ++ ([(R, M, y')] : List (core.Y × HmsgInput core × Dig gp)), s.cache, s.flag⟩ ≤
          X I' + (b.target : ℝ≥0∞) * (seedsW core s.cache W + b.grind + b.target) / cardW core :=
        fun I' => (Φ_hl_le core b hf hfin R M y' i I' w hw (F + 1) (hF.trans (Nat.le_succ F))).trans
          (by rw [hX]; push_cast; exact add_le_add le_rfl hseedW)
      refine (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left (hI I') zero_le).trans ?_
      simp_rw [mul_add (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_card_inv_inst, one_mul]
      simp only [Ψ,← hwdef, ← hndef, ← hFdef]
      have hmain : ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ * X I' ≤
          candSumT core s E w (n + 1) (F + 1) + ((F + 1 : ℕ) : ℝ≥0∞) * avgA core s E w (n + 1) (F + 1) +
            D core s E w (n + 1) (F + 1) (R, M) := by
        by_cases hfr : Fresh3 core s.Q (R, M) y'
        · exact landing_hit_le core s R M y' i hc hfr hE hi w n (F + 1)
        · exact (landing_rerecord_le core s R M y' i hc hfr E w n (F + 1)).trans le_self_add
      refine (add_le_add hmain le_rfl).trans (le_of_eq ?_)
      push_cast
      ring

/-! ### The loop -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- The landing increases, summed over the randomizer, are at most their sum over the entries. -/
theorem sum_landing_D (s : FState core) (M : HmsgInput core) (E : Finset (core.Y × HmsgInput core))
    (hE : ∀ R, (s.cache (hIdx core R M)).isSome → (R, M) ∈ E) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ R : core.Y, (if (s.cache (hIdx core R M)).isSome then D core s E w n F (R, M) else 0) ≤
      ∑ c' ∈ E, D core s E w n F c' := by
  rw [← Finset.sum_filter]
  have hinj : ∀ x ∈ Finset.univ.filter (fun R : core.Y => (s.cache (hIdx core R M)).isSome),
      ∀ y ∈ Finset.univ.filter (fun R : core.Y => (s.cache (hIdx core R M)).isSome),
        (fun R : core.Y => (R, M)) x = (fun R : core.Y => (R, M)) y → x = y := by
    intro x _ y _ h
    exact (Prod.mk.inj h).1
  rw [← Finset.sum_image (f := D core s E w n F) hinj]
  refine Finset.sum_le_sum_of_subset fun c hc => ?_
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hc
  exact hE R (Finset.mem_filter.1 hR).2

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- **The binomial inequality at the level of the potential**: `Ψ` plus the landing increases is
the inner potential with one more attempt. -/
theorem Ψ_add_le (W : core.W) (f : ℕ) (b : Budget) {s : FState core} (hf : s.flag = false)
    (hfin : (hmsgSet core s.cache).Finite) :
    Ψ core W f b s hfin.toFinset + (cardY core)⁻¹ *
        ∑ c' ∈ hfin.toFinset, D core s hfin.toFinset (wgtIn core f b) (nDraws gp b + 1)
          (Fat gp f b + 1) c' ≤
      Φin core W (f + 1) b s := by
  rw [Φin_of_finite core W (f + 1) b hf hfin]
  unfold ΦinE Ψ D
  have hF : b.hmsg + (f + 1) + gp.params.L * b.target = Fat gp f b + 1 := by unfold Fat; omega
  rw [hF, wgtIn_succ]
  set E := hfin.toFinset
  set w := wgtIn core f b
  set n := nDraws gp b + 1
  set F := Fat gp f b + 1
  set ε := (cardY core)⁻¹
  rw [Finset.sum_add_distrib, mul_add ε]
  have h1 : candSumT core s E w n F + ε * ∑ c' ∈ E, ∑ c ∈ E.erase c',
      powSum w ((E.erase c).erase c') (fun S => gC core s w n F c (insert c' S)) ≤
      candSumT core s E (w + ε) n F := by
    unfold candSumT
    rw [sum_erase_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    unfold candT
    exact (powSum_add_le w ε (E.erase c) (gC core s w n F c)).trans
      (powSum_mono_g fun S _ => gC_mono core s le_self_add le_rfl le_rfl c S)
  have h2 : (F : ℝ≥0∞) * avgA core s E w n F + ε * ∑ c' ∈ E, (F : ℝ≥0∞) * (qInst gp *
      ∑ I, powSum w (E.erase c') (fun S => gI core s w n F I (insert c' S))) ≤
      (F : ℝ≥0∞) * avgA core s E (w + ε) n F := by
    unfold avgA
    have hre : ε * ∑ c' ∈ E, (F : ℝ≥0∞) * (qInst gp *
        ∑ I, powSum w (E.erase c') (fun S => gI core s w n F I (insert c' S))) =
        (F : ℝ≥0∞) * (qInst gp * ∑ I, ε *
          ∑ c' ∈ E, powSum w (E.erase c') (fun S => gI core s w n F I (insert c' S))) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun c' _ => by ring
    rw [hre, ← mul_add, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_)
      zero_le) zero_le
    unfold instA
    exact (powSum_add_le w ε E (gI core s w n F I)).trans
      (powSum_mono_g fun S _ => gI_mono core s le_self_add le_rfl le_rfl I S)
  calc _ = (candSumT core s E w n F + ε * ∑ c' ∈ E, ∑ c ∈ E.erase c',
          powSum w ((E.erase c).erase c') (fun S => gC core s w n F c (insert c' S))) +
        ((F : ℝ≥0∞) * avgA core s E w n F + ε * ∑ c' ∈ E, (F : ℝ≥0∞) * (qInst gp *
          ∑ I, powSum w (E.erase c') (fun S => gI core s w n F I (insert c' S)))) +
        (b.target : ℝ≥0∞) * (seedsW core s.cache W + b.grind + b.target) / cardW core := by ring
    _ ≤ _ := add_le_add (add_le_add h1 h2) le_rfl

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- At the end of the grinding loop the potential is below the inner potential. -/
theorem Φ_le_Φin_zero (W : core.W) (b : Budget) (s : FState core) :
    Φ core b s ≤ Φin core W 0 b s := by
  by_cases hf : s.flag = true
  · rw [Φ_flag core b hf, Φin_flag core W 0 b hf]
  · have hf' : s.flag = false := by simpa using hf
    by_cases hfin : (hmsgSet core s.cache).Finite
    · rw [Φ_of_finite core b hf' hfin, Φin_of_finite core W 0 b hf' hfin, wgtIn_zero]
      unfold ΦE ΦinE
      have hF : b.hmsg + 0 + gp.params.L * b.target = Fcnt gp b := by unfold Fcnt; omega
      rw [hF]
      refine add_le_add (add_le_add ?_ ?_) (seedTerm_mono core b s.cache W)
      · exact candSumT_mono core s _ le_rfl (Nat.le_succ _) le_rfl
      · exact mul_le_mul_of_nonneg_left (avgA_mono core s _ le_rfl (Nat.le_succ _) le_rfl) zero_le
    · rw [Φ_of_infinite core b hfin, Φin_of_infinite core W 0 b hfin]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The pieces of `Ψ` and `D` ignore the cache at an `H^grind` index. -/
theorem Ψ_cacheQuery_grind (W : core.W) (f : ℕ) (b : Budget) (s : FState core) (ctr : ℕ) (R : core.Y)
    (E : Finset (core.Y × HmsgInput core)) :
    Ψ core W f b { s with cache := s.cache.cacheQuery (gIdx core W ctr) R } E = Ψ core W f b s E := by
  unfold Ψ candSumT avgA
  have hc : ∀ R' M', ({ s with cache := s.cache.cacheQuery (gIdx core W ctr) R } : FState core).cache
      (hIdx core R' M') = s.cache (hIdx core R' M') :=
    fun R' M' => QueryCache.cacheQuery_of_ne _ _ (notHmsg_gIdx core W ctr R' M').symm
  rw [seedsW_cacheQuery_grind,
    Finset.sum_congr rfl fun c _ => candT_congr core (s := s)
      (s' := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R }) rfl rfl hc E _ _ _ c,
    Finset.sum_congr rfl fun I _ => instA_congr core (s := s)
      (s' := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R }) rfl rfl hc E _ _ _ I]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem D_cacheQuery_grind (s : FState core) (W : core.W) (ctr : ℕ) (R : core.Y)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (c' : core.Y × HmsgInput core) :
    D core { s with cache := s.cache.cacheQuery (gIdx core W ctr) R } E w n F c' = D core s E w n F c' := by
  unfold D
  have hc : ∀ R' M', ({ s with cache := s.cache.cacheQuery (gIdx core W ctr) R } : FState core).cache
      (hIdx core R' M') = s.cache (hIdx core R' M') :=
    fun R' M' => QueryCache.cacheQuery_of_ne _ _ (notHmsg_gIdx core W ctr R' M').symm
  rw [Finset.sum_congr rfl fun c _ => powSum_congr fun S _ =>
      gC_congr core (s := s) (s' := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R })
        rfl rfl hc w n F c (insert c' S),
    Finset.sum_congr rfl fun I _ => powSum_congr fun S _ =>
      gI_congr core (s := s) (s' := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R })
        rfl rfl hc w n F I (insert c' S)]

omit [Fintype core.W] in
/-- **The grinding loop**: from an unflagged finite state whose seed `W` has no cached value at the
remaining counters, the expected final potential is at most the inner potential. -/
theorem fLoop_bound (M : HmsgInput core) (W : core.W) (b : Budget) :
    ∀ (fuel ctr : ℕ) (s : FState core), s.flag = false → (hmsgSet core s.cache).Finite →
      (∀ ctr', ctr ≤ ctr' → ctr' < ctr + fuel → s.cache (gIdx core W ctr') = none) →
      expect ((fLoop core M W ctr fuel).run s) (fun z => Φ core b z.2) ≤ Φin core W fuel b s
  | 0, ctr, s, _, _, _ => by
      simp only [fLoop, StateT.run_pure, expect_pure]
      exact Φ_le_Φin_zero core W b s
  | fuel + 1, ctr, s, hf, hfin, hinv => by
      simp only [fLoop, StateT.run_bind, expect_bind]
      rw [roStep_run, hinv ctr le_rfl (by omega)]
      simp only [expect_bind, expect_pure, uniform_range_gIdx]
      change expect ($ᵗ core.Y) (fun R : core.Y => expect
        ((fAfterR core M R (fLoop core M W (ctr + 1) fuel)).run
          { s with cache := s.cache.cacheQuery (gIdx core W ctr) R }) (fun z => Φ core b z.2)) ≤ _
      rw [expect_uniform]
      set E := hfin.toFinset with hEdef
      have hR : ∀ R : core.Y,
          expect ((fAfterR core M R (fLoop core M W (ctr + 1) fuel)).run
              { s with cache := s.cache.cacheQuery (gIdx core W ctr) R }) (fun z => Φ core b z.2) ≤
            Ψ core W fuel b s E +
              if (s.cache (hIdx core R M)).isSome then
                D core s E (wgtIn core fuel b) (nDraws gp b + 1) (Fat gp fuel b + 1) (R, M)
              else 0 := by
        intro R
        set s₁ : FState core := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R } with hs₁
        have hfin₁ : (hmsgSet core s₁.cache).Finite :=
          (finite_cacheQuery_of_notHmsg core (t := gIdx core W ctr) R (notHmsg_gIdx core W ctr)).2 hfin
        have hE₁ : hfin₁.toFinset = E := toFinset_cacheQuery_of_notHmsg core (notHmsg_gIdx core W ctr) hfin hfin₁
        have hinv₁ : ∀ ctr', ctr + 1 ≤ ctr' → ctr' < ctr + 1 + fuel →
            s₁.cache (gIdx core W ctr') = none := by
          intro ctr' h1 h2
          show (s.cache.cacheQuery (gIdx core W ctr) R) (gIdx core W ctr') = none
          rw [QueryCache.cacheQuery_of_ne _ _ fun h => by have := (gIdx_inj core).1 h; omega]
          exact hinv ctr' (by omega) (by omega)
        have hinv₂ : ∀ y ctr', ctr + 1 ≤ ctr' → ctr' < ctr + 1 + fuel →
            (cq core s₁ R M y).cache (gIdx core W ctr') = none := by
          intro y ctr' h1 h2
          show (s₁.cache.cacheQuery (hIdx core R M) y) (gIdx core W ctr') = none
          rw [QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr' R M)]
          exact hinv₁ ctr' h1 h2
        have h := fAfterR_le core M R W fuel b (fLoop core M W (ctr + 1) fuel) (s := s₁) hf hfin₁
          (fLoop_bound M W b fuel (ctr + 1) s₁ hf hfin₁ hinv₁)
          (fun y => fLoop_bound M W b fuel (ctr + 1) (cq core s₁ R M y) hf
            ((finite_cacheQuery_hmsg core R M y).2 hfin₁) (hinv₂ y))
        rw [hE₁, Ψ_cacheQuery_grind, D_cacheQuery_grind] at h
        have hc : s₁.cache (hIdx core R M) = s.cache (hIdx core R M) :=
          QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr R M).symm
        rw [hc] at h
        exact h
      refine (Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hR R) zero_le).trans ?_
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, sum_cardY_inv, one_mul, ← Finset.mul_sum]
      have hE' : ∀ R, (s.cache (hIdx core R M)).isSome → (R, M) ∈ E := fun R h => by
        rw [hEdef, mem_toFinset_hmsgSet]; exact h
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_landing_D core s M E hE' _ _ _) zero_le)).trans ?_
      have hcard : (Fintype.card core.Y : ℝ≥0∞)⁻¹ = (cardY core)⁻¹ := by
        rw [cardY, Nat.card_eq_fintype_card]
      rw [hcard]
      exact Ψ_add_le core W fuel b hf hfin

/-- The inner potential at the start of a `Target` query with the seed counted once (independent
of the seed). -/
noncomputable def ΦinL (b : Budget) (s : FState core) (E : Finset (core.Y × HmsgInput core)) : ℝ≥0∞ :=
  candSumT core s E (wgtIn core gp.params.L b) (nDraws gp b + 1)
      (b.hmsg + gp.params.L + gp.params.L * b.target) +
    ((b.hmsg + gp.params.L + gp.params.L * b.target : ℕ) : ℝ≥0∞) *
      avgA core s E (wgtIn core gp.params.L b) (nDraws gp b + 1)
        (b.hmsg + gp.params.L + gp.params.L * b.target) +
    (b.target : ℝ≥0∞) * (seeds core s.cache + 1 + b.grind + b.target) / cardW core

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Φin_le_ΦinL (W : core.W) (b : Budget) {s : FState core} (hf : s.flag = false)
    (hfin : (hmsgSet core s.cache).Finite) :
    Φin core W gp.params.L b s ≤ ΦinL core b s hfin.toFinset := by
  rw [Φin_of_finite core W _ b hf hfin]
  unfold ΦinE ΦinL
  refine add_le_add le_rfl (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left ?_ zero_le) _)
  exact add_le_add (add_le_add (seedsW_le core _ W) le_rfl) le_rfl

theorem add_add_le_of_le {a b c c' x : ℝ≥0∞} (h : x + c ≤ c') : x + (a + b + c) ≤ a + b + c' := by
  calc x + (a + b + c) = a + b + (x + c) := by ring
    _ ≤ a + b + c' := add_le_add le_rfl h

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The known-seed reserve pays the known-seed probability. -/
theorem ΦinL_le (b : Budget) {s : FState core} (hf : s.flag = false)
    (hfin : (hmsgSet core s.cache).Finite) :
    seeds core s.cache / cardW core + ΦinL core b s hfin.toFinset ≤ Φ core (b + (0, 0, 0, 1)) s := by
  rw [Φ_of_finite core _ hf hfin, wgt_add_target, nDraws_add_target, Fcnt_add_target]
  unfold ΦinL ΦE
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [Budget.grind, Budget.target, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
  set S := seeds core s.cache
  have h3 : S / cardW core + (b4 : ℝ≥0∞) * (S + 1 + b2 + b4) / cardW core ≤
      ((b4 : ℝ≥0∞) + 1) * (S + b2 + (b4 + 1)) / cardW core := by
    rw [← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    calc S + (b4 : ℝ≥0∞) * (S + 1 + b2 + b4)
        ≤ (S + b2 + (b4 + 1)) + (b4 : ℝ≥0∞) * (S + b2 + (b4 + 1)) :=
          add_le_add (le_add_right (le_add_right le_rfl)) (le_of_eq (by ring))
      _ = ((b4 : ℝ≥0∞) + 1) * (S + b2 + (b4 + 1)) := by ring
  exact add_add_le_of_le h3

/-- **`Target` queries.** -/
theorem step_target (M : HmsgInput core) (b : Budget) (s : FState core) :
    expect ((KF core (.inr (.inr M))).run s) (fun z => Φ core b z.2) ≤
      Φ core (b + cost core (.inr (.inr M))) s := by
  rw [cost_target]
  by_cases hf : s.flag = true
  · exact (expect_KF_flag core _ b s hf).trans (Φ_flag core _ hf).ge
  · have hf' : s.flag = false := by simpa using hf
    by_cases hfin : (hmsgSet core s.cache).Finite
    · simp only [KF, fTarget, StateT.run_bind, liftM_run_StateT', StateT.run_get, bind_assoc,
        pure_bind, expect_bind,liftM_self]
      change expect ($ᵗ core.W) (fun W : core.W => expect
        ((if KnownSeed core s.cache W then (do setFlag core; fLoop core M W 0 gp.params.L)
          else fLoop core M W 0 gp.params.L).run s) (fun z => Φ core b z.2)) ≤ _
      rw [expect_uniform]
      have hW : ∀ W : core.W,
          expect ((if KnownSeed core s.cache W then (do setFlag core; fLoop core M W 0 gp.params.L)
            else fLoop core M W 0 gp.params.L).run s) (fun z => Φ core b z.2) ≤
            (if KnownSeed core s.cache W then (1 : ℝ≥0∞) else 0) + ΦinL core b s hfin.toFinset := by
        intro W
        split_ifs with hK
        · simp only [StateT.run_bind, setFlag, StateT.run_modify, pure_bind]
          exact (expect_fLoop_flag core M W _ 0 b _ rfl).trans (le_add_right le_rfl)
        · refine (fLoop_bound core M W b gp.params.L 0 s hf' hfin fun ctr' _ h2 => ?_).trans
            ((Φin_le_ΦinL core W b hf' hfin).trans (le_add_left le_rfl))
          exact Option.not_isSome_iff_eq_none.1 fun hs => hK ⟨ctr', by omega, hs⟩
      refine (Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (hW W) zero_le).trans ?_
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_cardW_inv, one_mul, sum_knownSeed]
      exact ΦinL_le core b hf' hfin
    · -- infinitely many entries: the potential is `1` throughout
      have hone : ∀ z ∈ support ((KF core (.inr (.inr M))).run s), Φ core b z.2 = 1 := by
        intro z hz
        exact Φ_eq_one_of_infinite_subset core b hfin (fTarget_hmsgSet core M s z hz)
      rw [Φ_of_infinite core _ hfin]
      exact expect_le_of_le fun z hz => (hone z hz).le

/-! ### All queries -/

/-- **The step inequality for every query.** -/
theorem step_all (t : (advSpec core).Domain) (b : Budget) (s : FState core) :
    expect ((KF core t).run s) (fun z => Φ core b z.2) ≤ Φ core (b + cost core t) s := by
  rcases t with (n | t) | (⟨⟩ | M)
  · exact step_unif core n b s
  · rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
    · exact step_hash_other core _ (fun R M h => by simp [hIdx] at h) (fun W ctr h => by simp [gIdx] at h) b s
    · exact step_hmsg core R (pk, r, m) b s
    · exact step_grind core W ctr b s
  · exact step_reset core b s
  · exact step_target core M b s

end SphincsG.ITSR.ITSRGRC.Proof
