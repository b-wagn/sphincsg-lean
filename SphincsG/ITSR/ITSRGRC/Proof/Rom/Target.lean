import SphincsG.ITSR.ITSRGRC.Proof.Rom.Fresh

/-!
# The `Target` step

A grinding attempt with randomizer `R` on message `M` either

* finds `(R, M)` uncached (*fresh*): the digest `y` is uniform; if its instance is prepared the
  target is recorded (a *hit*), otherwise `y` is a new hidden candidate (as in `Fresh.lean`);
* or finds `(R, M)` cached (a *landing*) with digest `y'`: if its instance is prepared the
  cached pair `c' = (R, M)` is recorded, which reveals leaves the other candidates on that
  instance may share. If the triple `(c', y')` was already recorded nothing new is revealed;
  otherwise `c'` was a candidate and the increase is exactly the `S ∋ c'` part of the other
  candidates' subset sums (`landing_hit_le`, the quantity `D`).

Averaging over the uniform randomizer, each cached pair lands with probability `1/|Y|`, and the
binomial inequality `powSum_add_le` turns the landing weight `w_f` into `w_{f+1}`
(`fLoop_bound`). The `Target` query itself adds the known-seed flag (`step_target`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof



variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### Linearity helpers -/

theorem sum_mul_sum_mul_powSum {α β : Type} [Fintype α] [Fintype β] {γ : Type} [DecidableEq γ]
    (a : α → ℝ≥0∞) (b : β → ℝ≥0∞) (w : ℝ≥0∞) (T : Finset γ) (g : α → β → Finset γ → ℝ≥0∞) :
    ∑ x, a x * ∑ y, b y * powSum w T (g x y) =
      powSum w T fun S => ∑ x, a x * ∑ y, b y * g x y S := by
  simp_rw [sum_mul_powSum]

theorem sum_mul_sum_mul_finset_sum {α β ι : Type} [Fintype α] [Fintype β] (a : α → ℝ≥0∞)
    (b : β → ℝ≥0∞) (t : Finset ι) (f : α → β → ι → ℝ≥0∞) :
    ∑ x, a x * ∑ y, b y * ∑ i ∈ t, f x y i = ∑ i ∈ t, ∑ x, a x * ∑ y, b y * f x y i := by
  calc ∑ x, a x * ∑ y, b y * ∑ i ∈ t, f x y i
      = ∑ x, ∑ y, ∑ i ∈ t, a x * (b y * f x y i) := by simp_rw [Finset.mul_sum]
    _ = ∑ x, ∑ i ∈ t, ∑ y, a x * (b y * f x y i) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i ∈ t, ∑ x, ∑ y, a x * (b y * f x y i) := Finset.sum_comm
    _ = _ := by simp_rw [Finset.mul_sum]

theorem sum_mul_sum_mul_add' {α β : Type} [Fintype α] [Fintype β] (a : α → ℝ≥0∞) (b : β → ℝ≥0∞)
    (f g : α → β → ℝ≥0∞) :
    ∑ x, a x * ∑ y, b y * (f x y + g x y) =
      ∑ x, a x * ∑ y, b y * f x y + ∑ x, a x * ∑ y, b y * g x y := by
  simp only [mul_add, Finset.sum_add_distrib]

theorem sum_mul_sum_mul_mul_left' {α β : Type} [Fintype α] [Fintype β] (a : α → ℝ≥0∞) (b : β → ℝ≥0∞)
    (c : ℝ≥0∞) (f : α → β → ℝ≥0∞) :
    ∑ x, a x * ∑ y, b y * (c * f x y) = c * ∑ x, a x * ∑ y, b y * f x y := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem sum_mul_const' {α : Type} [Fintype α] (a : α → ℝ≥0∞) (ha : ∑ x, a x = 1) (c : ℝ≥0∞) :
    ∑ x, a x * c = c := by
  rw [← Finset.sum_mul, ha, one_mul]

/-! ### Multiplicities after a refill, averaged over the fresh instance -/

omit [SampleableType (Bytes gp.params.m)] in
/-- The multiplicity of the hit instance after refilling its slot. -/
theorem uCount_set_hit' (Prep : ITSRGRC.Prepared (Inst gp) gp.params.B) (i : Fin gp.params.B)
    (I₀ : Inst gp) (hi : Prep[i] = I₀) :
    ∃ u, uCount Prep I₀ = u + 1 ∧
      ∀ I', uCount (Prep.set i I') I₀ = u + if I' = I₀ then 1 else 0 := by
  have hpos : 1 ≤ uCount Prep I₀ := hi ▸ one_le_uCount Prep i
  refine ⟨uCount Prep I₀ - 1, (Nat.sub_add_cancel hpos).symm, fun I' => ?_⟩
  have h := uCount_set Prep i I' I₀
  rw [ite_eq_left hi] at h
  omega

omit [SampleableType (Bytes gp.params.m)] in
/-- The multiplicity of another instance after refilling a slot. -/
theorem uCount_set_other (Prep : ITSRGRC.Prepared (Inst gp) gp.params.B) (i : Fin gp.params.B)
    (I' J : Inst gp) (h : Prep[i] ≠ J) :
    uCount (Prep.set i I') J = uCount Prep J + if I' = J then 1 else 0 := by
  have := uCount_set Prep i I' J
  rwa [ite_eq_right h, add_zero] at this

omit [SampleableType (Bytes gp.params.m)] in
/-- `sum_uniform_inst` for `Fterm`. -/
theorem sum_uniform_inst_Fterm (σ : Fin gp.params.toParams.k → ℝ≥0∞) (u n : ℕ) (x : ℝ≥0∞) (F : ℕ)
    (J : Inst gp) :
    ∑ I' : Inst gp, qInst gp *
        Fterm (pLeaf gp) (qInst gp) σ (u + if I' = J then 1 else 0) n x F =
      (1 - qInst gp) * Fterm (pLeaf gp) (qInst gp) σ u n x F +
        qInst gp * Fterm (pLeaf gp) (qInst gp) σ (u + 1) n x F :=
  sum_uniform_inst (fun v => Fterm (pLeaf gp) (qInst gp) σ v n x F) u J

omit [SampleableType (Bytes gp.params.m)] in
/-- Refilling a slot whose instance differs from `J`: the expected `Fterm` at `J` gains a draw. -/
theorem sum_uniform_Fterm_other (Prep : ITSRGRC.Prepared (Inst gp) gp.params.B) (i : Fin gp.params.B)
    (J : Inst gp) (h : Prep[i] ≠ J) (σ : Fin gp.params.toParams.k → ℝ≥0∞) (n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    ∑ I' : Inst gp, qInst gp * Fterm (pLeaf gp) (qInst gp) σ (uCount (Prep.set i I') J) n x F =
      Fterm (pLeaf gp) (qInst gp) σ (uCount Prep J) (n + 1) x F := by
  simp_rw [uCount_set_other Prep i _ J h]
  rw [sum_uniform_inst_Fterm, Fterm_succ_n]

omit [SampleableType (Bytes gp.params.m)] in
/-- Refilling the hit slot: the expected `Fterm` at the hit instance has one presence less and
one draw more. -/
theorem sum_uniform_Fterm_hit (Prep : ITSRGRC.Prepared (Inst gp) gp.params.B) (i : Fin gp.params.B)
    (I₀ : Inst gp) (hi : Prep[i] = I₀) (σ : Fin gp.params.toParams.k → ℝ≥0∞) (n : ℕ) (x : ℝ≥0∞)
    (F : ℕ) :
    ∑ I' : Inst gp, qInst gp * Fterm (pLeaf gp) (qInst gp) σ (uCount (Prep.set i I') I₀) n x F ≤
      Fterm (pLeaf gp) (qInst gp) σ (uCount Prep I₀) (n + 1) x F := by
  obtain ⟨u, hu, hset⟩ := uCount_set_hit' Prep i I₀ hi
  simp_rw [hset]
  rw [sum_uniform_inst_Fterm, ← Fterm_succ_n, hu]
  exact Fterm_mono_u σ (Nat.le_succ u) _ _ _

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The weights of the state with a refilled prepared list. -/
theorem gC_set (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (w : ℝ≥0∞) (n F : ℕ)
    (c : core.Y × HmsgInput core) (S : Finset (core.Y × HmsgInput core)) :
    gC core { s with Prep := P } w n F c S =
      match s.cache (hIdx core c.1 c.2) with
      | some y =>
          if Fresh3 core s.Q c y then
            cind core s (instOf y) S *
              Fterm (pLeaf gp) (qInst gp) (σS core s S y) (uCount P (instOf y)) n (xw gp w) F
          else 0
      | none => 0 := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem gI_set (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (w : ℝ≥0∞) (n F : ℕ)
    (I : Inst gp) (S : Finset (core.Y × HmsgInput core)) :
    gI core { s with Prep := P } w n F I S =
      cind core s I S * Fterm (pLeaf gp) (qInst gp) (σIS core s I S) (uCount P I) n (xw gp w) F := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- The expected weights of a candidate after a refill. -/
theorem sum_qInst_gC_set (s : FState core) (i : Fin gp.params.B) (w : ℝ≥0∞) (n F : ℕ)
    (c : core.Y × HmsgInput core) (S : Finset (core.Y × HmsgInput core)) :
    ∑ I' : Inst gp, qInst gp * gC core { s with Prep := s.Prep.set i I' } w n F c S ≤
      gC core s w (n + 1) F c S := by
  simp only [gC_set]
  unfold gC
  rcases hc : s.cache (hIdx core c.1 c.2) with _ | y_c
  · simp
  · simp only
    split_ifs
    · simp_rw [mul_left_comm (qInst gp) (cind core s (instOf y_c) S)]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hI : s.Prep[i] = instOf y_c
      · exact sum_uniform_Fterm_hit s.Prep i _ hI _ _ _ _
      · exact (sum_uniform_Fterm_other s.Prep i _ hI _ _ _ _).le
    · simp

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_qInst_gI_set (s : FState core) (i : Fin gp.params.B) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) :
    ∑ I' : Inst gp, qInst gp * gI core { s with Prep := s.Prep.set i I' } w n F I S ≤
      gI core s w (n + 1) F I S := by
  simp only [gI_set]
  unfold gI
  simp_rw [mul_left_comm (qInst gp) (cind core s I S)]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hI : s.Prep[i] = I
  · exact sum_uniform_Fterm_hit s.Prep i _ hI _ _ _ _
  · exact (sum_uniform_Fterm_other s.Prep i _ hI _ _ _ _).le

/-! ### A hit on a fresh pair -/

section hit

variable (s : FState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp) (i : Fin gp.params.B)
  (I' : Inst gp)

/-- The state after a hit with a fresh digest `y` at `(R, M)`. -/
abbrev hs : FState core :=
  ⟨s.Prep.set i I', s.Q ++ [(R, M, y)], s.cache.cacheQuery (hIdx core R M) y, s.flag⟩

/-- The selected sets after recording a target with instance `I₀` and leaves `ℓ`. -/
def selTh (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) (j : Fin gp.params.toParams.k) : Finset (LeafIdx gp) :=
  if I₀ = I then insert (ℓ j) (selT core s I S j) else selT core s I S j

noncomputable def σSh (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (S : Finset (core.Y × HmsgInput core)) (y_c : Dig gp) (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  if leafAt y_c j ∈ selTh core s I₀ ℓ (instOf y_c) S j then 1 else 0

noncomputable def σISh (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  ((selTh core s I₀ ℓ I S j).card : ℝ≥0∞) * pLeaf gp

/-- The post-hit candidate weight as a function of `(I₀, ℓ, i, I')`. -/
noncomputable def gCh (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (c : core.Y × HmsgInput core) (S : Finset (core.Y × HmsgInput core)) : ℝ≥0∞ :=
  match s.cache (hIdx core c.1 c.2) with
  | some y_c =>
      if Fresh3 core s.Q c y_c then
        cind core s (instOf y_c) S * Fterm (pLeaf gp) (qInst gp) (σSh core s I₀ ℓ S y_c)
          (uCount (s.Prep.set i I') (instOf y_c)) n (xw gp w) F
      else 0
  | none => 0

/-- The post-hit instance weight. -/
noncomputable def gIh (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (I : Inst gp) (S : Finset (core.Y × HmsgInput core)) : ℝ≥0∞ :=
  cind core s I S * Fterm (pLeaf gp) (qInst gp) (σISh core s I₀ ℓ I S) (uCount (s.Prep.set i I') I) n
    (xw gp w) F

/-- The post-hit candidate and instance pieces. -/
noncomputable def hitVal (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp)
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) : ℝ≥0∞ :=
  ∑ c ∈ E, powSum w (E.erase c) (gCh core s i I' w n F I₀ ℓ c) +
    (F : ℝ≥0∞) * (qInst gp * ∑ I, powSum w E (gIh core s i I' w n F I₀ ℓ I))

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hs_cache_ne {c : core.Y × HmsgInput core} (hc : c ≠ (R, M)) :
    (hs core s R M y i I').cache (hIdx core c.1 c.2) = s.cache (hIdx core c.1 c.2) :=
  QueryCache.cacheQuery_of_ne _ _ fun h => hc ((hIdx_inj core).1 h)

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hs_cache_self : (hs core s R M y i I').cache (hIdx core R M) = some y :=
  QueryCache.cacheQuery_self _ _ _

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cand_hs_ne (I : Inst gp) {c : core.Y × HmsgInput core} (hc : c ≠ (R, M)) :
    Cand core (hs core s R M y i I') I c ↔ Cand core s I c :=
  (cand_append_ne core (cq core s R M y) (s.Prep.set i I') R M y I hc).trans
    (cand_cacheQuery_hmsg_ne core s R M y I hc)

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem not_cand_hs_self (I : Inst gp) : ¬ Cand core (hs core s R M y i I') I (R, M) :=
  not_cand_append_self core (cq core s R M y) (s.Prep.set i I') R M y (cq_cache_self core s R M y) I

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cind_hs (I : Inst gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S) :
    cind core (hs core s R M y i I') I S = cind core s I S :=
  cind_congr core I S fun _c hc => cand_hs_ne core s R M y i I' I fun h => hS (h ▸ hc)

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cind_hs_insert (I : Inst gp) (S : Finset (core.Y × HmsgInput core)) :
    cind core (hs core s R M y i I') I (insert (R, M) S) = 0 :=
  cind_eq_zero_of_mem core _ I (Finset.mem_insert_self _ _) (not_cand_hs_self core s R M y i I' I)

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selT_hs (I : Inst gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S)
    (j : Fin gp.params.toParams.k) :
    selT core (hs core s R M y i I') I S j = selTh core s (instOf y) (leafVec y) I S j := by
  have h := selT_append core (cq core s R M y) (s.Prep.set i I') R M y I S j
  rw [selT_cq core s R M y I hS] at h
  exact h

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem fresh3_hs_ne {c : core.Y × HmsgInput core} (hc : c ≠ (R, M)) (y_c : Dig gp) :
    Fresh3 core (hs core s R M y i I').Q c y_c ↔ Fresh3 core s.Q c y_c := by
  show Fresh3 core (s.Q ++ [(R, M, y)]) c y_c ↔ Fresh3 core s.Q c y_c
  rw [fresh3_append]
  refine ⟨fun h => h.1, fun h => ⟨h, fun heq => hc ?_⟩⟩
  obtain ⟨R', M'⟩ := c
  simp only [Prod.mk.injEq] at heq
  simp [heq.1, heq.2.1]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gC_hs {c : core.Y × HmsgInput core} (hc : c ≠ (R, M)) (w : ℝ≥0∞) (n F : ℕ)
    {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S) :
    gC core (hs core s R M y i I') w n F c S = gCh core s i I' w n F (instOf y) (leafVec y) c S := by
  unfold gC gCh
  rw [hs_cache_ne core s R M y i I' hc]
  rcases hc' : s.cache (hIdx core c.1 c.2) with _ | y_c
  · rfl
  · simp only
    rw [cind_hs core s R M y i I' _ hS]
    by_cases hfr : Fresh3 core s.Q c y_c
    · rw [ite_eq_left ((fresh3_hs_ne core s R M y i I' hc y_c).2 hfr), ite_eq_left hfr]
      congr 2
      funext j
      unfold σS σSh
      rw [selT_hs core s R M y i I' _ hS]
    · rw [ite_eq_right (fun h => hfr ((fresh3_hs_ne core s R M y i I' hc y_c).1 h)), ite_eq_right hfr]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem gC_hs_self (w : ℝ≥0∞) (n F : ℕ) (S : Finset (core.Y × HmsgInput core)) :
    gC core (hs core s R M y i I') w n F (R, M) S = 0 := by
  unfold gC
  rw [hs_cache_self]
  simp only
  rw [ite_eq_right]
  intro h
  exact h (List.mem_append_right _ (List.mem_singleton_self _))

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gI_hs (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) {S : Finset (core.Y × HmsgInput core)}
    (hS : (R, M) ∉ S) :
    gI core (hs core s R M y i I') w n F I S = gIh core s i I' w n F (instOf y) (leafVec y) I S := by
  unfold gI gIh
  rw [cind_hs core s R M y i I' I hS]
  congr 2
  funext j
  unfold σIS σISh
  rw [selT_hs core s R M y i I' I hS]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- An old candidate's term after the hit. -/
theorem candT_hs {E : Finset (core.Y × HmsgInput core)} (hE : (R, M) ∉ E) (w : ℝ≥0∞) (n F : ℕ)
    {c : core.Y × HmsgInput core} (hc : c ∈ E) :
    candT core (hs core s R M y i I') (insert (R, M) E) w n F c =
      powSum w (E.erase c) (gCh core s i I' w n F (instOf y) (leafVec y) c) := by
  have hne : c ≠ (R, M) := fun h => hE (h ▸ hc)
  have hnot : (R, M) ∉ E.erase c := fun h => hE (Finset.mem_of_mem_erase h)
  unfold candT
  rw [Finset.erase_insert_of_ne (Ne.symm hne), powSum_insert_of_zero hnot w fun S hS => ?_]
  · exact powSum_congr fun S hS => gC_hs core s R M y i I' hne w n F fun h => hnot (hS h)
  · unfold gC
    rw [hs_cache_ne core s R M y i I' hne]
    rcases hc' : s.cache (hIdx core c.1 c.2) with _ | y_c
    · rfl
    · simp only
      split_ifs
      · rw [cind_hs_insert, zero_mul]
      · rfl

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The recorded pair's term after the hit. -/
theorem candT_hs_self (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) :
    candT core (hs core s R M y i I') (insert (R, M) E) w n F (R, M) = 0 := by
  unfold candT
  rw [powSum_congr fun S _ => gC_hs_self core s R M y i I' w n F S, powSum_zero_fun]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- An instance term after the hit. -/
theorem instA_hs {E : Finset (core.Y × HmsgInput core)} (hE : (R, M) ∉ E) (w : ℝ≥0∞) (n F : ℕ)
    (I : Inst gp) :
    instA core (hs core s R M y i I') (insert (R, M) E) w n F I =
      powSum w E (gIh core s i I' w n F (instOf y) (leafVec y) I) := by
  unfold instA
  rw [powSum_insert_of_zero hE w fun S hS => ?_]
  · exact powSum_congr fun S hS => gI_hs core s R M y i I' w n F I fun h => hE (hS h)
  · unfold gI
    rw [cind_hs_insert, zero_mul]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The pieces after a hit** are `hitVal`. -/
theorem hit_pieces {E : Finset (core.Y × HmsgInput core)} (hE : (R, M) ∉ E) (w : ℝ≥0∞) (n F : ℕ) :
    candSumT core (hs core s R M y i I') (insert (R, M) E) w n F +
        (F : ℝ≥0∞) * avgA core (hs core s R M y i I') (insert (R, M) E) w n F =
      hitVal core s i I' E w n F (instOf y) (leafVec y) := by
  unfold candSumT avgA hitVal
  rw [Finset.sum_insert hE, candT_hs_self, zero_add,
    Finset.sum_congr rfl fun c hc => candT_hs core s R M y i I' hE w n F hc,
    Finset.sum_congr rfl fun I _ => instA_hs core s R M y i I' hE w n F I]

/-! #### Averaging the hit -/

variable (I₀ : Inst gp)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- The hit identity for one candidate weight. -/
theorem sum_gCh (hi : s.Prep[i] = I₀) (w : ℝ≥0∞) (n F : ℕ) (c : core.Y × HmsgInput core)
    (S : Finset (core.Y × HmsgInput core)) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * gCh core s i I' w n F I₀ ℓ c S =
      gC core s w (n + 1) F c S := by
  unfold gCh gC
  rcases hc : s.cache (hIdx core c.1 c.2) with _ | y_c
  · simp
  · simp only
    split_ifs
    · -- pull the indicator out
      have h1 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
          (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * ∑ I' : Inst gp, qInst gp *
            (cind core s (instOf y_c) S * Fterm (pLeaf gp) (qInst gp) (σSh core s I₀ ℓ S y_c)
              (uCount (s.Prep.set i I') (instOf y_c)) n (xw gp w) F) =
          cind core s (instOf y_c) S * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
            ∑ I' : Inst gp, qInst gp * Fterm (pLeaf gp) (qInst gp) (σSh core s I₀ ℓ S y_c)
              (uCount (s.Prep.set i I') (instOf y_c)) n (xw gp w) F) := by
        intro ℓ
        simp_rw [mul_left_comm (qInst gp) (cind core s (instOf y_c) S)]
        rw [← Finset.mul_sum]
        ring
      simp_rw [h1]
      rw [← Finset.mul_sum]
      congr 1
      by_cases hI : instOf y_c = I₀
      · obtain ⟨u, hu, hset⟩ := uCount_set_hit' s.Prep i I₀ hi
        have hσ : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp, σSh core s I₀ ℓ S y_c =
            fun j => if leafAt y_c j ∈ insert (ℓ j) (selT core s I₀ S j) then (1 : ℝ≥0∞) else 0 := by
          intro ℓ; funext j; unfold σSh selTh; rw [hI, ite_eq_left rfl]
        simp_rw [hI, hset, hσ, sum_uniform_inst_Fterm]
        rw [hu]
        have hσ' : σS core s S y_c = fun j => if leafAt y_c j ∈ selT core s I₀ S j then (1 : ℝ≥0∞) else 0 := by
          funext j; unfold σS; rw [hI]
        rw [hσ']
        exact Fterm_hit_expect (fun _ => pLeaf gp) sum_pLeaf _
          (fun j v => if leafAt y_c j ∈ insert v (selT core s I₀ S j) then 1 else 0)
          (fun j v => ite_mem_le_one _ _) (fun j => sum_indicator_insert _ _) u n (xw gp w) F
      · have hσ : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp, σSh core s I₀ ℓ S y_c = σS core s S y_c := by
          intro ℓ; funext j; unfold σSh selTh σS
          rw [ite_eq_right (show ¬ I₀ = instOf y_c from fun h => hI h.symm)]
        simp_rw [hσ, sum_uniform_Fterm_other s.Prep i _ (show s.Prep[i] ≠ instOf y_c from
          fun h => hI (h.symm.trans hi))]
        exact sum_mul_const' _ sum_prod_pLeaf _
    · simp

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- The hit identity for one instance weight. -/
theorem sum_gIh (hi : s.Prep[i] = I₀) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * gIh core s i I' w n F I₀ ℓ I S =
      gI core s w (n + 1) F I S := by
  unfold gIh gI
  have h1 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * ∑ I' : Inst gp, qInst gp *
        (cind core s I S * Fterm (pLeaf gp) (qInst gp) (σISh core s I₀ ℓ I S)
          (uCount (s.Prep.set i I') I) n (xw gp w) F) =
      cind core s I S * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * Fterm (pLeaf gp) (qInst gp) (σISh core s I₀ ℓ I S)
          (uCount (s.Prep.set i I') I) n (xw gp w) F) := by
    intro ℓ
    simp_rw [mul_left_comm (qInst gp) (cind core s I S)]
    rw [← Finset.mul_sum]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum]
  congr 1
  by_cases hI : I = I₀
  · subst hI
    obtain ⟨u, hu, hset⟩ := uCount_set_hit' s.Prep i I hi
    have hσ : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp, σISh core s I ℓ I S =
        fun j => ((insert (ℓ j) (selT core s I S j)).card : ℝ≥0∞) * pLeaf gp := by
      intro ℓ; funext j; unfold σISh selTh; rw [ite_eq_left rfl]
    simp_rw [hset, hσ, sum_uniform_inst_Fterm]
    rw [hu]
    exact Fterm_hit_expect (fun _ => pLeaf gp) sum_pLeaf (σIS core s I S)
      (fun j v => ((insert v (selT core s I S j)).card : ℝ≥0∞) * pLeaf gp)
      (fun j v => card_mul_pLeaf_le_one _) (fun j => sum_revealed_insert _) u n (xw gp w) F
  · have hσ : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp, σISh core s I₀ ℓ I S = σIS core s I S := by
      intro ℓ; funext j; unfold σISh selTh σIS
      rw [ite_eq_right (show ¬ I₀ = I from fun h => hI h.symm)]
    simp_rw [hσ, sum_uniform_Fterm_other s.Prep i _ (show s.Prep[i] ≠ I from
      fun h => hI (h.symm.trans hi))]
    exact sum_mul_const' _ sum_prod_pLeaf _

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- **The hit is a martingale step.** -/
theorem sum_hitVal (hi : s.Prep[i] = I₀) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * hitVal core s i I' E w n F I₀ ℓ =
      candSumT core s E w (n + 1) F + (F : ℝ≥0∞) * avgA core s E w (n + 1) F := by
  unfold hitVal candSumT avgA
  rw [sum_mul_sum_mul_add', sum_mul_sum_mul_finset_sum, sum_mul_sum_mul_mul_left',
    sum_mul_sum_mul_mul_left', sum_mul_sum_mul_finset_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    unfold candT
    rw [sum_mul_sum_mul_powSum]
    exact powSum_congr fun S _ => sum_gCh core s i I₀ hi w n F c S
  · congr 2
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold instA
    rw [sum_mul_sum_mul_powSum]
    exact powSum_congr fun S _ => sum_gIh core s i I₀ hi w n F I S

end hit

/-! ### A landing on a cached pair -/

section landing

variable (s : FState core) (R : core.Y) (M : HmsgInput core) (y' : Dig gp) (i : Fin gp.params.B)
  (I' : Inst gp)

/-- The state after recording the cached pair `(R, M)` with its cached digest `y'`. -/
abbrev hl : FState core := ⟨s.Prep.set i I', s.Q ++ [(R, M, y')], s.cache, s.flag⟩

/-- The state with the slot refilled only. -/
abbrev sp : FState core := { s with Prep := s.Prep.set i I' }

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem hl_cache : (hl core s R M y' i I').cache = s.cache := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem hl_Q : (hl core s R M y' i I').Q = s.Q ++ [(R, M, y')] := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem hl_Prep : (hl core s R M y' i I').Prep = s.Prep.set i I' := rfl

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cand_hl_ne (I : Inst gp) {c : core.Y × HmsgInput core} (hc : c ≠ (R, M)) :
    Cand core (hl core s R M y' i I') I c ↔ Cand core s I c :=
  cand_append_ne core s (s.Prep.set i I') R M y' I hc

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem not_cand_hl_self (hc' : s.cache (hIdx core R M) = some y') (I : Inst gp) :
    ¬ Cand core (hl core s R M y' i I') I (R, M) :=
  not_cand_append_self core s (s.Prep.set i I') R M y' hc' I

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cind_hl (hc' : s.cache (hIdx core R M) = some y') (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) :
    cind core (hl core s R M y' i I') I S = (if (R, M) ∈ S then 0 else 1) * cind core s I S := by
  by_cases hmem : (R, M) ∈ S
  · rw [cind_eq_zero_of_mem core _ I hmem (not_cand_hl_self core s R M y' i I' hc' I), ite_eq_left hmem,
      zero_mul]
  · rw [ite_eq_right hmem, one_mul]
    exact cind_congr core I S fun c hc => cand_hl_ne core s R M y' i I' I fun h => hmem (h ▸ hc)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selT_hl (I : Inst gp) (S : Finset (core.Y × HmsgInput core)) (j : Fin gp.params.toParams.k) :
    selT core (hl core s R M y' i I') I S j =
      if instOf y' = I then insert (leafAt y' j) (selT core s I S j) else selT core s I S j :=
  selT_append core s (s.Prep.set i I') R M y' I S j

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem fresh3_hl_ne {c : core.Y × HmsgInput core} (hc : c ≠ (R, M)) (y_c : Dig gp) :
    Fresh3 core (hl core s R M y' i I').Q c y_c ↔ Fresh3 core s.Q c y_c := by
  show Fresh3 core (s.Q ++ [(R, M, y')]) c y_c ↔ Fresh3 core s.Q c y_c
  rw [fresh3_append]
  refine ⟨fun h => h.1, fun h => ⟨h, fun heq => hc ?_⟩⟩
  obtain ⟨R', M'⟩ := c
  simp only [Prod.mk.injEq] at heq
  simp [heq.1, heq.2.1]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- With the cached pair a candidate: the weights of another candidate on the same instance are
the weights of the refilled state on the subset extended by `(R, M)`. -/
theorem gC_hl_same (hc' : s.cache (hIdx core R M) = some y') (hfr : Fresh3 core s.Q (R, M) y')
    {c : core.Y × HmsgInput core} (hc : c ≠ (R, M))
    {y_c : Dig gp} (hcc : s.cache (hIdx core c.1 c.2) = some y_c) (hI : instOf y_c = instOf y')
    (w : ℝ≥0∞) (n F : ℕ) (S : Finset (core.Y × HmsgInput core)) :
    gC core (hl core s R M y' i I') w n F c S =
      (if (R, M) ∈ S then 0 else 1) * gC core (sp core s i I') w n F c (insert (R, M) S) := by
  have hcand : Cand core s (instOf y_c) (R, M) := ⟨y', hc', hfr, hI.symm⟩
  rw [gC_set]
  unfold gC
  simp only [hcc]
  rw [cind_hl core s R M y' i I' hc', cind_insert, ite_eq_left hcand, one_mul]
  by_cases hfc : Fresh3 core s.Q c y_c
  · rw [ite_eq_left ((fresh3_hl_ne core s R M y' i I' hc y_c).2 hfc), ite_eq_left hfc]
    have hσ : σS core (hl core s R M y' i I') S y_c = σS core s (insert (R, M) S) y_c := by
      funext j
      unfold σS
      rw [selT_hl, ite_eq_left hI.symm, selT_insert core s _ (RM := (R, M)) hc']
    rw [hσ]
    ring
  · rw [ite_eq_right (fun h => hfc ((fresh3_hl_ne core s R M y' i I' hc y_c).1 h)), ite_eq_right hfc, mul_zero]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The weights of a candidate on another instance are at most those of the refilled state. -/
theorem gC_hl_other (hc' : s.cache (hIdx core R M) = some y') {c : core.Y × HmsgInput core}
    (hc : c ≠ (R, M)) {y_c : Dig gp}
    (hcc : s.cache (hIdx core c.1 c.2) = some y_c) (hI : instOf y_c ≠ instOf y') (w : ℝ≥0∞) (n F : ℕ)
    (S : Finset (core.Y × HmsgInput core)) :
    gC core (hl core s R M y' i I') w n F c S ≤ gC core (sp core s i I') w n F c S := by
  rw [gC_set]
  unfold gC
  simp only [hcc]
  rw [cind_hl core s R M y' i I' hc']
  by_cases hfc : Fresh3 core s.Q c y_c
  · rw [ite_eq_left ((fresh3_hl_ne core s R M y' i I' hc y_c).2 hfc), ite_eq_left hfc]
    have hσ : σS core (hl core s R M y' i I') S y_c = σS core s S y_c := by
      funext j
      unfold σS
      rw [selT_hl, ite_eq_right (show ¬ instOf y' = instOf y_c from fun h => hI h.symm)]
    rw [hσ, mul_assoc]
    exact mul_le_of_le_one_left zero_le (by split_ifs <;> simp)
  · rw [ite_eq_right (fun h => hfc ((fresh3_hl_ne core s R M y' i I' hc y_c).1 h)), ite_eq_right hfc]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem gC_hl_self (hc' : s.cache (hIdx core R M) = some y') (w : ℝ≥0∞) (n F : ℕ)
    (S : Finset (core.Y × HmsgInput core)) :
    gC core (hl core s R M y' i I') w n F (R, M) S = 0 := by
  unfold gC
  simp only [hc']
  rw [ite_eq_right]
  intro h
  exact h (List.mem_append_right _ (List.mem_singleton_self _))

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gI_hl_same (hc' : s.cache (hIdx core R M) = some y') (hfr : Fresh3 core s.Q (R, M) y')
    (w : ℝ≥0∞) (n F : ℕ) (S : Finset (core.Y × HmsgInput core)) :
    gI core (hl core s R M y' i I') w n F (instOf y') S =
      (if (R, M) ∈ S then 0 else 1) * gI core (sp core s i I') w n F (instOf y') (insert (R, M) S) := by
  have hcand : Cand core s (instOf y') (R, M) := ⟨y', hc', hfr, rfl⟩
  rw [gI_set]
  unfold gI
  simp only
  rw [cind_hl core s R M y' i I' hc', cind_insert, ite_eq_left hcand, one_mul]
  have hσ : σIS core (hl core s R M y' i I') (instOf y') S =
      σIS core s (instOf y') (insert (R, M) S) := by
    funext j
    unfold σIS
    rw [selT_hl, ite_eq_left rfl, selT_insert core s _ (RM := (R, M)) hc']
  rw [hσ]
  ring

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gI_hl_other (hc' : s.cache (hIdx core R M) = some y') (I : Inst gp) (hI : I ≠ instOf y')
    (w : ℝ≥0∞) (n F : ℕ) (S : Finset (core.Y × HmsgInput core)) :
    gI core (hl core s R M y' i I') w n F I S ≤ gI core (sp core s i I') w n F I S := by
  rw [gI_set]
  unfold gI
  simp only
  rw [cind_hl core s R M y' i I' hc']
  have hσ : σIS core (hl core s R M y' i I') I S = σIS core s I S := by
    funext j
    unfold σIS
    rw [selT_hl, ite_eq_right (Ne.symm hI)]
  rw [hσ, mul_assoc]
  exact mul_le_of_le_one_left zero_le (by split_ifs <;> simp)

/-- **The landing increase**: the `S ∋ c'` parts of the subset sums of the candidates on the
instance of `c'`, and of the instance terms. -/
noncomputable def D (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ)
    (c' : core.Y × HmsgInput core) : ℝ≥0∞ :=
  ∑ c ∈ E.erase c', powSum w ((E.erase c).erase c') (fun S => gC core s w n F c (insert c' S)) +
    (F : ℝ≥0∞) * (qInst gp * ∑ I, powSum w (E.erase c') (fun S => gI core s w n F I (insert c' S)))

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A landing hit on a candidate, averaged over the refill. -/
theorem landing_hit_le (hc' : s.cache (hIdx core R M) = some y') (hfr : Fresh3 core s.Q (R, M) y')
    {E : Finset (core.Y × HmsgInput core)}
    (hE : (R, M) ∈ E) (_hi : s.Prep[i] = instOf y') (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * (candSumT core (hl core s R M y' i I') E w n F +
        (F : ℝ≥0∞) * avgA core (hl core s R M y' i I') E w n F) ≤
      candSumT core s E w (n + 1) F + (F : ℝ≥0∞) * avgA core s E w (n + 1) F +
        D core s E w (n + 1) F (R, M) := by
  unfold candSumT avgA D
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hper : ∀ c ∈ E, ∑ I' : Inst gp, qInst gp * candT core (hl core s R M y' i I') E w n F c ≤
      candT core s E w (n + 1) F c + if c ≠ (R, M) then
        powSum w ((E.erase c).erase (R, M)) (fun S => gC core s w (n + 1) F c (insert (R, M) S))
      else 0 := by
    intro c hcE
    by_cases hne : c = (R, M)
    · rw [hne, ite_eq_right (show ¬ ((R, M) ≠ (R, M)) from fun h => h rfl), add_zero]
      have hself : ∀ I', candT core (hl core s R M y' i I') E w n F (R, M) = 0 := by
        intro I'
        unfold candT
        rw [powSum_congr fun S _ => gC_hl_self core s R M y' i I' hc' w n F S, powSum_zero_fun]
      simp only [hself, mul_zero, Finset.sum_const_zero]
      exact zero_le
    · rw [ite_eq_left hne]
      rcases hcc : s.cache (hIdx core c.1 c.2) with _ | y_c
      · have : ∀ I', candT core (hl core s R M y' i I') E w n F c = 0 := fun I' =>
          candT_of_none core _ E w n F c hcc
        simp only [this, mul_zero, Finset.sum_const_zero]
        exact zero_le
      · by_cases hI : instOf y_c = instOf y'
        · refine le_add_left ?_
          unfold candT
          have hmem : (R, M) ∈ E.erase c := Finset.mem_erase.2 ⟨Ne.symm hne, hE⟩
          have heq : ∀ I', powSum w (E.erase c) (gC core (hl core s R M y' i I') w n F c) =
              powSum w ((E.erase c).erase (R, M))
                (fun S => gC core (sp core s i I') w n F c (insert (R, M) S)) := by
            intro I'
            rw [powSum_congr fun S _ => gC_hl_same core s R M y' i I' hc' hfr hne hcc hI w n F S]
            conv_lhs => rw [← Finset.insert_erase hmem]
            exact powSum_insert_indicator (Finset.notMem_erase _ _) w _
          simp_rw [heq]
          rw [sum_mul_powSum]
          exact powSum_mono_g fun S _ => sum_qInst_gC_set core s i w n F c (insert (R, M) S)
        · refine le_add_right ?_
          unfold candT
          refine le_trans (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
            (powSum_mono_g fun S _ => gC_hl_other core s R M y' i I' hc' hne hcc hI w n F S) zero_le) ?_
          rw [sum_mul_powSum]
          exact powSum_mono_g fun S _ => sum_qInst_gC_set core s i w n F c S
  have hcand : ∑ I' : Inst gp, ∑ c ∈ E, qInst gp * candT core (hl core s R M y' i I') E w n F c ≤
      ∑ c ∈ E, candT core s E w (n + 1) F c +
        ∑ c ∈ E.erase (R, M), powSum w ((E.erase c).erase (R, M))
          (fun S => gC core s w (n + 1) F c (insert (R, M) S)) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_ne']
  have hinst : ∑ I' : Inst gp, ∑ I, qInst gp * ((F : ℝ≥0∞) * (qInst gp *
      instA core (hl core s R M y' i I') E w n F I)) ≤
      ∑ I, (F : ℝ≥0∞) * (qInst gp * instA core s E w (n + 1) F I) +
        ∑ I, (F : ℝ≥0∞) * (qInst gp * powSum w (E.erase (R, M))
          (fun S => gI core s w (n + 1) F I (insert (R, M) S))) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    have hpull : ∀ X : Inst gp → ℝ≥0∞, ∑ I' : Inst gp, qInst gp * ((F : ℝ≥0∞) * (qInst gp * X I')) =
        (F : ℝ≥0∞) * (qInst gp * ∑ I' : Inst gp, qInst gp * X I') := by
      intro X
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun I' _ => by ring
    rw [hpull, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
    by_cases hI : I = instOf y'
    · subst hI
      refine le_add_left ?_
      unfold instA
      have hmem : (R, M) ∈ E := hE
      have heq : ∀ I', powSum w E (gI core (hl core s R M y' i I') w n F (instOf y')) =
          powSum w (E.erase (R, M))
            (fun S => gI core (sp core s i I') w n F (instOf y') (insert (R, M) S)) := by
        intro I'
        rw [powSum_congr fun S _ => gI_hl_same core s R M y' i I' hc' hfr w n F S]
        conv_lhs => rw [← Finset.insert_erase hmem]
        exact powSum_insert_indicator (Finset.notMem_erase _ _) w _
      simp_rw [heq]
      rw [sum_mul_powSum]
      exact powSum_mono_g fun S _ => sum_qInst_gI_set core s i w n F _ (insert (R, M) S)
    · refine le_add_right ?_
      unfold instA
      refine le_trans (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
        (powSum_mono_g fun S _ => gI_hl_other core s R M y' i I' hc' I hI w n F S) zero_le) ?_
      rw [sum_mul_powSum]
      exact powSum_mono_g fun S _ => sum_qInst_gI_set core s i w n F I S
  calc _ ≤ _ := add_le_add hcand hinst
    _ = _ := by ring

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A landing hit on a recorded pair: nothing new is revealed. -/
theorem landing_rerecord_le (hc' : s.cache (hIdx core R M) = some y')
    (hnf : ¬ Fresh3 core s.Q (R, M) y') (E : Finset (core.Y × HmsgInput core))
    (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * (candSumT core (hl core s R M y' i I') E w n F +
        (F : ℝ≥0∞) * avgA core (hl core s R M y' i I') E w n F) ≤
      candSumT core s E w (n + 1) F + (F : ℝ≥0∞) * avgA core s E w (n + 1) F := by
  have hmemQ : (R, M, y') ∈ s.Q := by
    unfold Fresh3 at hnf; simpa using hnf
  -- the recorded pair is no candidate before or after
  have hnc : ∀ I, ¬ Cand core s I (R, M) := by
    rintro I ⟨y, hy, hfr, -⟩
    rw [hc'] at hy
    obtain rfl := Option.some_injective _ hy
    exact hnf hfr
  have hcind : ∀ (I' : Inst gp) I S, cind core (hl core s R M y' i I') I S = cind core s I S := by
    intro I' I S
    refine cind_congr core I S fun c _ => ?_
    by_cases hc : c = (R, M)
    · rw [hc]
      exact ⟨fun h => absurd h (not_cand_hl_self core s R M y' i I' hc' I), fun h => absurd h (hnc I)⟩
    · exact cand_hl_ne core s R M y' i I' I hc
  have hsel : ∀ (I' : Inst gp) I S j, selT core (hl core s R M y' i I') I S j = selT core s I S j := by
    intro I' I S j
    exact selT_append_of_mem core s _ R M y' hmemQ I S j
  have hgC : ∀ (I' : Inst gp) c S,
      gC core (hl core s R M y' i I') w n F c S = gC core (sp core s i I') w n F c S := by
    intro I' c S
    rw [gC_set]
    unfold gC
    simp only
    rcases hcc : s.cache (hIdx core c.1 c.2) with _ | y_c
    · rfl
    · simp only
      have hfr : Fresh3 core (s.Q ++ [(R, M, y')]) c y_c ↔ Fresh3 core s.Q c y_c := by
        rw [fresh3_append]
        refine ⟨fun h => h.1, fun h => ⟨h, fun heq => ?_⟩⟩
        obtain ⟨R', M'⟩ := c
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hR, hM, hy⟩ := heq
        apply hnf
        rw [hR, hM, hy]
        exact h
      have hσ : σS core (hl core s R M y' i I') S y_c = σS core s S y_c := by
        funext j; unfold σS; rw [hsel]
      by_cases h : Fresh3 core s.Q c y_c
      · rw [ite_eq_left (hfr.2 h), ite_eq_left h, hcind, hσ]
      · rw [ite_eq_right (fun h' => h (hfr.1 h')), ite_eq_right h]
  have hgI : ∀ (I' : Inst gp) I S,
      gI core (hl core s R M y' i I') w n F I S = gI core (sp core s i I') w n F I S := by
    intro I' I S
    rw [gI_set]
    unfold gI
    simp only
    have hσ : σIS core (hl core s R M y' i I') I S = σIS core s I S := by
      funext j; unfold σIS; rw [hsel]
    rw [hcind, hσ]
  have hgC' : ∀ (I' : Inst gp) c,
      gC core (hl core s R M y' i I') w n F c = gC core (sp core s i I') w n F c :=
    fun I' c => funext (hgC I' c)
  have hgI' : ∀ (I' : Inst gp) I,
      gI core (hl core s R M y' i I') w n F I = gI core (sp core s i I') w n F I :=
    fun I' I => funext (hgI I' I)
  unfold candSumT avgA
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    unfold candT
    simp_rw [hgC']
    rw [sum_mul_powSum]
    exact powSum_mono_g fun S _ => sum_qInst_gC_set core s i w n F c S
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun I _ => ?_
    have hpull : ∀ X : Inst gp → ℝ≥0∞, ∑ I' : Inst gp, qInst gp * ((F : ℝ≥0∞) * (qInst gp * X I')) =
        (F : ℝ≥0∞) * (qInst gp * ∑ I' : Inst gp, qInst gp * X I') := by
      intro X
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun I' _ => by ring
    rw [hpull]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
    unfold instA
    simp_rw [hgI']
    rw [sum_mul_powSum]
    exact powSum_mono_g fun S _ => sum_qInst_gI_set core s i w n F I S

end landing

end SphincsG.ITSR.ITSRGRC.Proof
