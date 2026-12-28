import SphincsG.ITSR.ITSRGRC.Proof.Rom.Steps

/-!
# A fresh `H_msg` digest

Caching a fresh digest `y` at a pair `RM = (R, M)` adds `RM` to the entries. Its effect on the
potential pieces, pointwise in `y`, is bounded by explicit functions of the digest's instance
`I₀ = inst y` and leaves `ℓ = leafVec y` (`newCandBound`); averaging over a uniform digest
(uniform `I₀` and `ℓ`, `sum_uniform_digest`) gives the pieces at `F + 1` future candidates:

* the new candidate's own term averages to `instA I₀`, hence to `avgA` over `I₀`
  (`Fterm_expect_one`);
* every other candidate `c` on `I₀` gains the summands `S ∋ RM`, whose average is `w · gCp c`,
  the term of `c` with one more presence (`Fterm_expect`); together with the `q` chance that
  `I₀` is `c`'s instance this is the Pascal step `gC (F) + q w · gCp (F) = gC (F + 1)`
  (`Fterm_succ`); likewise for the instance terms.

`step_hmsg` is the resulting step inequality for the adversary's `H_msg` queries; the same
bound serves the missed grinding attempts (`Target.lean`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof



variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### Selection vectors with one more leaf vector -/

/-- `σS` with the leaf vector `ℓ` also selected. -/
noncomputable def σSx (s : FState core) (S : Finset (core.Y × HmsgInput core))
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (y : Dig gp) (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  if leafAt y j ∈ insert (ℓ j) (selT core s (instOf y) S j) then 1 else 0

/-- `σIS` with the leaf vector `ℓ` also selected. -/
noncomputable def σISx (s : FState core) (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  ((insert (ℓ j) (selT core s I S j)).card : ℝ≥0∞) * pLeaf gp

/-- The selection indicators of a fresh digest with leaves `ℓ` on instance `I`. -/
noncomputable def σnew (s : FState core) (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  if ℓ j ∈ selT core s I S j then 1 else 0

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- One more selected uniform leaf per tree acts as one more presence (candidate version). -/
theorem sum_Fterm_σSx (s : FState core) (S : Finset (core.Y × HmsgInput core)) (y : Dig gp)
    (u n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        Fterm (pLeaf gp) (qInst gp) (σSx core s S ℓ y) u n x F =
      Fterm (pLeaf gp) (qInst gp) (σS core s S y) (u + 1) n x F :=
  Fterm_expect (fun _ => pLeaf gp) sum_pLeaf (σS core s S y)
    (fun j v => if leafAt y j ∈ insert v (selT core s (instOf y) S j) then 1 else 0)
    (fun _j _v => ite_mem_le_one _ _) (fun _j => sum_indicator_insert _ _) u n x F

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- One more selected uniform leaf per tree acts as one more presence (instance version). -/
theorem sum_Fterm_σISx (s : FState core) (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (u n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        Fterm (pLeaf gp) (qInst gp) (σISx core s I S ℓ) u n x F =
      Fterm (pLeaf gp) (qInst gp) (σIS core s I S) (u + 1) n x F :=
  Fterm_expect (fun _ => pLeaf gp) sum_pLeaf (σIS core s I S)
    (fun j v => ((insert v (selT core s I S j)).card : ℝ≥0∞) * pLeaf gp)
    (fun _j _v => card_mul_pLeaf_le_one _) (fun _j => sum_revealed_insert _) u n x F

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- A fresh digest's own selection indicators average to the selected fractions. -/
theorem sum_Fterm_σnew (s : FState core) (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (u n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        Fterm (pLeaf gp) (qInst gp) (σnew core s I S ℓ) u n x F =
      Fterm (pLeaf gp) (qInst gp) (σIS core s I S) u n x F :=
  Fterm_expect_one (fun _ => pLeaf gp) sum_pLeaf (σIS core s I S)
    (fun j v => if v ∈ selT core s I S j then 1 else 0) (fun _j _v => ite_mem_le_one _ _)
    (fun _j => sum_indicator_mem _) u n x F

/-! ### Shifted weights -/

/-- `gC` with one more presence. -/
noncomputable def gCp (s : FState core) (w : ℝ≥0∞) (n F : ℕ) (RM : core.Y × HmsgInput core)
    (S : Finset (core.Y × HmsgInput core)) : ℝ≥0∞ :=
  match s.cache (hIdx core RM.1 RM.2) with
  | some y =>
      if Fresh3 core s.Q RM y then
        cind core s (instOf y) S *
          Fterm (pLeaf gp) (qInst gp) (σS core s S y) (uCount s.Prep (instOf y) + 1) n (xw gp w) F
      else 0
  | none => 0

/-- `gI` with one more presence. -/
noncomputable def gIp (s : FState core) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) : ℝ≥0∞ :=
  cind core s I S * Fterm (pLeaf gp) (qInst gp) (σIS core s I S) (uCount s.Prep I + 1) n (xw gp w) F

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- **The Pascal step for candidates.** -/
theorem gC_add_gCp (s : FState core) (w : ℝ≥0∞) (n F : ℕ) (RM : core.Y × HmsgInput core)
    (S : Finset (core.Y × HmsgInput core)) :
    gC core s w n F RM S + xw gp w * gCp core s w n F RM S = gC core s w n (F + 1) RM S := by
  unfold gC gCp
  rcases h : s.cache (hIdx core RM.1 RM.2) with _ | y
  · simp
  · simp only
    split_ifs
    · rw [Fterm_succ]; ring
    · simp

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- **The Pascal step for instances.** -/
theorem gI_add_gIp (s : FState core) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) :
    gI core s w n F I S + xw gp w * gIp core s w n F I S = gI core s w n (F + 1) I S := by
  unfold gI gIp
  rw [Fterm_succ]; ring

/-! ### The state after caching a fresh digest -/

section fresh

variable (s : FState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp)

/-- The state after caching `y` at `(R, M)`. -/
abbrev cq : FState core := { s with cache := s.cache.cacheQuery (hIdx core R M) y }

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cq_cache_ne {c : core.Y × HmsgInput core} (hc : c ≠ (R, M)) :
    (cq core s R M y).cache (hIdx core c.1 c.2) = s.cache (hIdx core c.1 c.2) :=
  QueryCache.cacheQuery_of_ne _ _ fun h => hc ((hIdx_inj core).1 h)

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cq_cache_self : (cq core s R M y).cache (hIdx core R M) = some y :=
  QueryCache.cacheQuery_self _ _ _

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cind_cq (I : Inst gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S) :
    cind core (cq core s R M y) I S = cind core s I S :=
  cind_congr core I S fun _c hc => cand_cacheQuery_hmsg_ne core s R M y I fun h => hS (h ▸ hc)

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selT_cq (I : Inst gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S)
    (j : Fin gp.params.toParams.k) : selT core (cq core s R M y) I S j = selT core s I S j :=
  selT_congr core (s := s) (s' := cq core s R M y) I S rfl
    (fun _c hc => cq_cache_ne core s R M y fun h => hS (h ▸ hc)) j

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selT_cq_insert (I : Inst gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S)
    (j : Fin gp.params.toParams.k) :
    selT core (cq core s R M y) I (insert (R, M) S) j = insert (leafAt y j) (selT core s I S j) := by
  rw [selT_insert core (cq core s R M y) I (cq_cache_self core s R M y), selT_cq core s R M y I hS]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem σS_cq (y_c : Dig gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S) :
    σS core (cq core s R M y) S y_c = σS core s S y_c := by
  funext j; unfold σS; rw [selT_cq core s R M y _ hS]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem σS_cq_insert (y_c : Dig gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S) :
    σS core (cq core s R M y) (insert (R, M) S) y_c = σSx core s S (leafVec y) y_c := by
  funext j; unfold σS σSx; rw [selT_cq_insert core s R M y _ hS]; rfl

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem σIS_cq (I : Inst gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S) :
    σIS core (cq core s R M y) I S = σIS core s I S := by
  funext j; unfold σIS; rw [selT_cq core s R M y I hS]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem σIS_cq_insert (I : Inst gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S) :
    σIS core (cq core s R M y) I (insert (R, M) S) = σISx core s I S (leafVec y) := by
  funext j; unfold σIS σISx; rw [selT_cq_insert core s R M y I hS]; rfl

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cind_cq_insert (I : Inst gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S) :
    cind core (cq core s R M y) I (insert (R, M) S) ≤
      (if instOf y = I then 1 else 0) * cind core s I S := by
  rw [cind_insert, cind_cq core s R M y I hS]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  by_cases h : Cand core (cq core s R M y) I (R, M)
  · rw [ite_eq_left h, ite_eq_left ((cand_cacheQuery_hmsg_self core s R M y I).1 h).2]
  · rw [ite_eq_right h]; exact zero_le

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The weights of an old candidate `c` in the new state: unchanged on subsets avoiding `(R, M)`. -/
theorem gC_cq_of_notMem {c : core.Y × HmsgInput core} (hc : c ≠ (R, M)) (w : ℝ≥0∞) (n F : ℕ)
    {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S) :
    gC core (cq core s R M y) w n F c S = gC core s w n F c S := by
  unfold gC
  rw [cq_cache_ne core s R M y hc]
  rcases hc' : s.cache (hIdx core c.1 c.2) with _ | y_c
  · rfl
  · simp only
    split_ifs
    · rw [cind_cq core s R M y _ hS, σS_cq core s R M y _ hS]
    · rfl

/-- The weight of candidate `c` on a subset extended by the new leaf vector `ℓ`. -/
noncomputable def gCx (s : FState core) (w : ℝ≥0∞) (n F : ℕ) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (c : core.Y × HmsgInput core) (S : Finset (core.Y × HmsgInput core)) : ℝ≥0∞ :=
  match s.cache (hIdx core c.1 c.2) with
  | some y_c =>
      if Fresh3 core s.Q c y_c then
        cind core s (instOf y_c) S *
          Fterm (pLeaf gp) (qInst gp) (σSx core s S ℓ y_c) (uCount s.Prep (instOf y_c)) n (xw gp w) F
      else 0
  | none => 0

/-- Whether the cached digest of `c` has instance `I₀`. -/
noncomputable def instInd (s : FState core) (I₀ : Inst gp) (c : core.Y × HmsgInput core) : ℝ≥0∞ :=
  match s.cache (hIdx core c.1 c.2) with
  | some y_c => if instOf y_c = I₀ then 1 else 0
  | none => 0

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem sum_qInst_instInd (c : core.Y × HmsgInput core) :
    ∑ I₀ : Inst gp, qInst gp * instInd core s I₀ c ≤ qInst gp := by
  unfold instInd
  rcases h : s.cache (hIdx core c.1 c.2) with _ | y_c
  · simp
  · simp only
    rw [Finset.sum_eq_single_of_mem (f := fun I₀ : Inst gp => qInst gp * if instOf y_c = I₀ then (1 : ℝ≥0∞) else 0)
      (instOf y_c) (Finset.mem_univ _) (fun I₀ _ hI₀ => by
        show qInst gp * (if instOf y_c = I₀ then (1 : ℝ≥0∞) else 0) = 0
        rw [ite_eq_right (Ne.symm hI₀), mul_zero])]
    simp

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The weights of an old candidate `c` on subsets containing `(R, M)`. -/
theorem gC_cq_insert {c : core.Y × HmsgInput core} (hc : c ≠ (R, M)) (w : ℝ≥0∞) (n F : ℕ)
    {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S) :
    gC core (cq core s R M y) w n F c (insert (R, M) S) ≤
      instInd core s (instOf y) c * gCx core s w n F (leafVec y) c S := by
  unfold gC gCx instInd
  rw [cq_cache_ne core s R M y hc]
  rcases hc' : s.cache (hIdx core c.1 c.2) with _ | y_c
  · simp
  · simp only
    by_cases hfr : Fresh3 core s.Q c y_c
    · rw [ite_eq_left hfr, ite_eq_left hfr, σS_cq_insert core s R M y y_c hS]
      by_cases hI : instOf y_c = instOf y
      · rw [ite_eq_left hI, one_mul]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        refine (cind_cq_insert core s R M y _ hS).trans (le_of_eq ?_)
        rw [ite_eq_left hI.symm, one_mul]
      · rw [ite_eq_right hI, zero_mul]
        refine le_trans (mul_le_mul_of_nonneg_right (cind_cq_insert core s R M y _ hS) zero_le) ?_
        rw [ite_eq_right (Ne.symm hI), zero_mul, zero_mul]
    · rw [ite_eq_right hfr, ite_eq_right hfr, mul_zero]

/-- The pieces of the bound on a fresh digest with instance `I₀` and leaves `ℓ`. -/
noncomputable def candTx (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (c : core.Y × HmsgInput core) : ℝ≥0∞ :=
  w * powSum w (E.erase c) fun S => instInd core s I₀ c * gCx core s w n F ℓ c S

noncomputable def instAx (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) : ℝ≥0∞ :=
  powSum w E fun S =>
    cind core s I₀ S * Fterm (pLeaf gp) (qInst gp) (σnew core s I₀ S ℓ) (uCount s.Prep I₀) n (xw gp w) F

noncomputable def instAp (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) (I : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) : ℝ≥0∞ :=
  powSum w E fun S =>
    cind core s I S * Fterm (pLeaf gp) (qInst gp) (σISx core s I S ℓ) (uCount s.Prep I) n (xw gp w) F

/-- The bound on the candidate and instance pieces after a fresh digest. -/
noncomputable def newCandBound (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) : ℝ≥0∞ :=
  ∑ c ∈ E, (candT core s E w n F c + candTx core s E w n F I₀ ℓ c) + instAx core s E w n F I₀ ℓ +
    (F : ℝ≥0∞) * (qInst gp * ∑ I, (instA core s E w n F I +
      (if I₀ = I then 1 else 0) * w * instAp core s E w n F I ℓ))

variable {E : Finset (core.Y × HmsgInput core)}

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- An old candidate's term in the new state. -/
theorem candT_cq_le (hE : (R, M) ∉ E) (w : ℝ≥0∞) (n F : ℕ) {c : core.Y × HmsgInput core}
    (hc : c ∈ E) :
    candT core (cq core s R M y) (insert (R, M) E) w n F c ≤
      candT core s E w n F c + candTx core s E w n F (instOf y) (leafVec y) c := by
  have hne : c ≠ (R, M) := fun h => hE (h ▸ hc)
  have hnot : (R, M) ∉ E.erase c := fun h => hE (Finset.mem_of_mem_erase h)
  unfold candT candTx
  rw [Finset.erase_insert_of_ne (Ne.symm hne), powSum_insert hnot]
  refine add_le_add (le_of_eq (powSum_congr fun S hS => ?_)) (mul_le_mul_of_nonneg_left
    (powSum_mono_g fun S hS => ?_) zero_le)
  · exact gC_cq_of_notMem core s R M y hne w n F fun h => hnot (hS h)
  · exact gC_cq_insert core s R M y hne w n F fun h => hnot (hS h)

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The new candidate's term. -/
theorem candT_cq_self_le (hE : (R, M) ∉ E) (w : ℝ≥0∞) (n F : ℕ) :
    candT core (cq core s R M y) (insert (R, M) E) w n F (R, M) ≤
      instAx core s E w n F (instOf y) (leafVec y) := by
  unfold candT instAx
  rw [Finset.erase_insert hE]
  refine powSum_mono_g fun S hS => ?_
  have hS' : (R, M) ∉ S := fun h => hE (hS h)
  unfold gC
  rw [cq_cache_self]
  simp only
  split_ifs
  · rw [cind_cq core s R M y _ hS', σS_cq core s R M y _ hS']
    exact le_of_eq rfl
  · exact zero_le

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- An instance term in the new state. -/
theorem instA_cq_le (hE : (R, M) ∉ E) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    instA core (cq core s R M y) (insert (R, M) E) w n F I ≤
      instA core s E w n F I +
        (if instOf y = I then 1 else 0) * w * instAp core s E w n F I (leafVec y) := by
  unfold instA instAp
  rw [powSum_insert hE]
  refine add_le_add (le_of_eq (powSum_congr fun S hS => ?_)) ?_
  · have hS' : (R, M) ∉ S := fun h => hE (hS h)
    unfold gI
    rw [cind_cq core s R M y I hS', σIS_cq core s R M y I hS']
  · calc w * powSum w E (fun S => gI core (cq core s R M y) w n F I (insert (R, M) S))
        ≤ w * powSum w E (fun S => (if instOf y = I then 1 else 0) *
            (cind core s I S * Fterm (pLeaf gp) (qInst gp) (σISx core s I S (leafVec y))
              (uCount s.Prep I) n (xw gp w) F)) := by
          refine mul_le_mul_of_nonneg_left (powSum_mono_g fun S hS => ?_) zero_le
          have hS' : (R, M) ∉ S := fun h => hE (hS h)
          unfold gI
          rw [σIS_cq_insert core s R M y I hS', ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (cind_cq_insert core s R M y I hS') zero_le
      _ = _ := by rw [powSum_mul_left]; ring

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The pointwise bound after a fresh digest.** -/
theorem newCand_le (hE : (R, M) ∉ E) (w : ℝ≥0∞) (n F : ℕ) :
    candSumT core (cq core s R M y) (insert (R, M) E) w n F +
        (F : ℝ≥0∞) * avgA core (cq core s R M y) (insert (R, M) E) w n F ≤
      newCandBound core s E w n F (instOf y) (leafVec y) := by
  unfold candSumT avgA newCandBound
  rw [Finset.sum_insert hE]
  calc candT core (cq core s R M y) (insert (R, M) E) w n F (R, M) +
        ∑ c ∈ E, candT core (cq core s R M y) (insert (R, M) E) w n F c +
        (F : ℝ≥0∞) * (qInst gp * ∑ I, instA core (cq core s R M y) (insert (R, M) E) w n F I)
      ≤ instAx core s E w n F (instOf y) (leafVec y) +
        ∑ c ∈ E, (candT core s E w n F c + candTx core s E w n F (instOf y) (leafVec y) c) +
        (F : ℝ≥0∞) * (qInst gp * ∑ I, (instA core s E w n F I +
          (if instOf y = I then 1 else 0) * w * instAp core s E w n F I (leafVec y))) :=
        add_le_add (add_le_add (candT_cq_self_le core s R M y hE w n F)
          (Finset.sum_le_sum fun c hc => candT_cq_le core s R M y hE w n F hc))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun I _ => instA_cq_le core s R M y hE w n F I) zero_le) zero_le)
    _ = _ := by ring

/-! ### Averaging over the digest -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_candTx (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) (c : core.Y × HmsgInput core) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        candTx core s E w n F I₀ ℓ c =
      w * (instInd core s I₀ c * powSum w (E.erase c) (gCp core s w n F c)) := by
  unfold candTx
  have h1 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        (w * powSum w (E.erase c) fun S => instInd core s I₀ c * gCx core s w n F ℓ c S) =
      w * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        powSum w (E.erase c) fun S => instInd core s I₀ c * gCx core s w n F ℓ c S) := by
    intro ℓ; ring
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_mul_powSum,
    ← powSum_mul_left w (instInd core s I₀ c) (E.erase c) (gCp core s w n F c)]
  congr 1
  refine powSum_congr fun S _ => ?_
  have h2 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * (instInd core s I₀ c * gCx core s w n F ℓ c S) =
      instInd core s I₀ c * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) * gCx core s w n F ℓ c S) := by
    intro ℓ; ring
  simp_rw [h2]
  rw [← Finset.mul_sum]
  congr 1
  unfold gCx gCp
  rcases hc : s.cache (hIdx core c.1 c.2) with _ | y_c
  · simp
  · simp only
    split_ifs
    · have h3 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
          (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * (cind core s (instOf y_c) S *
            Fterm (pLeaf gp) (qInst gp) (σSx core s S ℓ y_c) (uCount s.Prep (instOf y_c)) n (xw gp w) F) =
          cind core s (instOf y_c) S * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
            Fterm (pLeaf gp) (qInst gp) (σSx core s S ℓ y_c) (uCount s.Prep (instOf y_c)) n (xw gp w) F) := by
        intro ℓ; ring
      simp_rw [h3]
      rw [← Finset.mul_sum, sum_Fterm_σSx]
    · simp

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_instAx (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        instAx core s E w n F I₀ ℓ = instA core s E w n F I₀ := by
  unfold instAx instA
  rw [sum_mul_powSum]
  refine powSum_congr fun S _ => ?_
  unfold gI
  simp_rw [← mul_assoc, mul_comm _ (cind core s I₀ S), mul_assoc]
  rw [← Finset.mul_sum, sum_Fterm_σnew]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_instAp (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        instAp core s E w n F I ℓ = powSum w E (gIp core s w n F I) := by
  unfold instAp
  rw [sum_mul_powSum]
  refine powSum_congr fun S _ => ?_
  unfold gIp
  simp_rw [← mul_assoc, mul_comm _ (cind core s I S), mul_assoc]
  rw [← Finset.mul_sum, sum_Fterm_σISx]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The candidate Pascal step at the level of terms. -/
theorem candT_add_gCp (w : ℝ≥0∞) (n F : ℕ) (c : core.Y × HmsgInput core) :
    candT core s E w n F c + xw gp w * powSum w (E.erase c) (gCp core s w n F c) =
      candT core s E w n (F + 1) c := by
  unfold candT
  rw [← powSum_mul_left, ← powSum_add]
  exact powSum_congr fun S _ => gC_add_gCp core s w n F c S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem instA_add_gIp (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    instA core s E w n F I + xw gp w * powSum w E (gIp core s w n F I) =
      instA core s E w n (F + 1) I := by
  unfold instA
  rw [← powSum_mul_left, ← powSum_add]
  exact powSum_congr fun S _ => gI_add_gIp core s w n F I S

/-- The average of `newCandBound` over the leaves, as a function of the instance. -/
noncomputable def innerB (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) (I₀ : Inst gp) : ℝ≥0∞ :=
  ∑ c ∈ E, (candT core s E w n F c +
      w * (instInd core s I₀ c * powSum w (E.erase c) (gCp core s w n F c))) +
    instA core s E w n F I₀ +
    (F : ℝ≥0∞) * (qInst gp * ∑ I, (instA core s E w n F I +
      (if I₀ = I then 1 else 0) * w * powSum w E (gIp core s w n F I)))

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- Averaging `newCandBound` over the leaves. -/
theorem sum_newCandBound_inner (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newCandBound core s E w n F I₀ ℓ =
      innerB core s E w n F I₀ := by
  have hA : ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ c ∈ E, (candT core s E w n F c + candTx core s E w n F I₀ ℓ c) =
      ∑ c ∈ E, (candT core s E w n F c +
        w * (instInd core s I₀ c * powSum w (E.erase c) (gCp core s w n F c))) := by
    simp only [Finset.mul_sum, mul_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_prod_pLeaf, one_mul, sum_candTx]
  have hC : ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ((F : ℝ≥0∞) * (qInst gp * ∑ I, (instA core s E w n F I +
          (if I₀ = I then 1 else 0) * w * instAp core s E w n F I ℓ))) =
      (F : ℝ≥0∞) * (qInst gp * ∑ I, (instA core s E w n F I +
        (if I₀ = I then 1 else 0) * w * powSum w E (gIp core s w n F I))) := by
    have h1 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
          ((F : ℝ≥0∞) * (qInst gp * ∑ I, (instA core s E w n F I +
            (if I₀ = I then 1 else 0) * w * instAp core s E w n F I ℓ))) =
        (F : ℝ≥0∞) * (qInst gp * ∑ I, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
          (instA core s E w n F I + (if I₀ = I then 1 else 0) * w * instAp core s E w n F I ℓ)) := by
      intro ℓ
      rw [← Finset.mul_sum]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, sum_prod_pLeaf, one_mul]
    congr 1
    simp_rw [mul_left_comm (∏ _j : Fin gp.params.toParams.k, pLeaf gp)]
    rw [← Finset.mul_sum, sum_instAp]
  unfold newCandBound innerB
  simp only [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, sum_instAx, hC]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The pieces at the same parameters are below `innerB`. -/
theorem main_le_innerB (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    candSumT core s E w n F + (F : ℝ≥0∞) * avgA core s E w n F ≤ innerB core s E w n F I₀ := by
  unfold innerB candSumT avgA
  calc ∑ c ∈ E, candT core s E w n F c + (F : ℝ≥0∞) * (qInst gp * ∑ I, instA core s E w n F I)
      ≤ ∑ c ∈ E, (candT core s E w n F c +
          w * (instInd core s I₀ c * powSum w (E.erase c) (gCp core s w n F c))) +
        (F : ℝ≥0∞) * (qInst gp * ∑ I, (instA core s E w n F I +
          (if I₀ = I then 1 else 0) * w * powSum w E (gIp core s w n F I))) := by
        gcongr with c _ I _
        · exact le_self_add
        · exact le_self_add
    _ ≤ _ := by
        rw [add_right_comm]
        exact le_add_right le_rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- **Averaging `innerB` over a uniform instance gives the pieces at `F + 1`.** -/
theorem sum_qInst_innerB (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I₀ : Inst gp, qInst gp * innerB core s E w n F I₀ ≤
      candSumT core s E w n (F + 1) + ((F : ℝ≥0∞) + 1) * avgA core s E w n (F + 1) := by
  unfold innerB
  simp only [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ I₀ : Inst gp, qInst gp * ∑ c ∈ E, (candT core s E w n F c +
      w * (instInd core s I₀ c * powSum w (E.erase c) (gCp core s w n F c))) ≤
      candSumT core s E w n (F + 1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold candSumT
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← candT_add_gCp core s w n F c]
    have : ∀ I₀ : Inst gp, qInst gp * (candT core s E w n F c +
        w * (instInd core s I₀ c * powSum w (E.erase c) (gCp core s w n F c))) =
        qInst gp * candT core s E w n F c +
          (qInst gp * instInd core s I₀ c) * (w * powSum w (E.erase c) (gCp core s w n F c)) := by
      intro I₀; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_qInst, one_mul, ← Finset.sum_mul]
    refine add_le_add le_rfl ?_
    rw [xw, mul_assoc]
    exact mul_le_mul_of_nonneg_right (sum_qInst_instInd core s c) zero_le
  have h2 : ∑ I₀ : Inst gp, qInst gp * instA core s E w n F I₀ ≤ avgA core s E w n (F + 1) := by
    unfold avgA
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun I₀ _ => mul_le_mul_of_nonneg_left
      (instA_mono core s E le_rfl le_rfl (Nat.le_succ F) I₀) zero_le
  have h3 : ∑ I₀ : Inst gp, qInst gp * ((F : ℝ≥0∞) * (qInst gp * ∑ I, (instA core s E w n F I +
      (if I₀ = I then 1 else 0) * w * powSum w E (gIp core s w n F I)))) =
      (F : ℝ≥0∞) * avgA core s E w n (F + 1) := by
    have hin : ∀ I₀ : Inst gp, (F : ℝ≥0∞) * (qInst gp * ∑ I, (instA core s E w n F I +
        (if I₀ = I then 1 else 0) * w * powSum w E (gIp core s w n F I))) =
        (F : ℝ≥0∞) * (qInst gp * ∑ I, instA core s E w n F I) +
          (F : ℝ≥0∞) * (qInst gp * (w * powSum w E (gIp core s w n F I₀))) := by
      intro I₀
      rw [Finset.sum_add_distrib, mul_add, mul_add]
      congr 2
      simp_rw [mul_assoc, boole_mul]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    simp_rw [hin, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_qInst, one_mul]
    have : ∀ I₀ : Inst gp, qInst gp * ((F : ℝ≥0∞) * (qInst gp * (w * powSum w E (gIp core s w n F I₀)))) =
        (F : ℝ≥0∞) * (qInst gp * (xw gp w * powSum w E (gIp core s w n F I₀))) := by
      intro I₀; rw [xw]; ring
    simp_rw [this]
    unfold avgA
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun I _ => instA_add_gIp core s w n F I
  calc _ ≤ candSumT core s E w n (F + 1) + avgA core s E w n (F + 1) +
        (F : ℝ≥0∞) * avgA core s E w n (F + 1) := add_le_add (add_le_add h1 h2) h3.le
    _ = _ := by ring

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- **Averaging the bound over a uniform digest gives the pieces at `F + 1`.** -/
theorem sum_newCandBound (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I₀ : Inst gp, ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newCandBound core s E w n F I₀ ℓ ≤
      candSumT core s E w n (F + 1) + ((F : ℝ≥0∞) + 1) * avgA core s E w n (F + 1) := by
  have hinner : ∀ I₀ : Inst gp,
      ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newCandBound core s E w n F I₀ ℓ =
      qInst gp * innerB core s E w n F I₀ := by
    intro I₀
    have hm : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newCandBound core s E w n F I₀ ℓ =
        qInst gp * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newCandBound core s E w n F I₀ ℓ) :=
      fun ℓ => mul_assoc _ _ _
    simp_rw [hm]
    rw [← Finset.mul_sum, sum_newCandBound_inner]
  simp_rw [hinner]
  exact sum_qInst_innerB core s w n F

end fresh

/-! ### The `H_msg` step -/

omit [Fintype core.Y] [Fintype core.W] in
/-- **`H_msg` queries.** -/
theorem step_hmsg (R : core.Y) (M : HmsgInput core) (b : Budget) (s : FState core) :
    expect ((KF core (.inl (.inr (hIdx core R M)))).run s) (fun z => Φ core b z.2) ≤
      Φ core (b + cost core (.inl (.inr (hIdx core R M)))) s := by
  rw [cost_hmsg]
  simp only [KF]
  have hmono : b ≤ b + (1, 0, 0, 0) := by obtain ⟨b1, b2, b3, b4⟩ := b; simp [Prod.le_def]
  by_cases hf : s.flag = true
  · refine (expect_le_of_le fun z hz => ?_).trans (Φ_flag core _ hf).ge
    have hz' := roStep_flag core (hIdx core R M) s z hz
    exact Φ_le_one_of_flag core b (hz'.trans hf)
  · have hf' : s.flag = false := by simpa using hf
    rw [roStep_run]
    rcases h : s.cache (hIdx core R M) with _ | y
    · simp only [expect_bind, expect_pure, uniform_range_hIdx]
      by_cases hfin : (hmsgSet core s.cache).Finite
      · have hfin' : ∀ y : Dig gp, (hmsgSet core (s.cache.cacheQuery (hIdx core R M) y)).Finite :=
          fun y => (finite_cacheQuery_hmsg core R M y).2 hfin
        have hE : (R, M) ∉ hfin.toFinset := by
          rw [mem_toFinset_hmsgSet, h]; simp
        set E := hfin.toFinset
        have hΦ : ∀ y : Dig gp, Φ core b (cq core s R M y) ≤
            newCandBound core s E (wgt core b) (nDraws gp b) (Fcnt gp b) (instOf y) (leafVec y) +
              (b.target : ℝ≥0∞) * (seeds core s.cache + b.grind + b.target) / cardW core := by
          intro y
          rw [Φ_of_finite core b (s := cq core s R M y) hf' (hfin' y),
            toFinset_cacheQuery_hmsg core hfin (hfin' y)]
          unfold ΦE
          rw [seeds_cacheQuery_of_notGrind core _ (t := hIdx core R M) y (notGrind_hIdx core R M)]
          exact add_le_add (newCand_le core s R M y hE _ _ _) le_rfl
        refine (expect_mono fun y _ => hΦ y).trans ?_
        rw [expect_add, expect_uniform, sum_uniform_digest]
        refine (add_le_add (sum_newCandBound core s _ _ _) (expect_const_le _ _)).trans ?_
        rw [Φ_of_finite core _ hf' hfin, wgt_add_hmsg, nDraws_add_hmsg, Fcnt_add_hmsg]
        unfold ΦE
        obtain ⟨b1, b2, b3, b4⟩ := b
        simp only [Budget.grind, Budget.target, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
        exact le_rfl
      · have : ∀ y : Dig gp, Φ core b (cq core s R M y) = 1 := fun y =>
          Φ_of_infinite core b (s := cq core s R M y)
            (fun h' => hfin ((finite_cacheQuery_hmsg core R M y).1 h'))
        simp_rw [this]
        rw [Φ_of_infinite core _ hfin]
        exact expect_const_le _ _
    · simp only [expect_pure]
      exact Φ_mono core _ _ _ hmono

end SphincsG.ITSR.ITSRGRC.Proof
