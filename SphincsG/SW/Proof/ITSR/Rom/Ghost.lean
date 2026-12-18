import SphincsG.SW.Proof.ITSR.Rom.Potential

/-!
# Per-candidate step lemmas

The hardware proof bounds the candidate sum and the instance terms of a hardware state as a
whole (`HW/Proof/ITSR/Rom/Fresh.lean`, `Target.lean`). A ghost's own term is the hardware term
of *one* candidate at a derived state, so this file isolates the per-candidate versions of those
bounds, for an arbitrary hardware state `s`:

* `sum_pLeaf_candTx`, `sum_qInst_ghostB_le`: a fresh digest, averaged over its leaves and its
  instance, turns a candidate's term at `F` future candidates into its term at `F + 1` (the
  Pascal step `candT_add_gCp` of the hardware proof);
* `sum_candT_gCh`: a hit on the candidate's instance with the slot refilled is a martingale step
  for the candidate's term (`sum_gCh`);
* `candT_set_le`, `sum_qInst_instA_set`: a refill alone costs one presence draw;
* `candT_hl_le`, `instA_hl_le`: a landing on a cached pair increases a candidate's term by at
  most the `S ∋ c'` part of its subset sum (`Dc`, the per-candidate part of the hardware `D`),
  and `landing_main_ghost_le` is the hardware `landing_hit_le` with the recorded candidate's own
  term kept (it becomes a ghost);
* `ghost_binomial`: the binomial inequality for one candidate's term (`powSum_add_le`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.SW.Proof.ITSR

open SphincsG SphincsG.SW SphincsG.SW.Proof SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Linearity helpers -/

omit [SampleableType (Bytes gp.params.m)] in
theorem sum_pLeaf_sum_qInst (X : (Fin gp.params.toParams.k → LeafIdx gp) → Inst gp → ℝ≥0∞) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * X ℓ I' =
      ∑ I' : Inst gp, qInst gp * ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * X ℓ I' := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [SampleableType (Bytes gp.params.m)] in
theorem sum_pLeaf_const (x : ℝ≥0∞) :
    ∑ _ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * x = x := by
  rw [← Finset.sum_mul, sum_prod_pLeaf, one_mul]

omit [SampleableType (Bytes gp.params.m)] in
theorem sum_qInst_const (x : ℝ≥0∞) : ∑ _I : Inst gp, qInst gp * x = x := by
  rw [← Finset.sum_mul, sum_qInst, one_mul]

/-! ### A fresh digest, per candidate -/

/-- A candidate's term plus its Pascal increment from a fresh digest of instance `I₀` (the
summand of the hardware `innerB`). -/
noncomputable def ghostB (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) (I₀ : Inst gp) (c : core.Y × HmsgInput core) : ℝ≥0∞ :=
  candT core s E w n F c + w * (instInd core s I₀ c * powSum w (E.erase c) (gCp core s w n F c))

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Averaging the fresh-digest bound of one candidate over the digest's leaves. -/
theorem sum_pLeaf_candTx (s : FState core) {E : Finset (core.Y × HmsgInput core)} (w : ℝ≥0∞)
    (n F : ℕ) (I₀ : Inst gp) (c : core.Y × HmsgInput core) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        (candT core s E w n F c + candTx core s E w n F I₀ ℓ c) = ghostB core s E w n F I₀ c := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, sum_pLeaf_const, sum_candTx]
  rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Averaging over the digest's instance gives the term at `F + 1`. -/
theorem sum_qInst_ghostB_le (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) (c : core.Y × HmsgInput core) :
    ∑ I₀ : Inst gp, qInst gp * ghostB core s E w n F I₀ c ≤ candT core s E w n (F + 1) c := by
  unfold ghostB
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, sum_qInst_const]
  have h : ∀ I₀ : Inst gp, qInst gp * (w * (instInd core s I₀ c *
      powSum w (E.erase c) (gCp core s w n F c))) =
      (qInst gp * instInd core s I₀ c) * (w * powSum w (E.erase c) (gCp core s w n F c)) := by
    intro I₀; ring
  simp_rw [h]
  rw [← Finset.sum_mul, ← candT_add_gCp core s w n F c]
  refine add_le_add le_rfl ?_
  rw [xw, mul_assoc]
  exact mul_le_mul_of_nonneg_right (sum_qInst_instInd core s c) zero_le

/-! ### A hit, per candidate -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The hit is a martingale step for one candidate's term. -/
theorem sum_candT_gCh (s : FState core) (i : Fin gp.params.B) (I₀ : Inst gp) (hi : s.Prep[i] = I₀)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (c : core.Y × HmsgInput core) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * powSum w (E.erase c) (gCh core s i I' w n F I₀ ℓ c) =
      candT core s E w (n + 1) F c := by
  unfold candT
  rw [sum_mul_sum_mul_powSum]
  exact powSum_congr fun S _ => sum_gCh core s i I₀ hi w n F c S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A refill alone costs one presence draw (candidate terms). -/
theorem candT_set_le (s : FState core) (i : Fin gp.params.B) (E : Finset (core.Y × HmsgInput core))
    (w : ℝ≥0∞) (n F : ℕ) (c : core.Y × HmsgInput core) :
    ∑ I' : Inst gp, qInst gp * candT core { s with Prep := s.Prep.set i I' } E w n F c ≤
      candT core s E w (n + 1) F c := by
  unfold candT
  rw [sum_mul_powSum]
  exact powSum_mono_g fun S _ => sum_qInst_gC_set core s i w n F c S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A refill alone costs one presence draw (instance terms). -/
theorem sum_qInst_instA_set (s : FState core) (i : Fin gp.params.B)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    ∑ I' : Inst gp, qInst gp * instA core { s with Prep := s.Prep.set i I' } E w n F I₀ ≤
      instA core s E w (n + 1) F I₀ := by
  unfold instA
  rw [sum_mul_powSum]
  exact powSum_mono_g fun S _ => sum_qInst_gI_set core s i w n F I₀ S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The new ghost of a fresh hit, averaged over the leaves and the refill. -/
theorem sum_instAx_set_le (s : FState core) (i : Fin gp.params.B)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * instAx core { s with Prep := s.Prep.set i I' } E w n F I₀ ℓ ≤
      instA core s E w (n + 1) F I₀ := by
  rw [sum_pLeaf_sum_qInst]
  simp_rw [sum_instAx]
  exact sum_qInst_instA_set core s i E w n F I₀

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The slack of `main_le_innerB` pays one instance term. -/
theorem main_add_instA_le_innerB (s : FState core) (E : Finset (core.Y × HmsgInput core))
    (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    mainE core s E w n F + instA core s E w n F I₀ ≤ innerB core s E w n F I₀ := by
  unfold mainE innerB candSumT avgA
  calc ∑ c ∈ E, candT core s E w n F c + (F : ℝ≥0∞) * (qInst gp * ∑ I, instA core s E w n F I) +
        instA core s E w n F I₀
      ≤ ∑ c ∈ E, (candT core s E w n F c +
            w * (instInd core s I₀ c * powSum w (E.erase c) (gCp core s w n F c))) +
          (F : ℝ≥0∞) * (qInst gp * ∑ I, (instA core s E w n F I +
            (if I₀ = I then 1 else 0) * w * powSum w E (gIp core s w n F I))) +
          instA core s E w n F I₀ := by
        gcongr with c _ I _
        · exact le_self_add
        · exact le_self_add
    _ = _ := by ring

/-! ### A landing, per candidate -/

/-- The per-candidate landing increase: the `S ∋ c'` part of the subset sum of `c` (zero for the
landing pair itself). -/
noncomputable def Dc (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) (c' c : core.Y × HmsgInput core) : ℝ≥0∞ :=
  if c = c' then 0 else
    powSum w ((E.erase c).erase c') (fun S => gC core s w n F c (insert c' S))

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem sum_Dc_eq (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ)
    (c : core.Y × HmsgInput core) :
    ∑ c' ∈ E, Dc core s E w n F c' c =
      ∑ c' ∈ E.erase c, powSum w ((E.erase c).erase c') (fun S => gC core s w n F c (insert c' S)) := by
  unfold Dc
  by_cases hcE : c ∈ E
  · rw [← Finset.add_sum_erase _ _ hcE, ite_eq_left rfl, zero_add]
    exact Finset.sum_congr rfl fun c' hc' => ite_eq_right (Finset.ne_of_mem_erase hc').symm
  · rw [Finset.erase_eq_of_notMem hcE]
    exact Finset.sum_congr rfl fun c' hc' => ite_eq_right fun h => hcE (by rw [h]; exact hc')

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The binomial inequality for one candidate's term.** -/
theorem ghost_binomial (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w ε : ℝ≥0∞)
    (n F : ℕ) (c : core.Y × HmsgInput core) :
    candT core s E w n F c + ε * ∑ c' ∈ E, Dc core s E w n F c' c ≤ candT core s E (w + ε) n F c := by
  rw [sum_Dc_eq]
  unfold candT
  exact (powSum_add_le w ε (E.erase c) (gC core s w n F c)).trans
    (powSum_mono_g fun S _ => gC_mono core s le_self_add le_rfl le_rfl c S)

section landing

variable (s : FState core) (R : core.Y) (M : HmsgInput core) (y' : Dig gp) (i : Fin gp.params.B)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Re-recording a recorded triple: the weights are those of the refilled state. -/
theorem gC_hl_of_notFresh (hc' : s.cache (hIdx core R M) = some y')
    (hnf : ¬ Fresh3 core s.Q (R, M) y') (I' : Inst gp) (w : ℝ≥0∞) (n F : ℕ)
    (c : core.Y × HmsgInput core) (S : Finset (core.Y × HmsgInput core)) :
    gC core (hl core s R M y' i I') w n F c S = gC core (sp core s i I') w n F c S := by
  have hmemQ : (R, M, y') ∈ s.Q := by
    unfold Fresh3 at hnf; simpa using hnf
  have hnc : ∀ I, ¬ Cand core s I (R, M) := by
    rintro I ⟨y, hy, hfr, -⟩
    rw [hc'] at hy
    obtain rfl := Option.some_injective _ hy
    exact hnf hfr
  have hcind : ∀ I S, cind core (hl core s R M y' i I') I S = cind core s I S := by
    intro I S
    refine cind_congr core I S fun c _ => ?_
    by_cases hc : c = (R, M)
    · rw [hc]
      exact ⟨fun h => absurd h (not_cand_hl_self core s R M y' i I' hc' I), fun h => absurd h (hnc I)⟩
    · exact cand_hl_ne core s R M y' i I' I hc
  have hsel : ∀ I S j, selT core (hl core s R M y' i I') I S j = selT core s I S j := by
    intro I S j
    exact selT_append_of_mem core s _ R M y' hmemQ I S j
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

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gI_hl_of_notFresh (hc' : s.cache (hIdx core R M) = some y')
    (hnf : ¬ Fresh3 core s.Q (R, M) y') (I' : Inst gp) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) :
    gI core (hl core s R M y' i I') w n F I S = gI core (sp core s i I') w n F I S := by
  have hmemQ : (R, M, y') ∈ s.Q := by
    unfold Fresh3 at hnf; simpa using hnf
  have hnc : ∀ I, ¬ Cand core s I (R, M) := by
    rintro I ⟨y, hy, hfr, -⟩
    rw [hc'] at hy
    obtain rfl := Option.some_injective _ hy
    exact hnf hfr
  have hcind : cind core (hl core s R M y' i I') I S = cind core s I S := by
    refine cind_congr core I S fun c _ => ?_
    by_cases hc : c = (R, M)
    · rw [hc]
      exact ⟨fun h => absurd h (not_cand_hl_self core s R M y' i I' hc' I), fun h => absurd h (hnc I)⟩
    · exact cand_hl_ne core s R M y' i I' I hc
  rw [gI_set]
  unfold gI
  simp only
  have hσ : σIS core (hl core s R M y' i I') I S = σIS core s I S := by
    funext j; unfold σIS; rw [selT_append_of_mem core s _ R M y' hmemQ I S j]
  rw [hcind, hσ]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **A landing, for one other candidate**, averaged over the refill. -/
theorem candT_hl_le (hc' : s.cache (hIdx core R M) = some y') {E : Finset (core.Y × HmsgInput core)}
    (hE : (R, M) ∈ E) (w : ℝ≥0∞) (n F : ℕ) {c : core.Y × HmsgInput core} (hc : c ≠ (R, M)) :
    ∑ I' : Inst gp, qInst gp * candT core (hl core s R M y' i I') E w n F c ≤
      candT core s E w (n + 1) F c + Dc core s E w (n + 1) F (R, M) c := by
  unfold Dc
  rw [ite_eq_right hc]
  by_cases hfr : Fresh3 core s.Q (R, M) y'
  · rcases hcc : s.cache (hIdx core c.1 c.2) with _ | y_c
    · have : ∀ I', candT core (hl core s R M y' i I') E w n F c = 0 := fun I' =>
        candT_of_none core _ E w n F c hcc
      simp only [this, mul_zero, Finset.sum_const_zero]
      exact zero_le
    · by_cases hI : instOf y_c = instOf y'
      · refine le_add_left ?_
        unfold candT
        have hmem : (R, M) ∈ E.erase c := Finset.mem_erase.2 ⟨Ne.symm hc, hE⟩
        have heq : ∀ I', powSum w (E.erase c) (gC core (hl core s R M y' i I') w n F c) =
            powSum w ((E.erase c).erase (R, M))
              (fun S => gC core (sp core s i I') w n F c (insert (R, M) S)) := by
          intro I'
          rw [powSum_congr fun S _ => gC_hl_same core s R M y' i I' hc' hfr hc hcc hI w n F S]
          conv_lhs => rw [← Finset.insert_erase hmem]
          exact powSum_insert_indicator (Finset.notMem_erase _ _) w _
        simp_rw [heq]
        rw [sum_mul_powSum]
        exact powSum_mono_g fun S _ => sum_qInst_gC_set core s i w n F c (insert (R, M) S)
      · refine le_add_right ?_
        unfold candT
        refine le_trans (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
          (powSum_mono_g fun S _ => gC_hl_other core s R M y' i I' hc' hc hcc hI w n F S) zero_le) ?_
        rw [sum_mul_powSum]
        exact powSum_mono_g fun S _ => sum_qInst_gC_set core s i w n F c S
  · refine le_add_right ?_
    unfold candT
    simp_rw [powSum_congr fun S _ => gC_hl_of_notFresh core s R M y' i hc' hfr _ w n F c S]
    rw [sum_mul_powSum]
    exact powSum_mono_g fun S _ => sum_qInst_gC_set core s i w n F c S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A landing, for one instance term, averaged over the refill. -/
theorem instA_hl_le (hc' : s.cache (hIdx core R M) = some y') {E : Finset (core.Y × HmsgInput core)}
    (hE : (R, M) ∈ E) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    ∑ I' : Inst gp, qInst gp * instA core (hl core s R M y' i I') E w n F I ≤
      instA core s E w (n + 1) F I +
        powSum w (E.erase (R, M)) (fun S => gI core s w (n + 1) F I (insert (R, M) S)) := by
  by_cases hfr : Fresh3 core s.Q (R, M) y'
  · by_cases hI : I = instOf y'
    · subst hI
      refine le_add_left ?_
      unfold instA
      have heq : ∀ I', powSum w E (gI core (hl core s R M y' i I') w n F (instOf y')) =
          powSum w (E.erase (R, M))
            (fun S => gI core (sp core s i I') w n F (instOf y') (insert (R, M) S)) := by
        intro I'
        rw [powSum_congr fun S _ => gI_hl_same core s R M y' i I' hc' hfr w n F S]
        conv_lhs => rw [← Finset.insert_erase hE]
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
  · refine le_add_right ?_
    unfold instA
    simp_rw [powSum_congr fun S _ => gI_hl_of_notFresh core s R M y' i hc' hfr _ w n F I S]
    rw [sum_mul_powSum]
    exact powSum_mono_g fun S _ => sum_qInst_gI_set core s i w n F I S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A landing, for the future-candidate reserve, averaged over the refill. -/
theorem avgA_hl_le (hc' : s.cache (hIdx core R M) = some y') {E : Finset (core.Y × HmsgInput core)}
    (hE : (R, M) ∈ E) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * ((F : ℝ≥0∞) * avgA core (hl core s R M y' i I') E w n F) ≤
      (F : ℝ≥0∞) * avgA core s E w (n + 1) F +
        (F : ℝ≥0∞) * (qInst gp * ∑ I, powSum w (E.erase (R, M))
          (fun S => gI core s w (n + 1) F I (insert (R, M) S))) := by
  unfold avgA
  have hpull : ∑ I' : Inst gp, qInst gp * ((F : ℝ≥0∞) * (qInst gp *
      ∑ I, instA core (hl core s R M y' i I') E w n F I)) =
      (F : ℝ≥0∞) * (qInst gp * ∑ I, ∑ I' : Inst gp, qInst gp * instA core (hl core s R M y' i I') E w n F I) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => by ring
  rw [hpull, ← mul_add, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_)
    zero_le) zero_le
  exact instA_hl_le core s R M y' i hc' hE w n F I

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **A landing on a candidate**, keeping the recorded candidate's own term (it becomes a
ghost): the hardware `landing_hit_le` with the slack of the recorded candidate used. -/
theorem landing_main_ghost_le (hc' : s.cache (hIdx core R M) = some y')
    {E : Finset (core.Y × HmsgInput core)} (hE : (R, M) ∈ E) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * (mainE core (hl core s R M y' i I') E w n F +
        candT core (sp core s i I') E w n F (R, M)) ≤
      mainE core s E w (n + 1) F + D core s E w (n + 1) F (R, M) := by
  have hself : ∀ I', candT core (hl core s R M y' i I') E w n F (R, M) = 0 := by
    intro I'
    unfold candT
    rw [powSum_congr fun S _ => gC_hl_self core s R M y' i I' hc' w n F S, powSum_zero_fun]
  have hsplit : ∀ (s₀ : FState core) (n₀ : ℕ), candSumT core s₀ E w n₀ F =
      ∑ c ∈ E.erase (R, M), candT core s₀ E w n₀ F c + candT core s₀ E w n₀ F (R, M) := by
    intro s₀ n₀
    unfold candSumT
    rw [← Finset.add_sum_erase _ _ hE, add_comm]
  unfold mainE D
  simp_rw [hsplit, hself, add_zero]
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ I' : Inst gp, qInst gp * ∑ c ∈ E.erase (R, M),
      candT core (hl core s R M y' i I') E w n F c ≤
      ∑ c ∈ E.erase (R, M), candT core s E w (n + 1) F c +
        ∑ c ∈ E.erase (R, M), powSum w ((E.erase c).erase (R, M))
          (fun S => gC core s w (n + 1) F c (insert (R, M) S)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hc => ?_
    have hne : c ≠ (R, M) := Finset.ne_of_mem_erase hc
    have := candT_hl_le core s R M y' i hc' hE w n F hne
    unfold Dc at this
    rwa [ite_eq_right hne] at this
  have h2 := avgA_hl_le core s R M y' i hc' hE w n F
  have h3 := candT_set_le core s i E w n F (R, M)
  calc _ ≤ _ := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

end landing

/-! ### Landings summed over the randomizer -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The landing increases, summed over the randomizer, are at most their sum over the entries. -/
theorem sum_landing_le [Fintype core.Y] (c : Cache core) (M : HmsgInput core)
    (E : Finset (core.Y × HmsgInput core)) (hE : ∀ R, (c (hIdx core R M)).isSome → (R, M) ∈ E)
    (D' : core.Y × HmsgInput core → ℝ≥0∞) :
    ∑ R : core.Y, (if (c (hIdx core R M)).isSome then D' (R, M) else 0) ≤ ∑ c' ∈ E, D' c' := by
  rw [← Finset.sum_filter]
  have hinj : ∀ x ∈ Finset.univ.filter (fun R : core.Y => (c (hIdx core R M)).isSome),
      ∀ y ∈ Finset.univ.filter (fun R : core.Y => (c (hIdx core R M)).isSome),
        (fun R : core.Y => (R, M)) x = (fun R : core.Y => (R, M)) y → x = y := by
    intro x _ y _ h
    exact (Prod.mk.inj h).1
  rw [← Finset.sum_image (f := D') hinj]
  refine Finset.sum_le_sum_of_subset fun c hc => ?_
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hc
  exact hE R (Finset.mem_filter.1 hR).2

end SphincsG.SW.Proof.ITSR
