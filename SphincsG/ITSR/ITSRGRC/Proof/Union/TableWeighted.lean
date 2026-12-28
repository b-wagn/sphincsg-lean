import SphincsG.ITSR.ITSRGRC.Proof.Union.TableHit

/-!
# Weighted candidate sums

The potential of the hidden-key game weights the candidate term of an entry by `1` for a visible
entry and by the exposure weight for a hidden point. This file restates the table lemmas for a
weighted sum `wsum ω T E w n F = Σ_{e ∈ E} ω e · candTT T E w n F e` with an arbitrary weight
function `ω`: a fresh entry (`sum_newBoundW`), the refill (`sum_qInst_wsum_setPrep`), a fresh hit
(`sum_wsum_hsT`), a landing hit and a re-recording (`sum_qInst_wsum_hlT_le`,
`sum_qInst_wsum_hlT_rerecord_le`), and the binomial absorption of the landing increases
(`wsum_add_DW_le`). The instance pieces are unweighted and collected here as well.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-- The weighted sum of candidate terms. -/
noncomputable def wsum (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (E : Finset (Ent gp core))
    (w : ℝ≥0∞) (n F : ℕ) : ℝ≥0∞ :=
  ∑ e ∈ E, ω e * candTT T E w n F e

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem wsum_mono (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (E : Finset (Ent gp core))
    {w w' : ℝ≥0∞} (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') :
    wsum ω T E w n F ≤ wsum ω T E w' n' F' :=
  Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (candTT_mono T E hw hn hF e) zero_le

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem wsum_mono_ω {ω ω' : Ent gp core → ℝ≥0∞} (h : ∀ e, ω e ≤ ω' e) (T : Table gp core)
    (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) :
    wsum ω T E w n F ≤ wsum ω' T E w n F :=
  Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (h e) zero_le

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem wsum_congr {ω : Ent gp core → ℝ≥0∞} {T T' : Table gp core} (hP : T'.Prep = T.Prep)
    (hQ : T'.Q = T.Q) (hc : ∀ e, T'.dig e = T.dig e) (hr : ∀ e y, T'.Fresh e y ↔ T.Fresh e y)
    (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) :
    wsum ω T' E w n F = wsum ω T E w n F :=
  Finset.sum_congr rfl fun e _ => by rw [candTT_congr hP hQ hc hr E w n F e]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- A present, fresh, covered entry of weight at least `1` gives a weighted sum at least `1`. -/
theorem one_le_wsum (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (E : Finset (Ent gp core))
    (w : ℝ≥0∞) (n F : ℕ) (e : Ent gp core) (he : e ∈ E) (hω : 1 ≤ ω e) (y : Dig gp)
    (hc : T.dig e = some y) (hfresh : T.Fresh e y)
    (hcov : ITSRGRC.Covered (hmsgProblem core) T.Q y) :
    1 ≤ wsum ω T E w n F := by
  unfold wsum
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) he)
  calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul _).symm
    _ ≤ ω e * candTT T E w n F e :=
        mul_le_mul' hω (one_le_candTT T E w n F e y hc hfresh hcov)

theorem mul_add_add (a b c d : ℝ≥0∞) : a * (b + c + d) = a * b + a * c + a * d := by ring

/-! ### A fresh entry -/

section fresh

variable (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (e : Ent gp core) (y : Dig gp)
  {E : Finset (Ent gp core)}

/-- The weighted bound after a fresh entry, pointwise in the digest's instance and leaves. -/
noncomputable def newBoundW (G : ℝ≥0∞) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ)
    (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) : ℝ≥0∞ :=
  ∑ c ∈ E, ω c * (candTT T E w n F c + candTxT T E w n F I₀ ℓ c) +
    ω e * instAxT T E w n F I₀ ℓ +
    G * (qInst gp * ∑ I, (instAT T E w n F I +
      (if I₀ = I then 1 else 0) * w * instApT T E w n F I ℓ))

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The pointwise weighted bound after a fresh entry.** -/
theorem wsum_add_le (hE : e ∉ E) (G : ℝ≥0∞) (w : ℝ≥0∞) (n F : ℕ) :
    wsum ω (T.add e y) (insert e E) w n F + G * avgAT (T.add e y) (insert e E) w n F ≤
      newBoundW ω T e G E w n F (instOf y) (leafVec y) := by
  unfold wsum avgAT newBoundW
  rw [Finset.sum_insert hE, add_comm (ω e * candTT (T.add e y) (insert e E) w n F e)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left (candTT_add_le T e y hE w n F hc) zero_le
  · exact mul_le_mul_of_nonneg_left (candTT_add_self_le T e y hE w n F) zero_le
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun I _ => instAT_add_le T e y hE w n F I) zero_le) zero_le

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- The average over the leaves of the weighted bound, as a function of the instance. -/
theorem sum_newBoundW_inner (G : ℝ≥0∞) (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newBoundW ω T e G E w n F I₀ ℓ =
      ∑ c ∈ E, ω c * (candTT T E w n F c +
          w * (instIndT T I₀ c * powSum w (E.erase c) (gCpT T w n F c))) +
        ω e * instAT T E w n F I₀ +
        G * (qInst gp * ∑ I, (instAT T E w n F I +
          (if I₀ = I then 1 else 0) * w * powSum w E (gIpT T w n F I))) := by
  have hA : ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ c ∈ E, ω c * (candTT T E w n F c + candTxT T E w n F I₀ ℓ c) =
      ∑ c ∈ E, ω c * (candTT T E w n F c +
        w * (instIndT T I₀ c * powSum w (E.erase c) (gCpT T w n F c))) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
          (ω c * (candTT T E w n F c + candTxT T E w n F I₀ ℓ c)) =
        ω c * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) * candTT T E w n F c +
          (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * candTxT T E w n F I₀ ℓ c) := by
      intro ℓ; ring
    simp_rw [this]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prod_pLeaf, one_mul,
      sum_candTxT]
  have hB : ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * (ω e * instAxT T E w n F I₀ ℓ) =
      ω e * instAT T E w n F I₀ := by
    simp_rw [mul_left_comm (∏ _j : Fin gp.params.toParams.k, pLeaf gp) (ω e)]
    rw [← Finset.mul_sum, sum_instAxT]
  have hC : ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        (G * (qInst gp * ∑ I, (instAT T E w n F I +
          (if I₀ = I then 1 else 0) * w * instApT T E w n F I ℓ))) =
      G * (qInst gp * ∑ I, (instAT T E w n F I +
        (if I₀ = I then 1 else 0) * w * powSum w E (gIpT T w n F I))) := by
    have h1 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
          (G * (qInst gp * ∑ I, (instAT T E w n F I +
            (if I₀ = I then 1 else 0) * w * instApT T E w n F I ℓ))) =
        G * (qInst gp * ∑ I, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
          (instAT T E w n F I + (if I₀ = I then 1 else 0) * w * instApT T E w n F I ℓ)) := by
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
    rw [← Finset.mul_sum, sum_instApT]
  unfold newBoundW
  simp_rw [mul_add_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB, hC]

/-- The average over the leaves of the weighted bound, as a function of the instance. -/
noncomputable def innerW (G : ℝ≥0∞) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    ℝ≥0∞ :=
  ∑ c ∈ E, ω c * (candTT T E w n F c +
      w * (instIndT T I₀ c * powSum w (E.erase c) (gCpT T w n F c))) +
    ω e * instAT T E w n F I₀ +
    G * (qInst gp * ∑ I, (instAT T E w n F I +
      (if I₀ = I then 1 else 0) * w * powSum w E (gIpT T w n F I)))

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_newBoundW_eq_innerW (G : ℝ≥0∞) (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newBoundW ω T e G E w n F I₀ ℓ =
      innerW ω T e G E w n F I₀ :=
  sum_newBoundW_inner ω T e G w n F I₀

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The pieces at the same parameters are below `innerW`. -/
theorem pieces_le_innerW (G : ℝ≥0∞) (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    wsum ω T E w n F + G * avgAT T E w n F ≤ innerW ω T e G E w n F I₀ := by
  unfold innerW wsum avgAT
  calc ∑ c ∈ E, ω c * candTT T E w n F c + G * (qInst gp * ∑ I, instAT T E w n F I)
      ≤ ∑ c ∈ E, ω c * (candTT T E w n F c +
          w * (instIndT T I₀ c * powSum w (E.erase c) (gCpT T w n F c))) +
        G * (qInst gp * ∑ I, (instAT T E w n F I +
          (if I₀ = I then 1 else 0) * w * powSum w E (gIpT T w n F I))) := by
        gcongr with c _ I _
        · exact le_self_add
        · exact le_self_add
    _ ≤ _ := by
        rw [add_right_comm]
        exact le_add_right le_rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- **Averaging `innerW` over a uniform instance.** -/
theorem sum_qInst_innerW (G : ℝ≥0∞) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I₀ : Inst gp, qInst gp * innerW ω T e G E w n F I₀ ≤
      wsum ω T E w n (F + 1) + ω e * avgAT T E w n F + G * avgAT T E w n (F + 1) := by
  unfold innerW
  simp_rw [mul_add_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · unfold wsum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    simp_rw [mul_left_comm (qInst gp) (ω c)]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_qInst_candTxT_avg T w n F c) zero_le
  · simp_rw [mul_left_comm (qInst gp) (ω e)]
    exact le_of_eq (by unfold avgAT; rw [Finset.mul_sum, Finset.mul_sum])
  · simp_rw [mul_left_comm (qInst gp) G]
    rw [← Finset.mul_sum, sum_qInst_instA_pieces]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- **Averaging the weighted bound over a uniform digest.** -/
theorem sum_newBoundW (G : ℝ≥0∞) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I₀ : Inst gp, ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newBoundW ω T e G E w n F I₀ ℓ ≤
      wsum ω T E w n (F + 1) + ω e * avgAT T E w n F + G * avgAT T E w n (F + 1) := by
  have hinner : ∀ I₀ : Inst gp,
      ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newBoundW ω T e G E w n F I₀ ℓ =
      qInst gp * (∑ c ∈ E, ω c * (candTT T E w n F c +
          w * (instIndT T I₀ c * powSum w (E.erase c) (gCpT T w n F c))) +
        ω e * instAT T E w n F I₀ +
        G * (qInst gp * ∑ I, (instAT T E w n F I +
          (if I₀ = I then 1 else 0) * w * powSum w E (gIpT T w n F I)))) := by
    intro I₀
    have hm : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newBoundW ω T e G E w n F I₀ ℓ =
        qInst gp * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) * newBoundW ω T e G E w n F I₀ ℓ) :=
      fun ℓ => mul_assoc _ _ _
    simp_rw [hm]
    rw [← Finset.mul_sum, sum_newBoundW_inner]
  simp_rw [hinner, mul_add_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · unfold wsum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    simp_rw [mul_left_comm (qInst gp) (ω c)]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_qInst_candTxT_avg T w n F c) zero_le
  · simp_rw [mul_left_comm (qInst gp) (ω e)]
    exact le_of_eq (by unfold avgAT; rw [Finset.mul_sum, Finset.mul_sum])
  · simp_rw [mul_left_comm (qInst gp) G]
    rw [← Finset.mul_sum, sum_qInst_instA_pieces]

end fresh

/-! ### The refill -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_qInst_candTT_setPrep (T : Table gp core) (i : Fin gp.params.B) (E : Finset (Ent gp core))
    (w : ℝ≥0∞) (n F : ℕ) (c : Ent gp core) :
    ∑ I' : Inst gp, qInst gp * candTT (T.setPrep (T.Prep.set i I')) E w n F c ≤
      candTT T E w (n + 1) F c := by
  unfold candTT
  rw [sum_mul_powSum]
  exact powSum_mono_g fun S _ => sum_qInst_gCT_setPrep T i w n F c S

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_qInst_avgAT_setPrep (T : Table gp core) (i : Fin gp.params.B) (E : Finset (Ent gp core))
    (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * avgAT (T.setPrep (T.Prep.set i I')) E w n F ≤
      avgAT T E w (n + 1) F := by
  unfold avgAT
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold instAT
  rw [sum_mul_powSum]
  exact powSum_mono_g fun S _ => sum_qInst_gIT_setPrep T i w n F I S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_qInst_wsum_setPrep (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (i : Fin gp.params.B)
    (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * wsum ω (T.setPrep (T.Prep.set i I')) E w n F ≤
      wsum ω T E w (n + 1) F := by
  unfold wsum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  simp_rw [mul_left_comm (qInst gp) (ω c)]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_qInst_candTT_setPrep T i E w n F c) zero_le

/-! ### A fresh hit -/

section hit

variable (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (e : Ent gp core)
  (t : ITSRGRC.Target core.Y (HmsgInput core) (Dig gp)) (i : Fin gp.params.B)

/-- The weighted pieces after a fresh hit. -/
noncomputable def hitValW (E : Finset (Ent gp core)) (G : ℝ≥0∞) (w : ℝ≥0∞) (n F : ℕ) (I' : Inst gp)
    (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) : ℝ≥0∞ :=
  ∑ c ∈ E, ω c * powSum w (E.erase c) (gChT T i I' w n F I₀ ℓ c) +
    G * (qInst gp * ∑ I, powSum w E (gIhT T i I' w n F I₀ ℓ I))

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hit_piecesW {E : Finset (Ent gp core)} (hE : e ∉ E) (G : ℝ≥0∞) (w : ℝ≥0∞) (n F : ℕ)
    (I' : Inst gp) :
    wsum ω (hsT T e t i I') (insert e E) w n F + G * avgAT (hsT T e t i I') (insert e E) w n F =
      hitValW ω T i E G w n F I' (instOf t.2.2) (leafVec t.2.2) := by
  unfold wsum avgAT hitValW
  rw [Finset.sum_insert hE, candTT_hsT_self, mul_zero, zero_add,
    Finset.sum_congr rfl fun c hc => by rw [candTT_hsT T e t i I' hE w n F hc],
    Finset.sum_congr rfl fun I _ => instAT_hsT T e t i I' hE w n F I]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- **The fresh hit is a martingale step, weighted.** -/
theorem sum_hitValW (E : Finset (Ent gp core)) (I₀ : Inst gp) (hi : T.Prep[i] = I₀) (G : ℝ≥0∞)
    (w : ℝ≥0∞) (n F : ℕ) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * hitValW ω T i E G w n F I' I₀ ℓ =
      wsum ω T E w (n + 1) F + G * avgAT T E w (n + 1) F := by
  unfold hitValW wsum avgAT
  rw [sum_mul_sum_mul_add', sum_mul_sum_mul_finset_sum, sum_mul_sum_mul_mul_left',
    sum_mul_sum_mul_mul_left', sum_mul_sum_mul_finset_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_mul_sum_mul_mul_left']
    congr 1
    unfold candTT
    rw [sum_mul_sum_mul_powSum]
    exact powSum_congr fun S _ => sum_gChT T i I₀ hi w n F c S
  · congr 2
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold instAT
    rw [sum_mul_sum_mul_powSum]
    exact powSum_congr fun S _ => sum_gIhT T i I₀ hi w n F I S

end hit

/-! ### A landing -/

section landing

variable (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (c' : Ent gp core)
  (t : ITSRGRC.Target core.Y (HmsgInput core) (Dig gp)) (i : Fin gp.params.B)

/-- The weighted landing increase of the candidates. -/
noncomputable def DW (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) (c' : Ent gp core) : ℝ≥0∞ :=
  ∑ c ∈ E.erase c', ω c * powSum w ((E.erase c).erase c') (fun S => gCT T w n F c (insert c' S))

/-- The landing increase of the instance pieces. -/
noncomputable def DI (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) (c' : Ent gp core) : ℝ≥0∞ :=
  qInst gp * ∑ I, powSum w (E.erase c') (fun S => gIT T w n F I (insert c' S))

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- One candidate's term after a landing hit, averaged over the refill. -/
theorem sum_qInst_candTT_hlT_le (hc' : T.dig c' = some t.2.2) (hfr : T.Fresh c' t.2.2)
    {E : Finset (Ent gp core)} (hE : c' ∈ E) (w : ℝ≥0∞) (n F : ℕ) {c : Ent gp core} (_hcE : c ∈ E) :
    ∑ I' : Inst gp, qInst gp * candTT (hlT T c' t i I') E w n F c ≤
      candTT T E w (n + 1) F c + if c ≠ c' then
        powSum w ((E.erase c).erase c') (fun S => gCT T w (n + 1) F c (insert c' S))
      else 0 := by
  by_cases hne : c = c'
  · rw [hne, ite_eq_right (show ¬ (c' ≠ c') from fun h => h rfl), add_zero]
    have hself : ∀ I', candTT (hlT T c' t i I') E w n F c' = 0 := by
      intro I'
      unfold candTT
      rw [powSum_congr fun S _ => gCT_hlT_self T c' t i I' hc' w n F S, powSum_zero_fun]
    simp only [hself, mul_zero, Finset.sum_const_zero]
    exact zero_le
  · rw [ite_eq_left hne]
    rcases hcc : T.dig c with _ | y_c
    · have : ∀ I', candTT (hlT T c' t i I') E w n F c = 0 := fun I' =>
        candTT_of_none _ E w n F c hcc
      simp only [this, mul_zero, Finset.sum_const_zero]
      exact zero_le
    · by_cases hI : instOf y_c = instOf t.2.2
      · refine le_add_left ?_
        unfold candTT
        have hmem : c' ∈ E.erase c := Finset.mem_erase.2 ⟨Ne.symm hne, hE⟩
        have heq : ∀ I', powSum w (E.erase c) (gCT (hlT T c' t i I') w n F c) =
            powSum w ((E.erase c).erase c')
              (fun S => gCT (spT T i I') w n F c (insert c' S)) := by
          intro I'
          rw [powSum_congr fun S _ => gCT_hlT_same T c' t i I' hc' hfr hne hcc hI w n F S]
          conv_lhs => rw [← Finset.insert_erase hmem]
          exact powSum_insert_indicator (Finset.notMem_erase _ _) w _
        simp_rw [heq]
        rw [sum_mul_powSum]
        exact powSum_mono_g fun S _ => sum_qInst_gCT_setPrep T i w n F c (insert c' S)
      · refine le_add_right ?_
        unfold candTT
        refine le_trans (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
          (powSum_mono_g fun S _ => gCT_hlT_other T c' t i I' hc' hne hcc hI w n F S) zero_le) ?_
        rw [sum_mul_powSum]
        exact powSum_mono_g fun S _ => sum_qInst_gCT_setPrep T i w n F c S

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The weighted candidate sum after a landing hit, averaged over the refill. -/
theorem sum_qInst_wsum_hlT_le (hc' : T.dig c' = some t.2.2) (hfr : T.Fresh c' t.2.2)
    {E : Finset (Ent gp core)} (hE : c' ∈ E) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * wsum ω (hlT T c' t i I') E w n F ≤
      wsum ω T E w (n + 1) F + DW ω T E w (n + 1) F c' := by
  unfold wsum DW
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hper : ∀ c ∈ E, ∑ I' : Inst gp, qInst gp * (ω c * candTT (hlT T c' t i I') E w n F c) ≤
      ω c * candTT T E w (n + 1) F c + if c ≠ c' then
        ω c * powSum w ((E.erase c).erase c') (fun S => gCT T w (n + 1) F c (insert c' S))
      else 0 := by
    intro c hcE
    simp_rw [mul_left_comm (qInst gp) (ω c)]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_qInst_candTT_hlT_le T c' t i hc' hfr hE w n F hcE)
      zero_le).trans (le_of_eq ?_)
    rw [mul_add]
    congr 1
    split_ifs <;> simp
  refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_ne']

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The instance pieces after a landing hit, averaged over the refill. -/
theorem sum_qInst_avgAT_hlT_le (hc' : T.dig c' = some t.2.2) (hfr : T.Fresh c' t.2.2)
    {E : Finset (Ent gp core)} (hE : c' ∈ E) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * avgAT (hlT T c' t i I') E w n F ≤
      avgAT T E w (n + 1) F + DI T E w (n + 1) F c' := by
  unfold avgAT DI
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← Finset.mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hI : I = instOf t.2.2
  · subst hI
    refine le_add_left ?_
    unfold instAT
    have heq : ∀ I', powSum w E (gIT (hlT T c' t i I') w n F (instOf t.2.2)) =
        powSum w (E.erase c')
          (fun S => gIT (spT T i I') w n F (instOf t.2.2) (insert c' S)) := by
      intro I'
      rw [powSum_congr fun S _ => gIT_hlT_same T c' t i I' hc' hfr w n F S]
      conv_lhs => rw [← Finset.insert_erase hE]
      exact powSum_insert_indicator (Finset.notMem_erase _ _) w _
    simp_rw [heq]
    rw [sum_mul_powSum]
    exact powSum_mono_g fun S _ => sum_qInst_gIT_setPrep T i w n F _ (insert c' S)
  · refine le_add_right ?_
    unfold instAT
    refine le_trans (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
      (powSum_mono_g fun S _ => gIT_hlT_other T c' t i I' hc' I hI w n F S) zero_le) ?_
    rw [sum_mul_powSum]
    exact powSum_mono_g fun S _ => sum_qInst_gIT_setPrep T i w n F I S

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- After a landing on a recorded entry, the weights are those of the refilled table. -/
theorem gCT_hlT_rerecord (hc' : T.dig c' = some t.2.2) (hnf : ¬ T.Fresh c' t.2.2) (ht : t ∈ T.Q)
    (I' : Inst gp) (w : ℝ≥0∞) (n F : ℕ) (c : Ent gp core) (S : Finset (Ent gp core)) :
    gCT (hlT T c' t i I') w n F c S = gCT (spT T i I') w n F c S := by
  have hnc : ∀ I, ¬ CandT T I c' := by
    rintro I ⟨y, hy, hfr, -⟩
    rw [hc'] at hy
    obtain rfl := Option.some_injective _ hy
    exact hnf hfr
  have hcind : ∀ I S, cindT (hlT T c' t i I') I S = cindT T I S := by
    intro I S
    refine cindT_congr I S fun c _ => ?_
    by_cases hc : c = c'
    · rw [hc]
      exact ⟨fun h => absurd h (not_candT_hlT_self T c' t i I' hc' I), fun h => absurd h (hnc I)⟩
    · exact candT_hlT_ne T c' t i I' I hc
  have hfr : ∀ c y_c, (hlT T c' t i I').Fresh c y_c ↔ T.Fresh c y_c := by
    intro c y_c
    by_cases hc : c = c'
    · subst hc
      rw [Table.fresh_hit_iff]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, fun h' => ?_⟩
        rw [h'.2] at h
        exact hnf h
    · exact fresh_hlT_ne T c' t i I' hc y_c
  rw [gCT_setPrep]
  unfold gCT
  simp only [hlT, Table.hit_dig, Table.hit_Prep]
  rcases hcc : T.dig c with _ | y_c
  · rfl
  · simp only
    have hσ : σST (hlT T c' t i I') S y_c = σST T S y_c := by
      funext j; unfold σST; rw [selTT_hit_of_mem T ht]
    by_cases h : T.Fresh c y_c
    · rw [ite_eq_left ((hfr c y_c).2 h), ite_eq_left h, hcind, hσ]
    · rw [ite_eq_right (fun h' => h ((hfr c y_c).1 h')), ite_eq_right h]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gIT_hlT_rerecord (hc' : T.dig c' = some t.2.2) (hnf : ¬ T.Fresh c' t.2.2) (ht : t ∈ T.Q)
    (I' : Inst gp) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) (S : Finset (Ent gp core)) :
    gIT (hlT T c' t i I') w n F I S = gIT (spT T i I') w n F I S := by
  have hnc : ∀ I, ¬ CandT T I c' := by
    rintro I ⟨y, hy, hfr, -⟩
    rw [hc'] at hy
    obtain rfl := Option.some_injective _ hy
    exact hnf hfr
  have hcind : ∀ I S, cindT (hlT T c' t i I') I S = cindT T I S := by
    intro I S
    refine cindT_congr I S fun c _ => ?_
    by_cases hc : c = c'
    · rw [hc]
      exact ⟨fun h => absurd h (not_candT_hlT_self T c' t i I' hc' I), fun h => absurd h (hnc I)⟩
    · exact candT_hlT_ne T c' t i I' I hc
  rw [gIT_setPrep]
  unfold gIT
  simp only [hlT, Table.hit_Prep]
  have hσ : σIST (hlT T c' t i I') I S = σIST T I S := by
    funext j; unfold σIST; rw [selTT_hit_of_mem T ht]
  rw [hcind, hσ]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem sum_qInst_wsum_hlT_rerecord_le (hc' : T.dig c' = some t.2.2) (hnf : ¬ T.Fresh c' t.2.2)
    (ht : t ∈ T.Q) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * wsum ω (hlT T c' t i I') E w n F ≤ wsum ω T E w (n + 1) F := by
  unfold wsum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  simp_rw [mul_left_comm (qInst gp) (ω c)]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold candTT
  have h : ∀ I', gCT (hlT T c' t i I') w n F c = gCT (spT T i I') w n F c :=
    fun I' => funext (gCT_hlT_rerecord T c' t i hc' hnf ht I' w n F c)
  simp_rw [h]
  rw [sum_mul_powSum]
  exact powSum_mono_g fun S _ => sum_qInst_gCT_setPrep T i w n F c S

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem sum_qInst_avgAT_hlT_rerecord_le (hc' : T.dig c' = some t.2.2) (hnf : ¬ T.Fresh c' t.2.2)
    (ht : t ∈ T.Q) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * avgAT (hlT T c' t i I') E w n F ≤ avgAT T E w (n + 1) F := by
  unfold avgAT
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold instAT
  have h : ∀ I', gIT (hlT T c' t i I') w n F I = gIT (spT T i I') w n F I :=
    fun I' => funext (gIT_hlT_rerecord T c' t i hc' hnf ht I' w n F I)
  simp_rw [h]
  rw [sum_mul_powSum]
  exact powSum_mono_g fun S _ => sum_qInst_gIT_setPrep T i w n F I S

end landing

/-! ### The binomial absorption of the landing increases -/

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem wsum_add_DW_le (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (E : Finset (Ent gp core))
    (w ε : ℝ≥0∞) (n F : ℕ) :
    wsum ω T E w n F + ε * ∑ c' ∈ E, DW ω T E w n F c' ≤ wsum ω T E (w + ε) n F := by
  unfold wsum DW
  have hswap : ∑ c' ∈ E, ∑ c ∈ E.erase c',
      ω c * powSum w ((E.erase c).erase c') (fun S => gCT T w n F c (insert c' S)) =
      ∑ c ∈ E, ∑ c' ∈ E.erase c,
        ω c * powSum w ((E.erase c).erase c') (fun S => gCT T w n F c (insert c' S)) :=
    sum_erase_comm E _
  rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold candTT
  exact (powSum_add_le w ε (E.erase c) (gCT T w n F c)).trans
    (powSum_mono_g fun S _ => gCT_mono T le_self_add le_rfl le_rfl c S)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem avgAT_add_DI_le (T : Table gp core) (E : Finset (Ent gp core)) (w ε : ℝ≥0∞) (n F : ℕ) :
    avgAT T E w n F + ε * ∑ c' ∈ E, DI T E w n F c' ≤ avgAT T E (w + ε) n F := by
  unfold avgAT DI
  have hre : ε * ∑ c' ∈ E, qInst gp *
      ∑ I, powSum w (E.erase c') (fun S => gIT T w n F I (insert c' S)) =
      qInst gp * ∑ I, ε * ∑ c' ∈ E, powSum w (E.erase c') (fun S => gIT T w n F I (insert c' S)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun c' _ => by ring
  rw [hre, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_) zero_le
  unfold instAT
  exact (powSum_add_le w ε E (gIT T w n F I)).trans
    (powSum_mono_g fun S _ => gIT_mono T le_self_add le_rfl le_rfl I S)

end SphincsG.ITSR.ITSRGRC.Proof.Union
