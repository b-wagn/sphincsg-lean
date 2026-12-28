import SphincsG.ITSR.ITSRGRC.Proof.Union.TableFresh
import SphincsG.ITSR.ITSRGRC.Proof.Rom.Target

/-!
# Hits and landings on the table

The port of `Rom/Target.lean` to the entry table:

* a *fresh hit*: a fresh entry `e` with digest `y` is added and recorded at once
  (`(T.add e y).hit t i I' e`); averaged over the uniform digest and the refilled slot this is a
  martingale step (`sum_hitValT`);
* a *landing hit*: an existing entry `c'` (a candidate with digest `y'`) is recorded
  (`T.hit t i I' c'`); the increase is the `S ∋ c'` part of the other candidates' subset sums
  (`landing_hitT_le`, the quantity `DT`), and nothing is revealed if the digest was already
  recorded (`landing_rerecordT_le`);
* the refill alone (`T.setPrep`), averaged over the fresh instance, consumes one presence draw
  (`sum_qInst_gCT_setPrep`, `sum_qInst_gIT_setPrep`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### The refill, averaged over the fresh instance -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_qInst_gCT_setPrep (T : Table gp core) (i : Fin gp.params.B) (w : ℝ≥0∞) (n F : ℕ)
    (c : Ent gp core) (S : Finset (Ent gp core)) :
    ∑ I' : Inst gp, qInst gp * gCT (T.setPrep (T.Prep.set i I')) w n F c S ≤
      gCT T w (n + 1) F c S := by
  simp only [gCT_setPrep]
  unfold gCT
  rcases hc : T.dig c with _ | y_c
  · simp
  · simp only
    split_ifs
    · simp_rw [mul_left_comm (qInst gp) (cindT T (instOf y_c) S)]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hI : T.Prep[i] = instOf y_c
      · exact sum_uniform_Fterm_hit T.Prep i _ hI _ _ _ _
      · exact (sum_uniform_Fterm_other T.Prep i _ hI _ _ _ _).le
    · simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_qInst_gIT_setPrep (T : Table gp core) (i : Fin gp.params.B) (w : ℝ≥0∞) (n F : ℕ)
    (I : Inst gp) (S : Finset (Ent gp core)) :
    ∑ I' : Inst gp, qInst gp * gIT (T.setPrep (T.Prep.set i I')) w n F I S ≤
      gIT T w (n + 1) F I S := by
  simp only [gIT_setPrep]
  unfold gIT
  simp_rw [mul_left_comm (qInst gp) (cindT T I S)]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hI : T.Prep[i] = I
  · exact sum_uniform_Fterm_hit T.Prep i _ hI _ _ _ _
  · exact (sum_uniform_Fterm_other T.Prep i _ hI _ _ _ _).le

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- The pieces after a refill, averaged over the fresh instance, consume one draw. -/
theorem sum_qInst_setPrep_pieces (T : Table gp core) (i : Fin gp.params.B) (E : Finset (Ent gp core))
    (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * (candSumTT (T.setPrep (T.Prep.set i I')) E w n F +
        (F : ℝ≥0∞) * avgAT (T.setPrep (T.Prep.set i I')) E w n F) ≤
      candSumTT T E w (n + 1) F + (F : ℝ≥0∞) * avgAT T E w (n + 1) F := by
  unfold candSumTT avgAT
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    unfold candTT
    rw [sum_mul_powSum]
    exact powSum_mono_g fun S _ => sum_qInst_gCT_setPrep T i w n F c S
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun I _ => ?_
    have hpull : ∀ X : Inst gp → ℝ≥0∞, ∑ I' : Inst gp, qInst gp * ((F : ℝ≥0∞) * (qInst gp * X I')) =
        (F : ℝ≥0∞) * (qInst gp * ∑ I' : Inst gp, qInst gp * X I') := by
      intro X
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun I' _ => by ring
    rw [hpull]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
    unfold instAT
    rw [sum_mul_powSum]
    exact powSum_mono_g fun S _ => sum_qInst_gIT_setPrep T i w n F I S

/-! ### A hit on a fresh entry -/

section hit

variable (T : Table gp core) (e : Ent gp core) (t : ITSRGRC.Target core.Y (HmsgInput core) (Dig gp))
  (i : Fin gp.params.B) (I' : Inst gp)

/-- The table after a hit with a fresh digest `t.2.2` on the new entry `e`. -/
abbrev hsT : Table gp core := (T.add e t.2.2).hit t i I' e

/-- The selected sets after recording a target with instance `I₀` and leaves `ℓ`. -/
def selThT (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (I : Inst gp)
    (S : Finset (Ent gp core)) (j : Fin gp.params.toParams.k) : Finset (LeafIdx gp) :=
  if I₀ = I then insert (ℓ j) (selTT T I S j) else selTT T I S j

noncomputable def σShT (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (S : Finset (Ent gp core)) (y_c : Dig gp) (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  if leafAt y_c j ∈ selThT T I₀ ℓ (instOf y_c) S j then 1 else 0

noncomputable def σIShT (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (I : Inst gp)
    (S : Finset (Ent gp core)) (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  ((selThT T I₀ ℓ I S j).card : ℝ≥0∞) * pLeaf gp

/-- The post-hit candidate weight as a function of `(I₀, ℓ, i, I')`. -/
noncomputable def gChT (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (c : Ent gp core) (S : Finset (Ent gp core)) : ℝ≥0∞ :=
  match T.dig c with
  | some y_c =>
      if T.Fresh c y_c then
        cindT T (instOf y_c) S * Fterm (pLeaf gp) (qInst gp) (σShT T I₀ ℓ S y_c)
          (uCount (T.Prep.set i I') (instOf y_c)) n (xw gp w) F
      else 0
  | none => 0

/-- The post-hit instance weight. -/
noncomputable def gIhT (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (I : Inst gp) (S : Finset (Ent gp core)) : ℝ≥0∞ :=
  cindT T I S * Fterm (pLeaf gp) (qInst gp) (σIShT T I₀ ℓ I S) (uCount (T.Prep.set i I') I) n
    (xw gp w) F

/-- The post-hit candidate and instance pieces. -/
noncomputable def hitValT (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp)
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) : ℝ≥0∞ :=
  ∑ c ∈ E, powSum w (E.erase c) (gChT T i I' w n F I₀ ℓ c) +
    (F : ℝ≥0∞) * (qInst gp * ∑ I, powSum w E (gIhT T i I' w n F I₀ ℓ I))

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hsT_dig_ne {c : Ent gp core} (hc : c ≠ e) : (hsT T e t i I').dig c = T.dig c := by
  simp only [hsT, Table.hit_dig]
  exact Table.add_dig_ne T e t.2.2 hc

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hsT_dig_self : (hsT T e t i I').dig e = some t.2.2 := by
  simp only [hsT, Table.hit_dig]
  exact Table.add_dig_self T e t.2.2

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_hsT_ne (I : Inst gp) {c : Ent gp core} (hc : c ≠ e) :
    CandT (hsT T e t i I') I c ↔ CandT T I c :=
  (candT_hit_ne (T.add e t.2.2) t i I' e I hc).trans (candT_add_ne T e t.2.2 I hc)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem not_candT_hsT_self (I : Inst gp) : ¬ CandT (hsT T e t i I') I e :=
  not_candT_hit_self (T.add e t.2.2) t i I' e (Table.add_dig_self T e t.2.2) I

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cindT_hsT (I : Inst gp) {S : Finset (Ent gp core)} (hS : e ∉ S) :
    cindT (hsT T e t i I') I S = cindT T I S :=
  cindT_congr I S fun _c hc => candT_hsT_ne T e t i I' I fun h => hS (h ▸ hc)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cindT_hsT_insert (I : Inst gp) (S : Finset (Ent gp core)) :
    cindT (hsT T e t i I') I (insert e S) = 0 :=
  cindT_eq_zero_of_mem _ I (Finset.mem_insert_self _ _) (not_candT_hsT_self T e t i I' I)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selTT_hsT (I : Inst gp) {S : Finset (Ent gp core)} (hS : e ∉ S) (j : Fin gp.params.toParams.k) :
    selTT (hsT T e t i I') I S j = selThT T (instOf t.2.2) (leafVec t.2.2) I S j := by
  have h := selTT_hit (T.add e t.2.2) t i I' e I S j
  rw [selTT_add T e t.2.2 I hS] at h
  exact h

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem fresh_hsT_ne {c : Ent gp core} (hc : c ≠ e) (y_c : Dig gp) :
    (hsT T e t i I').Fresh c y_c ↔ T.Fresh c y_c :=
  (Table.fresh_hit_ne (T.add e t.2.2) t i I' hc y_c).trans (Table.fresh_add T e t.2.2 c y_c)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gCT_hsT {c : Ent gp core} (hc : c ≠ e) (w : ℝ≥0∞) (n F : ℕ) {S : Finset (Ent gp core)}
    (hS : e ∉ S) :
    gCT (hsT T e t i I') w n F c S = gChT T i I' w n F (instOf t.2.2) (leafVec t.2.2) c S := by
  unfold gCT gChT
  rw [hsT_dig_ne T e t i I' hc]
  rcases hc' : T.dig c with _ | y_c
  · rfl
  · simp only [hsT, Table.hit_Prep, Table.add_Prep]
    rw [cindT_hsT T e t i I' _ hS]
    by_cases hfr : T.Fresh c y_c
    · rw [ite_eq_left ((fresh_hsT_ne T e t i I' hc y_c).2 hfr), ite_eq_left hfr]
      congr 2
      funext j
      unfold σST σShT
      rw [selTT_hsT T e t i I' _ hS]
    · rw [ite_eq_right (fun h => hfr ((fresh_hsT_ne T e t i I' hc y_c).1 h)), ite_eq_right hfr]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gCT_hsT_self (w : ℝ≥0∞) (n F : ℕ) (S : Finset (Ent gp core)) :
    gCT (hsT T e t i I') w n F e S = 0 := by
  unfold gCT
  rw [hsT_dig_self]
  simp only
  rw [ite_eq_right]
  exact Table.not_fresh_hit_self _ t i I' e

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gIT_hsT (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) {S : Finset (Ent gp core)} (hS : e ∉ S) :
    gIT (hsT T e t i I') w n F I S = gIhT T i I' w n F (instOf t.2.2) (leafVec t.2.2) I S := by
  unfold gIT gIhT
  rw [cindT_hsT T e t i I' I hS]
  simp only [hsT, Table.hit_Prep, Table.add_Prep]
  congr 2
  funext j
  unfold σIST σIShT
  rw [selTT_hsT T e t i I' I hS]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- An old candidate's term after the hit. -/
theorem candTT_hsT {E : Finset (Ent gp core)} (hE : e ∉ E) (w : ℝ≥0∞) (n F : ℕ) {c : Ent gp core}
    (hc : c ∈ E) :
    candTT (hsT T e t i I') (insert e E) w n F c =
      powSum w (E.erase c) (gChT T i I' w n F (instOf t.2.2) (leafVec t.2.2) c) := by
  have hne : c ≠ e := fun h => hE (h ▸ hc)
  have hnot : e ∉ E.erase c := fun h => hE (Finset.mem_of_mem_erase h)
  unfold candTT
  rw [Finset.erase_insert_of_ne (Ne.symm hne), powSum_insert_of_zero hnot w fun S hS => ?_]
  · exact powSum_congr fun S hS => gCT_hsT T e t i I' hne w n F fun h => hnot (hS h)
  · unfold gCT
    rw [hsT_dig_ne T e t i I' hne]
    rcases hc' : T.dig c with _ | y_c
    · rfl
    · simp only
      split_ifs
      · rw [cindT_hsT_insert, zero_mul]
      · rfl

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The recorded entry's term after the hit. -/
theorem candTT_hsT_self (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) :
    candTT (hsT T e t i I') (insert e E) w n F e = 0 := by
  unfold candTT
  rw [powSum_congr fun S _ => gCT_hsT_self T e t i I' w n F S, powSum_zero_fun]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- An instance term after the hit. -/
theorem instAT_hsT {E : Finset (Ent gp core)} (hE : e ∉ E) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    instAT (hsT T e t i I') (insert e E) w n F I =
      powSum w E (gIhT T i I' w n F (instOf t.2.2) (leafVec t.2.2) I) := by
  unfold instAT
  rw [powSum_insert_of_zero hE w fun S hS => ?_]
  · exact powSum_congr fun S hS => gIT_hsT T e t i I' w n F I fun h => hE (hS h)
  · unfold gIT
    rw [cindT_hsT_insert, zero_mul]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The pieces after a fresh hit** are `hitValT`. -/
theorem hit_piecesT {E : Finset (Ent gp core)} (hE : e ∉ E) (w : ℝ≥0∞) (n F : ℕ) :
    candSumTT (hsT T e t i I') (insert e E) w n F +
        (F : ℝ≥0∞) * avgAT (hsT T e t i I') (insert e E) w n F =
      hitValT T i I' E w n F (instOf t.2.2) (leafVec t.2.2) := by
  unfold candSumTT avgAT hitValT
  rw [Finset.sum_insert hE, candTT_hsT_self, zero_add,
    Finset.sum_congr rfl fun c hc => candTT_hsT T e t i I' hE w n F hc,
    Finset.sum_congr rfl fun I _ => instAT_hsT T e t i I' hE w n F I]

/-! #### Averaging the hit -/

variable (I₀ : Inst gp)

omit I' in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_gChT (hi : T.Prep[i] = I₀) (w : ℝ≥0∞) (n F : ℕ) (c : Ent gp core)
    (S : Finset (Ent gp core)) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * gChT T i I' w n F I₀ ℓ c S =
      gCT T w (n + 1) F c S := by
  unfold gChT gCT
  rcases hc : T.dig c with _ | y_c
  · simp
  · simp only
    split_ifs
    · have h1 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
          (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * ∑ I' : Inst gp, qInst gp *
            (cindT T (instOf y_c) S * Fterm (pLeaf gp) (qInst gp) (σShT T I₀ ℓ S y_c)
              (uCount (T.Prep.set i I') (instOf y_c)) n (xw gp w) F) =
          cindT T (instOf y_c) S * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
            ∑ I' : Inst gp, qInst gp * Fterm (pLeaf gp) (qInst gp) (σShT T I₀ ℓ S y_c)
              (uCount (T.Prep.set i I') (instOf y_c)) n (xw gp w) F) := by
        intro ℓ
        simp_rw [mul_left_comm (qInst gp) (cindT T (instOf y_c) S)]
        rw [← Finset.mul_sum]
        ring
      simp_rw [h1]
      rw [← Finset.mul_sum]
      congr 1
      by_cases hI : instOf y_c = I₀
      · obtain ⟨u, hu, hset⟩ := uCount_set_hit' T.Prep i I₀ hi
        have hσ : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp, σShT T I₀ ℓ S y_c =
            fun j => if leafAt y_c j ∈ insert (ℓ j) (selTT T I₀ S j) then (1 : ℝ≥0∞) else 0 := by
          intro ℓ; funext j; unfold σShT selThT; rw [hI, ite_eq_left rfl]
        simp_rw [hI, hset, hσ, sum_uniform_inst_Fterm]
        rw [hu]
        have hσ' : σST T S y_c =
            fun j => if leafAt y_c j ∈ selTT T I₀ S j then (1 : ℝ≥0∞) else 0 := by
          funext j; unfold σST; rw [hI]
        rw [hσ']
        exact Fterm_hit_expect (fun _ => pLeaf gp) sum_pLeaf _
          (fun j v => if leafAt y_c j ∈ insert v (selTT T I₀ S j) then 1 else 0)
          (fun j v => ite_mem_le_one _ _) (fun j => sum_indicator_insert _ _) u n (xw gp w) F
      · have hσ : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
            σShT T I₀ ℓ S y_c = σST T S y_c := by
          intro ℓ; funext j; unfold σShT selThT σST
          rw [ite_eq_right (show ¬ I₀ = instOf y_c from fun h => hI h.symm)]
        simp_rw [hσ, sum_uniform_Fterm_other T.Prep i _ (show T.Prep[i] ≠ instOf y_c from
          fun h => hI (h.symm.trans hi))]
        exact sum_mul_const' _ sum_prod_pLeaf _
    · simp

omit I' in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_gIhT (hi : T.Prep[i] = I₀) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (Ent gp core)) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * gIhT T i I' w n F I₀ ℓ I S =
      gIT T w (n + 1) F I S := by
  unfold gIhT gIT
  have h1 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * ∑ I' : Inst gp, qInst gp *
        (cindT T I S * Fterm (pLeaf gp) (qInst gp) (σIShT T I₀ ℓ I S)
          (uCount (T.Prep.set i I') I) n (xw gp w) F) =
      cindT T I S * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * Fterm (pLeaf gp) (qInst gp) (σIShT T I₀ ℓ I S)
          (uCount (T.Prep.set i I') I) n (xw gp w) F) := by
    intro ℓ
    simp_rw [mul_left_comm (qInst gp) (cindT T I S)]
    rw [← Finset.mul_sum]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum]
  congr 1
  by_cases hI : I = I₀
  · subst hI
    obtain ⟨u, hu, hset⟩ := uCount_set_hit' T.Prep i I hi
    have hσ : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp, σIShT T I ℓ I S =
        fun j => ((insert (ℓ j) (selTT T I S j)).card : ℝ≥0∞) * pLeaf gp := by
      intro ℓ; funext j; unfold σIShT selThT; rw [ite_eq_left rfl]
    simp_rw [hset, hσ, sum_uniform_inst_Fterm]
    rw [hu]
    exact Fterm_hit_expect (fun _ => pLeaf gp) sum_pLeaf (σIST T I S)
      (fun j v => ((insert v (selTT T I S j)).card : ℝ≥0∞) * pLeaf gp)
      (fun j v => card_mul_pLeaf_le_one _) (fun j => sum_revealed_insert _) u n (xw gp w) F
  · have hσ : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp, σIShT T I₀ ℓ I S = σIST T I S := by
      intro ℓ; funext j; unfold σIShT selThT σIST
      rw [ite_eq_right (show ¬ I₀ = I from fun h => hI h.symm)]
    simp_rw [hσ, sum_uniform_Fterm_other T.Prep i _ (show T.Prep[i] ≠ I from
      fun h => hI (h.symm.trans hi))]
    exact sum_mul_const' _ sum_prod_pLeaf _

omit I' [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
/-- **The fresh hit is a martingale step.** -/
theorem sum_hitValT (hi : T.Prep[i] = I₀) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * hitValT T i I' E w n F I₀ ℓ =
      candSumTT T E w (n + 1) F + (F : ℝ≥0∞) * avgAT T E w (n + 1) F := by
  unfold hitValT candSumTT avgAT
  rw [sum_mul_sum_mul_add', sum_mul_sum_mul_finset_sum, sum_mul_sum_mul_mul_left',
    sum_mul_sum_mul_mul_left', sum_mul_sum_mul_finset_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    unfold candTT
    rw [sum_mul_sum_mul_powSum]
    exact powSum_congr fun S _ => sum_gChT T i I₀ hi w n F c S
  · congr 2
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold instAT
    rw [sum_mul_sum_mul_powSum]
    exact powSum_congr fun S _ => sum_gIhT T i I₀ hi w n F I S

end hit

/-! ### A landing on an existing entry -/

section landing

variable (T : Table gp core) (c' : Ent gp core) (t : ITSRGRC.Target core.Y (HmsgInput core) (Dig gp))
  (i : Fin gp.params.B) (I' : Inst gp)

/-- The table after recording the entry `c'` with its digest `t.2.2`. -/
abbrev hlT : Table gp core := T.hit t i I' c'

/-- The table with the slot refilled only. -/
abbrev spT : Table gp core := T.setPrep (T.Prep.set i I')

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_hlT_ne (I : Inst gp) {c : Ent gp core} (hc : c ≠ c') :
    CandT (hlT T c' t i I') I c ↔ CandT T I c :=
  candT_hit_ne T t i I' c' I hc

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem not_candT_hlT_self (hc' : T.dig c' = some t.2.2) (I : Inst gp) :
    ¬ CandT (hlT T c' t i I') I c' :=
  not_candT_hit_self T t i I' c' hc' I

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cindT_hlT (hc' : T.dig c' = some t.2.2) (I : Inst gp) (S : Finset (Ent gp core)) :
    cindT (hlT T c' t i I') I S = (if c' ∈ S then 0 else 1) * cindT T I S := by
  by_cases hmem : c' ∈ S
  · rw [cindT_eq_zero_of_mem _ I hmem (not_candT_hlT_self T c' t i I' hc' I), ite_eq_left hmem,
      zero_mul]
  · rw [ite_eq_right hmem, one_mul]
    exact cindT_congr I S fun c hc => candT_hlT_ne T c' t i I' I fun h => hmem (h ▸ hc)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selTT_hlT (I : Inst gp) (S : Finset (Ent gp core)) (j : Fin gp.params.toParams.k) :
    selTT (hlT T c' t i I') I S j =
      if instOf t.2.2 = I then insert (leafAt t.2.2 j) (selTT T I S j) else selTT T I S j :=
  selTT_hit T t i I' c' I S j

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem fresh_hlT_ne {c : Ent gp core} (hc : c ≠ c') (y_c : Dig gp) :
    (hlT T c' t i I').Fresh c y_c ↔ T.Fresh c y_c :=
  Table.fresh_hit_ne T t i I' hc y_c

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- With the landed entry a candidate: the weights of another candidate on the same instance are
the weights of the refilled table on the subset extended by `c'`. -/
theorem gCT_hlT_same (hc' : T.dig c' = some t.2.2) (hfr : T.Fresh c' t.2.2) {c : Ent gp core}
    (hc : c ≠ c') {y_c : Dig gp} (hcc : T.dig c = some y_c) (hI : instOf y_c = instOf t.2.2)
    (w : ℝ≥0∞) (n F : ℕ) (S : Finset (Ent gp core)) :
    gCT (hlT T c' t i I') w n F c S =
      (if c' ∈ S then 0 else 1) * gCT (spT T i I') w n F c (insert c' S) := by
  have hcand : CandT T (instOf y_c) c' := ⟨t.2.2, hc', hfr, hI.symm⟩
  rw [gCT_setPrep]
  unfold gCT
  simp only [hlT, Table.hit_dig, Table.hit_Prep, hcc]
  rw [cindT_hlT T c' t i I' hc', cindT_insert, ite_eq_left hcand, one_mul]
  by_cases hfc : T.Fresh c y_c
  · rw [ite_eq_left ((fresh_hlT_ne T c' t i I' hc y_c).2 hfc), ite_eq_left hfc]
    have hσ : σST (hlT T c' t i I') S y_c = σST T (insert c' S) y_c := by
      funext j
      unfold σST
      rw [selTT_hlT, ite_eq_left hI.symm, selTT_insert T _ hc']
    rw [hσ]
    ring
  · rw [ite_eq_right (fun h => hfc ((fresh_hlT_ne T c' t i I' hc y_c).1 h)), ite_eq_right hfc, mul_zero]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The weights of a candidate on another instance are at most those of the refilled table. -/
theorem gCT_hlT_other (hc' : T.dig c' = some t.2.2) {c : Ent gp core} (hc : c ≠ c')
    {y_c : Dig gp} (hcc : T.dig c = some y_c) (hI : instOf y_c ≠ instOf t.2.2) (w : ℝ≥0∞) (n F : ℕ)
    (S : Finset (Ent gp core)) :
    gCT (hlT T c' t i I') w n F c S ≤ gCT (spT T i I') w n F c S := by
  rw [gCT_setPrep]
  unfold gCT
  simp only [hlT, Table.hit_dig, Table.hit_Prep, hcc]
  rw [cindT_hlT T c' t i I' hc']
  by_cases hfc : T.Fresh c y_c
  · rw [ite_eq_left ((fresh_hlT_ne T c' t i I' hc y_c).2 hfc), ite_eq_left hfc]
    have hσ : σST (hlT T c' t i I') S y_c = σST T S y_c := by
      funext j
      unfold σST
      rw [selTT_hlT, ite_eq_right (show ¬ instOf t.2.2 = instOf y_c from fun h => hI h.symm)]
    rw [hσ, mul_assoc]
    exact mul_le_of_le_one_left zero_le (by split_ifs <;> simp)
  · rw [ite_eq_right (fun h => hfc ((fresh_hlT_ne T c' t i I' hc y_c).1 h)), ite_eq_right hfc]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gCT_hlT_self (hc' : T.dig c' = some t.2.2) (w : ℝ≥0∞) (n F : ℕ) (S : Finset (Ent gp core)) :
    gCT (hlT T c' t i I') w n F c' S = 0 := by
  unfold gCT
  simp only [hlT, Table.hit_dig, hc']
  rw [ite_eq_right]
  exact Table.not_fresh_hit_self T t i I' c'

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gIT_hlT_same (hc' : T.dig c' = some t.2.2) (hfr : T.Fresh c' t.2.2) (w : ℝ≥0∞) (n F : ℕ)
    (S : Finset (Ent gp core)) :
    gIT (hlT T c' t i I') w n F (instOf t.2.2) S =
      (if c' ∈ S then 0 else 1) * gIT (spT T i I') w n F (instOf t.2.2) (insert c' S) := by
  have hcand : CandT T (instOf t.2.2) c' := ⟨t.2.2, hc', hfr, rfl⟩
  rw [gIT_setPrep]
  unfold gIT
  simp only [hlT, Table.hit_Prep]
  rw [cindT_hlT T c' t i I' hc', cindT_insert, ite_eq_left hcand, one_mul]
  have hσ : σIST (hlT T c' t i I') (instOf t.2.2) S = σIST T (instOf t.2.2) (insert c' S) := by
    funext j
    unfold σIST
    rw [selTT_hlT, ite_eq_left rfl, selTT_insert T _ hc']
  rw [hσ]
  ring

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gIT_hlT_other (hc' : T.dig c' = some t.2.2) (I : Inst gp) (hI : I ≠ instOf t.2.2)
    (w : ℝ≥0∞) (n F : ℕ) (S : Finset (Ent gp core)) :
    gIT (hlT T c' t i I') w n F I S ≤ gIT (spT T i I') w n F I S := by
  rw [gIT_setPrep]
  unfold gIT
  simp only [hlT, Table.hit_Prep]
  rw [cindT_hlT T c' t i I' hc']
  have hσ : σIST (hlT T c' t i I') I S = σIST T I S := by
    funext j
    unfold σIST
    rw [selTT_hlT, ite_eq_right (Ne.symm hI)]
  rw [hσ, mul_assoc]
  exact mul_le_of_le_one_left zero_le (by split_ifs <;> simp)

/-- **The landing increase**: the `S ∋ c'` parts of the subset sums of the candidates on the
instance of `c'`, and of the instance terms. -/
noncomputable def DT (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) (c' : Ent gp core) : ℝ≥0∞ :=
  ∑ c ∈ E.erase c', powSum w ((E.erase c).erase c') (fun S => gCT T w n F c (insert c' S)) +
    (F : ℝ≥0∞) * (qInst gp * ∑ I, powSum w (E.erase c') (fun S => gIT T w n F I (insert c' S)))

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A landing hit on a candidate, averaged over the refill. -/
theorem landing_hitT_le (hc' : T.dig c' = some t.2.2) (hfr : T.Fresh c' t.2.2)
    {E : Finset (Ent gp core)} (hE : c' ∈ E) (_hi : T.Prep[i] = instOf t.2.2) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * (candSumTT (hlT T c' t i I') E w n F +
        (F : ℝ≥0∞) * avgAT (hlT T c' t i I') E w n F) ≤
      candSumTT T E w (n + 1) F + (F : ℝ≥0∞) * avgAT T E w (n + 1) F +
        DT T E w (n + 1) F c' := by
  unfold candSumTT avgAT DT
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hper : ∀ c ∈ E, ∑ I' : Inst gp, qInst gp * candTT (hlT T c' t i I') E w n F c ≤
      candTT T E w (n + 1) F c + if c ≠ c' then
        powSum w ((E.erase c).erase c') (fun S => gCT T w (n + 1) F c (insert c' S))
      else 0 := by
    intro c hcE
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
  have hcand : ∑ I' : Inst gp, ∑ c ∈ E, qInst gp * candTT (hlT T c' t i I') E w n F c ≤
      ∑ c ∈ E, candTT T E w (n + 1) F c +
        ∑ c ∈ E.erase c', powSum w ((E.erase c).erase c')
          (fun S => gCT T w (n + 1) F c (insert c' S)) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_ne']
  have hinst : ∑ I' : Inst gp, ∑ I, qInst gp * ((F : ℝ≥0∞) * (qInst gp *
      instAT (hlT T c' t i I') E w n F I)) ≤
      ∑ I, (F : ℝ≥0∞) * (qInst gp * instAT T E w (n + 1) F I) +
        ∑ I, (F : ℝ≥0∞) * (qInst gp * powSum w (E.erase c')
          (fun S => gIT T w (n + 1) F I (insert c' S))) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    have hpull : ∀ X : Inst gp → ℝ≥0∞, ∑ I' : Inst gp, qInst gp * ((F : ℝ≥0∞) * (qInst gp * X I')) =
        (F : ℝ≥0∞) * (qInst gp * ∑ I' : Inst gp, qInst gp * X I') := by
      intro X
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun I' _ => by ring
    rw [hpull, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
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
  calc _ ≤ _ := add_le_add hcand hinst
    _ = _ := by ring

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A landing hit on a recorded entry: nothing new is revealed. -/
theorem landing_rerecordT_le (hc' : T.dig c' = some t.2.2) (hnf : ¬ T.Fresh c' t.2.2)
    (ht : t ∈ T.Q) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I' : Inst gp, qInst gp * (candSumTT (hlT T c' t i I') E w n F +
        (F : ℝ≥0∞) * avgAT (hlT T c' t i I') E w n F) ≤
      candSumTT T E w (n + 1) F + (F : ℝ≥0∞) * avgAT T E w (n + 1) F := by
  have hnc : ∀ I, ¬ CandT T I c' := by
    rintro I ⟨y, hy, hfr, -⟩
    rw [hc'] at hy
    obtain rfl := Option.some_injective _ hy
    exact hnf hfr
  have hcind : ∀ (I' : Inst gp) I S, cindT (hlT T c' t i I') I S = cindT T I S := by
    intro I' I S
    refine cindT_congr I S fun c _ => ?_
    by_cases hc : c = c'
    · rw [hc]
      exact ⟨fun h => absurd h (not_candT_hlT_self T c' t i I' hc' I), fun h => absurd h (hnc I)⟩
    · exact candT_hlT_ne T c' t i I' I hc
  have hsel : ∀ (I' : Inst gp) I S j, selTT (hlT T c' t i I') I S j = selTT T I S j := by
    intro I' I S j
    exact selTT_hit_of_mem T ht i I' c' I S j
  have hfr : ∀ (I' : Inst gp) c y_c, (hlT T c' t i I').Fresh c y_c ↔ T.Fresh c y_c := by
    intro I' c y_c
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
  have hgC : ∀ (I' : Inst gp) c S,
      gCT (hlT T c' t i I') w n F c S = gCT (spT T i I') w n F c S := by
    intro I' c S
    rw [gCT_setPrep]
    unfold gCT
    simp only [hlT, Table.hit_dig, Table.hit_Prep]
    rcases hcc : T.dig c with _ | y_c
    · rfl
    · simp only
      have hσ : σST (hlT T c' t i I') S y_c = σST T S y_c := by
        funext j; unfold σST; rw [hsel]
      by_cases h : T.Fresh c y_c
      · rw [ite_eq_left ((hfr I' c y_c).2 h), ite_eq_left h, hcind, hσ]
      · rw [ite_eq_right (fun h' => h ((hfr I' c y_c).1 h')), ite_eq_right h]
  have hgI : ∀ (I' : Inst gp) I S,
      gIT (hlT T c' t i I') w n F I S = gIT (spT T i I') w n F I S := by
    intro I' I S
    rw [gIT_setPrep]
    unfold gIT
    simp only [hlT, Table.hit_Prep]
    have hσ : σIST (hlT T c' t i I') I S = σIST T I S := by
      funext j; unfold σIST; rw [hsel]
    rw [hcind, hσ]
  have hgC' : ∀ (I' : Inst gp) c,
      gCT (hlT T c' t i I') w n F c = gCT (spT T i I') w n F c :=
    fun I' c => funext (hgC I' c)
  have hgI' : ∀ (I' : Inst gp) I,
      gIT (hlT T c' t i I') w n F I = gIT (spT T i I') w n F I :=
    fun I' I => funext (hgI I' I)
  unfold candSumTT avgAT
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    unfold candTT
    simp_rw [hgC']
    rw [sum_mul_powSum]
    exact powSum_mono_g fun S _ => sum_qInst_gCT_setPrep T i w n F c S
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun I _ => ?_
    have hpull : ∀ X : Inst gp → ℝ≥0∞, ∑ I' : Inst gp, qInst gp * ((F : ℝ≥0∞) * (qInst gp * X I')) =
        (F : ℝ≥0∞) * (qInst gp * ∑ I' : Inst gp, qInst gp * X I') := by
      intro X
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun I' _ => by ring
    rw [hpull]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
    unfold instAT
    simp_rw [hgI']
    rw [sum_mul_powSum]
    exact powSum_mono_g fun S _ => sum_qInst_gIT_setPrep T i w n F I S

end landing

end SphincsG.ITSR.ITSRGRC.Proof.Union
