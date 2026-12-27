import SphincsG.ITSR.ITSRGRC.Proof.Union.Table
import SphincsG.ITSR.ITSRGRC.Proof.Rom.Fresh

/-!
# A fresh entry of the table

The port of `Rom/Fresh.lean` to the entry table: adding a fresh entry `e` with digest `y` adds
`e` to the entries. Its effect on the candidate and instance pieces, pointwise in `y`, is bounded
by explicit functions of the digest's instance and leaves (`newCandBoundT`); averaging over a
uniform digest gives the pieces at `F + 1` future candidates (`sum_newCandBoundT`), and the
new entry's own term averages to `avgAT` (`sum_instAxT`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-- The sum of the candidate terms over the entries. -/
noncomputable def candSumTT (T : Table gp core) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) :
    ℝ≥0∞ :=
  ∑ e ∈ E, candTT T E w n F e

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candSumTT_mono (T : Table gp core) (E : Finset (Ent gp core)) {w w' : ℝ≥0∞} (hw : w ≤ w')
    {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') :
    candSumTT T E w n F ≤ candSumTT T E w' n' F' :=
  Finset.sum_le_sum fun e _ => candTT_mono T E hw hn hF e

/-! ### Selection vectors with one more leaf vector -/

/-- `σST` with the leaf vector `ℓ` also selected. -/
noncomputable def σSxT (T : Table gp core) (S : Finset (Ent gp core))
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (y : Dig gp) (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  if leafAt y j ∈ insert (ℓ j) (selTT T (instOf y) S j) then 1 else 0

/-- `σIST` with the leaf vector `ℓ` also selected. -/
noncomputable def σISxT (T : Table gp core) (I : Inst gp) (S : Finset (Ent gp core))
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  ((insert (ℓ j) (selTT T I S j)).card : ℝ≥0∞) * pLeaf gp

/-- The selection indicators of a fresh digest with leaves `ℓ` on instance `I`. -/
noncomputable def σnewT (T : Table gp core) (I : Inst gp) (S : Finset (Ent gp core))
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  if ℓ j ∈ selTT T I S j then 1 else 0

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_Fterm_σSxT (T : Table gp core) (S : Finset (Ent gp core)) (y : Dig gp) (u n : ℕ)
    (x : ℝ≥0∞) (F : ℕ) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        Fterm (pLeaf gp) (qInst gp) (σSxT T S ℓ y) u n x F =
      Fterm (pLeaf gp) (qInst gp) (σST T S y) (u + 1) n x F :=
  Fterm_expect (fun _ => pLeaf gp) sum_pLeaf (σST T S y)
    (fun j v => if leafAt y j ∈ insert v (selTT T (instOf y) S j) then 1 else 0)
    (fun _j _v => ite_mem_le_one _ _) (fun _j => sum_indicator_insert _ _) u n x F

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_Fterm_σISxT (T : Table gp core) (I : Inst gp) (S : Finset (Ent gp core)) (u n : ℕ)
    (x : ℝ≥0∞) (F : ℕ) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        Fterm (pLeaf gp) (qInst gp) (σISxT T I S ℓ) u n x F =
      Fterm (pLeaf gp) (qInst gp) (σIST T I S) (u + 1) n x F :=
  Fterm_expect (fun _ => pLeaf gp) sum_pLeaf (σIST T I S)
    (fun j v => ((insert v (selTT T I S j)).card : ℝ≥0∞) * pLeaf gp)
    (fun _j _v => card_mul_pLeaf_le_one _) (fun _j => sum_revealed_insert _) u n x F

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_Fterm_σnewT (T : Table gp core) (I : Inst gp) (S : Finset (Ent gp core)) (u n : ℕ)
    (x : ℝ≥0∞) (F : ℕ) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        Fterm (pLeaf gp) (qInst gp) (σnewT T I S ℓ) u n x F =
      Fterm (pLeaf gp) (qInst gp) (σIST T I S) u n x F :=
  Fterm_expect_one (fun _ => pLeaf gp) sum_pLeaf (σIST T I S)
    (fun j v => if v ∈ selTT T I S j then 1 else 0) (fun _j _v => ite_mem_le_one _ _)
    (fun _j => sum_indicator_mem _) u n x F

/-! ### Shifted weights -/

/-- `gCT` with one more presence. -/
noncomputable def gCpT (T : Table gp core) (w : ℝ≥0∞) (n F : ℕ) (e : Ent gp core)
    (S : Finset (Ent gp core)) : ℝ≥0∞ :=
  match T.dig e with
  | some y =>
      if T.Fresh e y then
        cindT T (instOf y) S *
          Fterm (pLeaf gp) (qInst gp) (σST T S y) (uCount T.Prep (instOf y) + 1) n (xw gp w) F
      else 0
  | none => 0

/-- `gIT` with one more presence. -/
noncomputable def gIpT (T : Table gp core) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (Ent gp core)) : ℝ≥0∞ :=
  cindT T I S * Fterm (pLeaf gp) (qInst gp) (σIST T I S) (uCount T.Prep I + 1) n (xw gp w) F

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem gCT_add_gCpT (T : Table gp core) (w : ℝ≥0∞) (n F : ℕ) (e : Ent gp core)
    (S : Finset (Ent gp core)) :
    gCT T w n F e S + xw gp w * gCpT T w n F e S = gCT T w n (F + 1) e S := by
  unfold gCT gCpT
  rcases h : T.dig e with _ | y
  · simp
  · simp only
    split_ifs
    · rw [Fterm_succ]; ring
    · simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem gIT_add_gIpT (T : Table gp core) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (Ent gp core)) :
    gIT T w n F I S + xw gp w * gIpT T w n F I S = gIT T w n (F + 1) I S := by
  unfold gIT gIpT
  rw [Fterm_succ]; ring

/-! ### The table after adding a fresh entry -/

section fresh

variable (T : Table gp core) (e : Ent gp core) (y : Dig gp)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cindT_add (I : Inst gp) {S : Finset (Ent gp core)} (hS : e ∉ S) :
    cindT (T.add e y) I S = cindT T I S :=
  cindT_congr I S fun _c hc => candT_add_ne T e y I fun h => hS (h ▸ hc)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selTT_add (I : Inst gp) {S : Finset (Ent gp core)} (hS : e ∉ S)
    (j : Fin gp.params.toParams.k) : selTT (T.add e y) I S j = selTT T I S j :=
  selTT_congr (T := T) (T' := T.add e y) I S rfl
    (fun _c hc => Table.add_dig_ne T e y fun h => hS (h ▸ hc)) j

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selTT_add_insert (I : Inst gp) {S : Finset (Ent gp core)} (hS : e ∉ S)
    (j : Fin gp.params.toParams.k) :
    selTT (T.add e y) I (insert e S) j = insert (leafAt y j) (selTT T I S j) := by
  rw [selTT_insert (T.add e y) I (Table.add_dig_self T e y), selTT_add T e y I hS]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem σST_add (y_c : Dig gp) {S : Finset (Ent gp core)} (hS : e ∉ S) :
    σST (T.add e y) S y_c = σST T S y_c := by
  funext j; unfold σST; rw [selTT_add T e y _ hS]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem σST_add_insert (y_c : Dig gp) {S : Finset (Ent gp core)} (hS : e ∉ S) :
    σST (T.add e y) (insert e S) y_c = σSxT T S (leafVec y) y_c := by
  funext j; unfold σST σSxT; rw [selTT_add_insert T e y _ hS]; rfl

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem σIST_add (I : Inst gp) {S : Finset (Ent gp core)} (hS : e ∉ S) :
    σIST (T.add e y) I S = σIST T I S := by
  funext j; unfold σIST; rw [selTT_add T e y I hS]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem σIST_add_insert (I : Inst gp) {S : Finset (Ent gp core)} (hS : e ∉ S) :
    σIST (T.add e y) I (insert e S) = σISxT T I S (leafVec y) := by
  funext j; unfold σIST σISxT; rw [selTT_add_insert T e y I hS]; rfl

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cindT_add_insert (I : Inst gp) {S : Finset (Ent gp core)} (hS : e ∉ S) :
    cindT (T.add e y) I (insert e S) ≤ (if instOf y = I then 1 else 0) * cindT T I S := by
  rw [cindT_insert, cindT_add T e y I hS]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  by_cases h : CandT (T.add e y) I e
  · rw [ite_eq_left h, ite_eq_left ((candT_add_self T e y I).1 h).2]
  · rw [ite_eq_right h]; exact zero_le

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gCT_add_of_notMem {c : Ent gp core} (hc : c ≠ e) (w : ℝ≥0∞) (n F : ℕ)
    {S : Finset (Ent gp core)} (hS : e ∉ S) :
    gCT (T.add e y) w n F c S = gCT T w n F c S := by
  unfold gCT
  rw [Table.add_dig_ne T e y hc]
  rcases hc' : T.dig c with _ | y_c
  · rfl
  · simp only [Table.add_Prep, Table.fresh_add]
    split_ifs
    · rw [cindT_add T e y _ hS, σST_add T e y _ hS]
    · rfl

/-- The weight of candidate `c` on a subset extended by the new leaf vector `ℓ`. -/
noncomputable def gCxT (T : Table gp core) (w : ℝ≥0∞) (n F : ℕ)
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (c : Ent gp core) (S : Finset (Ent gp core)) : ℝ≥0∞ :=
  match T.dig c with
  | some y_c =>
      if T.Fresh c y_c then
        cindT T (instOf y_c) S *
          Fterm (pLeaf gp) (qInst gp) (σSxT T S ℓ y_c) (uCount T.Prep (instOf y_c)) n (xw gp w) F
      else 0
  | none => 0

/-- Whether the digest of `c` has instance `I₀`. -/
noncomputable def instIndT (T : Table gp core) (I₀ : Inst gp) (c : Ent gp core) : ℝ≥0∞ :=
  match T.dig c with
  | some y_c => if instOf y_c = I₀ then 1 else 0
  | none => 0

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem sum_qInst_instIndT (c : Ent gp core) :
    ∑ I₀ : Inst gp, qInst gp * instIndT T I₀ c ≤ qInst gp := by
  unfold instIndT
  rcases h : T.dig c with _ | y_c
  · simp
  · simp only
    rw [Finset.sum_eq_single_of_mem
      (f := fun I₀ : Inst gp => qInst gp * if instOf y_c = I₀ then (1 : ℝ≥0∞) else 0)
      (instOf y_c) (Finset.mem_univ _) (fun I₀ _ hI₀ => by
        show qInst gp * (if instOf y_c = I₀ then (1 : ℝ≥0∞) else 0) = 0
        rw [ite_eq_right (Ne.symm hI₀), mul_zero])]
    simp

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gCT_add_insert {c : Ent gp core} (hc : c ≠ e) (w : ℝ≥0∞) (n F : ℕ)
    {S : Finset (Ent gp core)} (hS : e ∉ S) :
    gCT (T.add e y) w n F c (insert e S) ≤
      instIndT T (instOf y) c * gCxT T w n F (leafVec y) c S := by
  unfold gCT gCxT instIndT
  rw [Table.add_dig_ne T e y hc]
  rcases hc' : T.dig c with _ | y_c
  · simp
  · simp only [Table.add_Prep, Table.fresh_add]
    by_cases hfr : T.Fresh c y_c
    · rw [ite_eq_left hfr, ite_eq_left hfr, σST_add_insert T e y y_c hS]
      by_cases hI : instOf y_c = instOf y
      · rw [ite_eq_left hI, one_mul]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        refine (cindT_add_insert T e y _ hS).trans (le_of_eq ?_)
        rw [ite_eq_left hI.symm, one_mul]
      · rw [ite_eq_right hI, zero_mul]
        refine le_trans (mul_le_mul_of_nonneg_right (cindT_add_insert T e y _ hS) zero_le) ?_
        rw [ite_eq_right (Ne.symm hI), zero_mul, zero_mul]
    · rw [ite_eq_right hfr, ite_eq_right hfr, mul_zero]

/-- The pieces of the bound on a fresh digest with instance `I₀` and leaves `ℓ`. -/
noncomputable def candTxT (T : Table gp core) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ)
    (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (c : Ent gp core) : ℝ≥0∞ :=
  w * powSum w (E.erase c) fun S => instIndT T I₀ c * gCxT T w n F ℓ c S

noncomputable def instAxT (T : Table gp core) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ)
    (I₀ : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) : ℝ≥0∞ :=
  powSum w E fun S =>
    cindT T I₀ S * Fterm (pLeaf gp) (qInst gp) (σnewT T I₀ S ℓ) (uCount T.Prep I₀) n (xw gp w) F

noncomputable def instApT (T : Table gp core) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ)
    (I : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) : ℝ≥0∞ :=
  powSum w E fun S =>
    cindT T I S * Fterm (pLeaf gp) (qInst gp) (σISxT T I S ℓ) (uCount T.Prep I) n (xw gp w) F

variable {E : Finset (Ent gp core)}

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- An old candidate's term in the new table. -/
theorem candTT_add_le (hE : e ∉ E) (w : ℝ≥0∞) (n F : ℕ) {c : Ent gp core} (hc : c ∈ E) :
    candTT (T.add e y) (insert e E) w n F c ≤
      candTT T E w n F c + candTxT T E w n F (instOf y) (leafVec y) c := by
  have hne : c ≠ e := fun h => hE (h ▸ hc)
  have hnot : e ∉ E.erase c := fun h => hE (Finset.mem_of_mem_erase h)
  unfold candTT candTxT
  rw [Finset.erase_insert_of_ne (Ne.symm hne), powSum_insert hnot]
  refine add_le_add (le_of_eq (powSum_congr fun S hS => ?_)) (mul_le_mul_of_nonneg_left
    (powSum_mono_g fun S hS => ?_) zero_le)
  · exact gCT_add_of_notMem T e y hne w n F fun h => hnot (hS h)
  · exact gCT_add_insert T e y hne w n F fun h => hnot (hS h)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The new candidate's term. -/
theorem candTT_add_self_le (hE : e ∉ E) (w : ℝ≥0∞) (n F : ℕ) :
    candTT (T.add e y) (insert e E) w n F e ≤ instAxT T E w n F (instOf y) (leafVec y) := by
  unfold candTT instAxT
  rw [Finset.erase_insert hE]
  refine powSum_mono_g fun S hS => ?_
  have hS' : e ∉ S := fun h => hE (hS h)
  unfold gCT
  rw [Table.add_dig_self]
  simp only [Table.add_Prep, Table.fresh_add]
  split_ifs
  · rw [cindT_add T e y _ hS', σST_add T e y _ hS']
    exact le_of_eq rfl
  · exact zero_le

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- An instance term in the new table. -/
theorem instAT_add_le (hE : e ∉ E) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    instAT (T.add e y) (insert e E) w n F I ≤
      instAT T E w n F I +
        (if instOf y = I then 1 else 0) * w * instApT T E w n F I (leafVec y) := by
  unfold instAT instApT
  rw [powSum_insert hE]
  refine add_le_add (le_of_eq (powSum_congr fun S hS => ?_)) ?_
  · have hS' : e ∉ S := fun h => hE (hS h)
    unfold gIT
    rw [cindT_add T e y I hS', σIST_add T e y I hS']
    rfl
  · calc w * powSum w E (fun S => gIT (T.add e y) w n F I (insert e S))
        ≤ w * powSum w E (fun S => (if instOf y = I then 1 else 0) *
            (cindT T I S * Fterm (pLeaf gp) (qInst gp) (σISxT T I S (leafVec y))
              (uCount T.Prep I) n (xw gp w) F)) := by
          refine mul_le_mul_of_nonneg_left (powSum_mono_g fun S hS => ?_) zero_le
          have hS' : e ∉ S := fun h => hE (hS h)
          unfold gIT
          rw [σIST_add_insert T e y I hS', ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (cindT_add_insert T e y I hS') zero_le
      _ = _ := by rw [powSum_mul_left]; ring

/-! ### Averaging over the digest -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_candTxT (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) (c : Ent gp core) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        candTxT T E w n F I₀ ℓ c =
      w * (instIndT T I₀ c * powSum w (E.erase c) (gCpT T w n F c)) := by
  unfold candTxT
  have h1 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        (w * powSum w (E.erase c) fun S => instIndT T I₀ c * gCxT T w n F ℓ c S) =
      w * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        powSum w (E.erase c) fun S => instIndT T I₀ c * gCxT T w n F ℓ c S) := by
    intro ℓ; ring
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_mul_powSum,
    ← powSum_mul_left w (instIndT T I₀ c) (E.erase c) (gCpT T w n F c)]
  congr 1
  refine powSum_congr fun S _ => ?_
  have h2 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * (instIndT T I₀ c * gCxT T w n F ℓ c S) =
      instIndT T I₀ c * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) * gCxT T w n F ℓ c S) := by
    intro ℓ; ring
  simp_rw [h2]
  rw [← Finset.mul_sum]
  congr 1
  unfold gCxT gCpT
  rcases hc : T.dig c with _ | y_c
  · simp
  · simp only
    split_ifs
    · have h3 : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
          (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * (cindT T (instOf y_c) S *
            Fterm (pLeaf gp) (qInst gp) (σSxT T S ℓ y_c) (uCount T.Prep (instOf y_c)) n (xw gp w) F) =
          cindT T (instOf y_c) S * ((∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
            Fterm (pLeaf gp) (qInst gp) (σSxT T S ℓ y_c) (uCount T.Prep (instOf y_c)) n (xw gp w) F) := by
        intro ℓ; ring
      simp_rw [h3]
      rw [← Finset.mul_sum, sum_Fterm_σSxT]
    · simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_instAxT (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        instAxT T E w n F I₀ ℓ = instAT T E w n F I₀ := by
  unfold instAxT instAT
  rw [sum_mul_powSum]
  refine powSum_congr fun S _ => ?_
  unfold gIT
  simp_rw [← mul_assoc, mul_comm _ (cindT T I₀ S), mul_assoc]
  rw [← Finset.mul_sum, sum_Fterm_σnewT]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] [SampleableType (Bytes gp.params.m)] in
theorem sum_instApT (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        instApT T E w n F I ℓ = powSum w E (gIpT T w n F I) := by
  unfold instApT
  rw [sum_mul_powSum]
  refine powSum_congr fun S _ => ?_
  unfold gIpT
  simp_rw [← mul_assoc, mul_comm _ (cindT T I S), mul_assoc]
  rw [← Finset.mul_sum, sum_Fterm_σISxT]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The candidate Pascal step at the level of terms. -/
theorem candTT_add_gCpT (w : ℝ≥0∞) (n F : ℕ) (c : Ent gp core) :
    candTT T E w n F c + xw gp w * powSum w (E.erase c) (gCpT T w n F c) =
      candTT T E w n (F + 1) c := by
  unfold candTT
  rw [← powSum_mul_left, ← powSum_add]
  exact powSum_congr fun S _ => gCT_add_gCpT T w n F c S

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem instAT_add_gIpT (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    instAT T E w n F I + xw gp w * powSum w E (gIpT T w n F I) = instAT T E w n (F + 1) I := by
  unfold instAT
  rw [← powSum_mul_left, ← powSum_add]
  exact powSum_congr fun S _ => gIT_add_gIpT T w n F I S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The average over the leaves of the other candidates' increase, as a function of the
instance; and the Pascal payment. -/
theorem sum_qInst_candTxT_avg (w : ℝ≥0∞) (n F : ℕ) (c : Ent gp core) :
    ∑ I₀ : Inst gp, qInst gp * (candTT T E w n F c +
        w * (instIndT T I₀ c * powSum w (E.erase c) (gCpT T w n F c))) ≤
      candTT T E w n (F + 1) c := by
  rw [← candTT_add_gCpT T w n F c]
  have : ∀ I₀ : Inst gp, qInst gp * (candTT T E w n F c +
      w * (instIndT T I₀ c * powSum w (E.erase c) (gCpT T w n F c))) =
      qInst gp * candTT T E w n F c +
        (qInst gp * instIndT T I₀ c) * (w * powSum w (E.erase c) (gCpT T w n F c)) := by
    intro I₀; ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_qInst, one_mul, ← Finset.sum_mul]
  refine add_le_add le_rfl ?_
  rw [xw, mul_assoc]
  exact mul_le_mul_of_nonneg_right (sum_qInst_instIndT T c) zero_le

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The averaged instance pieces at `F + 1`. -/
theorem sum_qInst_instA_pieces (w : ℝ≥0∞) (n F : ℕ) :
    ∑ I₀ : Inst gp, qInst gp * (qInst gp * ∑ I, (instAT T E w n F I +
      (if I₀ = I then 1 else 0) * w * powSum w E (gIpT T w n F I))) =
      avgAT T E w n (F + 1) := by
  have hin : ∀ I₀ : Inst gp, qInst gp * ∑ I, (instAT T E w n F I +
      (if I₀ = I then 1 else 0) * w * powSum w E (gIpT T w n F I)) =
      qInst gp * ∑ I, instAT T E w n F I + qInst gp * (w * powSum w E (gIpT T w n F I₀)) := by
    intro I₀
    rw [Finset.sum_add_distrib, mul_add]
    congr 2
    simp_rw [mul_assoc, boole_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  simp_rw [hin, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_qInst, one_mul]
  have : ∀ I₀ : Inst gp, qInst gp * (qInst gp * (w * powSum w E (gIpT T w n F I₀))) =
      qInst gp * (xw gp w * powSum w E (gIpT T w n F I₀)) := by
    intro I₀; rw [xw]; ring
  simp_rw [this]
  unfold avgAT
  rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun I _ => instAT_add_gIpT T w n F I

end fresh

end SphincsG.ITSR.ITSRGRC.Proof.Union
