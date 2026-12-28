import SphincsG.ITSR.ITSRGRC.Proof.Union.Pot

/-!
# The law of a hidden-key lookup

For the potential, a lookup of an uncached pair `(R, M)` (`lookupH`) exposes each of the `h`
hidden points of `M` with probability `1/n`, where `n` is the number of unused keys of `M`, and
draws a fresh digest otherwise (`expect_lookupH`). The first fact is the symmetry of the uniform
injection: every slot of `A` is equally likely to be the image of a given item
(`sum_assignF_hit`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

/-! ### Symmetry of the uniform injection -/

section inj

variable {S : Type} [DecidableEq S] [Fintype S] [Nonempty S]

theorem sum_probOutput_assignF (A : Finset S) (h : ℕ) :
    ∑ κ : Fin h → S, Pr{let x ← assignF A h}[x = κ] = 1 := by
  have := OracleComp.tsum_prEvent_eq_one (assignF A h)
  rwa [tsum_fintype] at this

omit [Fintype S] [Nonempty S] in
theorem valid_swap_comp (A : Finset S) {R R' : S} (hR : R ∈ A) (hR' : R' ∈ A) {h : ℕ}
    (κ : Fin h → S) : Valid A (Equiv.swap R R' ∘ κ) ↔ Valid A κ := by
  unfold Valid
  constructor
  · rintro ⟨hinj, hmem⟩
    refine ⟨fun a b hab => hinj (by simp [hab]), fun i => ?_⟩
    have := hmem i
    simp only [Function.comp_apply] at this
    by_cases h1 : κ i = R
    · rw [h1]; exact hR
    · by_cases h2 : κ i = R'
      · rw [h2]; exact hR'
      · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2] at this
  · rintro ⟨hinj, hmem⟩
    refine ⟨fun a b hab => hinj ((Equiv.swap R R').injective hab), fun i => ?_⟩
    simp only [Function.comp_apply]
    by_cases h1 : κ i = R
    · rw [h1, Equiv.swap_apply_left]; exact hR'
    · by_cases h2 : κ i = R'
      · rw [h2, Equiv.swap_apply_right]; exact hR
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hmem i

/-- The probability that item `j` is assigned a given slot of `A` is `1 / |A|`. -/
theorem sum_assignF_hit (A : Finset S) {h : ℕ} (hh : h ≤ A.card) (j : Fin h) {R : S} (hR : R ∈ A) :
    ∑ κ : Fin h → S, Pr{let x ← assignF A h}[x = κ] * (if κ j = R then 1 else 0) = (A.card : ℝ≥0∞)⁻¹ := by
  -- the value does not depend on the slot
  set f : S → ℝ≥0∞ := fun R => ∑ κ : Fin h → S, Pr{let x ← assignF A h}[x = κ] * (if κ j = R then 1 else 0)
    with hf
  have hconst : ∀ R' ∈ A, f R' = f R := by
    intro R' hR'
    simp only [hf]
    rw [← Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.swap R R') _ _ (fun κ => rfl)]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hκ : (Equiv.piCongrRight fun _ : Fin h => Equiv.swap R R') κ = Equiv.swap R R' ∘ κ := rfl
    rw [hκ, probOutput_assignF A h hh, probOutput_assignF A h hh,
      if_congr (valid_swap_comp A hR hR' κ) rfl rfl]
    congr 1
    simp only [Function.comp_apply]
    by_cases h1 : κ j = R
    · simp [h1]
    · by_cases h2 : κ j = R'
      · have hne : R ≠ R' := fun h => h1 (h2.trans h.symm)
        simp [h2,hne, Ne.symm hne]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  -- the values over the slots sum to one
  have htot : ∑ R' ∈ A, f R' = 1 := by
    simp only [hf]
    rw [Finset.sum_comm]
    have hrow : ∀ κ : Fin h → S,
        ∑ R' ∈ A, Pr{let x ← assignF A h}[x = κ] * (if κ j = R' then 1 else 0) = Pr{let x ← assignF A h}[x = κ] := by
      intro κ
      rw [← Finset.mul_sum, Finset.sum_ite_eq]
      by_cases hv : Valid A κ
      · rw [ite_eq_left (hv.2 j), mul_one]
      · rw [probOutput_assignF A h hh, ite_eq_right hv, zero_mul]
    simp_rw [hrow]
    exact sum_probOutput_assignF A h
  have hcard : (A.card : ℝ≥0∞) * f R = 1 := by
    rw [← htot, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hA : (A.card : ℝ≥0∞) ≠ 0 := by
    have : 0 < A.card := Finset.card_pos.2 ⟨R, hR⟩
    exact_mod_cast this.ne'
  calc f R = (A.card : ℝ≥0∞)⁻¹ * ((A.card : ℝ≥0∞) * f R) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hA (natCast_ne_top _), one_mul]
    _ = (A.card : ℝ≥0∞)⁻¹ := by rw [hcard, mul_one]

/-- The probability that no item is assigned the slot `R`. -/
theorem sum_assignF_miss (A : Finset S) {h : ℕ} (hh : h ≤ A.card) {R : S} (hR : R ∈ A) :
    ∑ κ : Fin h → S, Pr{let x ← assignF A h}[x = κ] * (if ∀ j, κ j ≠ R then 1 else 0) =
      1 - (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹ := by
  have hsplit : ∀ κ : Fin h → S, Valid A κ →
      (if ∀ j, κ j ≠ R then (1 : ℝ≥0∞) else 0) + ∑ j : Fin h, (if κ j = R then 1 else 0) = 1 := by
    intro κ hv
    by_cases hall : ∀ j, κ j ≠ R
    · rw [ite_eq_left hall, Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hall j)], add_zero]
    · rw [ite_eq_right hall, zero_add]
      push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by
        rw [ite_eq_right]; intro hj'; exact hj (hv.1 (hj'.trans hj₀.symm)))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left hj₀]
  have hsum : ∑ κ : Fin h → S, Pr{let x ← assignF A h}[x = κ] * (if ∀ j, κ j ≠ R then 1 else 0) +
      (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹ = 1 := by
    have h2 : (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹ =
        ∑ κ : Fin h → S, Pr{let x ← assignF A h}[x = κ] * ∑ j : Fin h, (if κ j = R then 1 else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [sum_assignF_hit A hh _ hR]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h2, ← Finset.sum_add_distrib]
    have hrow : ∀ κ : Fin h → S,
        Pr{let x ← assignF A h}[x = κ] * (if ∀ j, κ j ≠ R then 1 else 0) +
          Pr{let x ← assignF A h}[x = κ] * ∑ j : Fin h, (if κ j = R then 1 else 0) =
        Pr{let x ← assignF A h}[x = κ] := by
      intro κ
      by_cases hv : Valid A κ
      · rw [← mul_add, hsplit κ hv, mul_one]
      · rw [probOutput_assignF A h hh, ite_eq_right hv, zero_mul, zero_mul, zero_add]
    simp_rw [hrow]
    exact sum_probOutput_assignF A h
  exact (ENNReal.eq_sub_of_add_eq (by
    have : (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹ ≤ 1 := by
      have hA : (A.card : ℝ≥0∞) ≠ 0 := by
        have : 0 < A.card := Finset.card_pos.2 ⟨R, hR⟩
        exact_mod_cast this.ne'
      calc (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹ ≤ (A.card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hh) zero_le
        _ = 1 := ENNReal.mul_inv_cancel hA (natCast_ne_top _)
    exact ne_top_of_le_ne_top one_ne_top this) hsum)

end inj

/-! ### The lookup law -/

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The hidden points listed by `hiddenIdx` are valid indices of hidden points of `M`. -/
theorem hiddenIdx_spec (pts : List (HPt gp core)) (M : HmsgInput core) (j : Fin (hiddenIdx pts M).length) :
    ∃ p, pts[(hiddenIdx pts M).get j]? = some p ∧ p.M = M ∧ p.hidden := by
  have hmem : (hiddenIdx pts M).get j ∈ hiddenIdx pts M := List.get_mem _ _
  have hmem' : (hiddenIdx pts M).get j ∈ (List.range pts.length).filter fun i =>
      decide (∃ p, pts[i]? = some p ∧ p.M = M ∧ p.hidden) := hmem
  rw [List.mem_filter] at hmem'
  simpa using hmem'.2

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem find?_eq_some_of_valid {h : ℕ} {κ : Fin h → core.Y} (hκ : Function.Injective κ)
    (j : Fin h) (R : core.Y) (hj : κ j = R) :
    (List.finRange h).find? (fun j' => decide (κ j' = R)) = some j := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [hj], j.val, by simp, by simp, fun j' hj' => ?_⟩
  simp only [List.getElem_finRange, Fin.cast_mk, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not]
  intro heq
  have := hκ (heq.trans hj.symm)
  rw [Fin.ext_iff] at this
  simp only at this
  omega

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem find?_eq_none_of_miss {h : ℕ} {κ : Fin h → core.Y} (R : core.Y) (hall : ∀ j, κ j ≠ R) :
    (List.finRange h).find? (fun j' => decide (κ j' = R)) = none := by
  rw [List.find?_eq_none]
  intro j _
  exact fun h' => hall j (of_decide_eq_true h')

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
/-- **The lookup law.** On an uncached pair, each hidden point of `M` is exposed with probability
`1/n`, and a fresh digest is drawn with the complementary probability. -/
theorem expect_lookupH (d : HState core) (R : core.Y) (M : HmsgInput core) (hv : visDig d R M = none)
    (hh : (hiddenIdx d.pts M).length ≤ (unusedKeys d M).card) (g : Lookup gp core × HState core → ℝ≥0∞) :
    expect ((lookupH core R M).run d) g =
      ∑ j : Fin (hiddenIdx d.pts M).length, ((unusedKeys d M).card : ℝ≥0∞)⁻¹ *
          g (.hidden ((hiddenIdx d.pts M).get j)
            (Option.elim (d.pts[(hiddenIdx d.pts M).get j]?) default HPt.y), d) +
        (1 - ((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹) *
          expect ($ᵗ Dig gp) (fun y => g (.fresh y, d)) := by
  have hR : R ∈ unusedKeys d M := by
    simp [unusedKeys, usedKeys, hv]
  set A := unusedKeys d M with hA
  -- the right-hand side as a sum over the injection
  have hRHS : ∑ j : Fin (hiddenIdx d.pts M).length, (A.card : ℝ≥0∞)⁻¹ *
        g (.hidden ((hiddenIdx d.pts M).get j)
          (Option.elim (d.pts[(hiddenIdx d.pts M).get j]?) default HPt.y), d) +
      (1 - ((hiddenIdx d.pts M).length : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) *
        expect ($ᵗ Dig gp) (fun y => g (.fresh y, d)) =
      ∑ κ : Fin (hiddenIdx d.pts M).length → core.Y,
        (∑ j : Fin (hiddenIdx d.pts M).length,
            Pr{let x ← assignF A (hiddenIdx d.pts M).length}[x = κ] * (if κ j = R then 1 else 0) *
            g (.hidden ((hiddenIdx d.pts M).get j)
              (Option.elim (d.pts[(hiddenIdx d.pts M).get j]?) default HPt.y), d) +
          Pr{let x ← assignF A (hiddenIdx d.pts M).length}[x = κ] * (if ∀ j, κ j ≠ R then 1 else 0) *
            expect ($ᵗ Dig gp) (fun y => g (.fresh y, d))) := by
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, sum_assignF_miss A hh hR]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, sum_assignF_hit A hh j hR]
  rw [hRHS]
  unfold lookupH
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hv, liftM_run_StateT', bind_assoc,
    liftM_self]
  rw [expect_bind, expect, tsum_fintype]
  refine Finset.sum_congr rfl fun κ _ => ?_
  by_cases hκ : Valid A κ
  · by_cases hex : ∃ j, κ j = R
    · obtain ⟨j, hj⟩ := hex
      have hfind := find?_eq_some_of_valid hκ.1 j R hj
      obtain ⟨p, hp, -, -⟩ := hiddenIdx_spec d.pts M j
      simp only [hfind, hp, StateT.run_pure, expect_pure]
      rw [Finset.sum_eq_single j (fun j' _ hj' => by
          rw [ite_eq_right, mul_zero, zero_mul]
          intro h'
          exact hj' (hκ.1 (h'.trans hj.symm)))
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [ite_eq_left hj, mul_one, ite_eq_right (fun hall => hall j hj), mul_zero, zero_mul, add_zero, hp]
      rfl
    · push Not at hex
      have hfind := find?_eq_none_of_miss R hex
      simp only [hfind, StateT.run_bind, liftM_run_StateT', StateT.run_pure, bind_assoc, pure_bind,
        liftM_self, expect_bind, expect_pure]
      rw [Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hex j), mul_zero, zero_mul], zero_add,
        ite_eq_left hex, mul_one]
  · rw [probOutput_assignF A _ hh, ite_eq_right hκ]
    simp

end SphincsG.ITSR.ITSRGRC.Proof.Union
