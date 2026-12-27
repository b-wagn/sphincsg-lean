import SphincsG.ITSR.ITSRGRC.Proof.Union.Injection

/-!
# More laws of uniform injections

The identities on `assignF` the kernel commutation (`Hop.lean`) needs besides
`sum_assignF_expose`:

* `sum_assignF_hit`: a fixed item lands on a fixed slot with probability `1 / |A|`;
* `sum_assignF_avoid`: conditioned on avoiding the slot `R`, the injection is uniform into
  `A ∖ {R}`, the avoiding probability being `(|A| - h) / |A|`;
* `sum_assignF_snoc`: an injection of `h` items followed by a uniform element of `S` landing in
  the free part of `A` is an injection of `h + 1` items, with probability `(|A| - h) / |S|`.
-/

open OracleComp OracleSpec ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

variable {S : Type} [DecidableEq S] [Fintype S] [Nonempty S]

theorem sum_probOutput_assignF' (A : Finset S) (h : ℕ) :
    ∑ κ : Fin h → S, Pr{let x ← assignF A h}[x = κ] = 1 := by
  have := OracleComp.tsum_prEvent_eq_one (assignF A h)
  rwa [tsum_fintype] at this

theorem valid_of_mem_support_assignF (A : Finset S) {h : ℕ} (hh : h ≤ A.card) {κ : Fin h → S}
    (hκ : κ ∈ support (assignF A h)) : Valid A κ := by
  by_contra hv
  have := (OracleComp.prEvent_pos_iff (assignF A h) (· = κ)).2 ⟨κ, hκ, rfl⟩
  rw [probOutput_assignF A h hh κ, ite_eq_right hv] at this
  exact lt_irrefl _ this

omit [Fintype S] [Nonempty S] in
/-- A valid injection of `|A|` items uses every slot. -/
theorem used_eq_of_valid_card {A : Finset S} {κ : Fin A.card → S} (hκ : Valid A κ) : used κ = A :=
  Finset.eq_of_subset_of_card_le (used_subset_of_valid hκ) (by rw [card_used_of_injective hκ.1])

/-- **A fixed item lands on a fixed slot with probability `1 / |A|`.** -/
theorem sum_assignF_hit' (A : Finset S) (h : ℕ) (hh : h + 1 ≤ A.card) (j : Fin (h + 1)) (R : S)
    (hR : R ∈ A) :
    ∑ κ : Fin (h + 1) → S, Pr{let x ← assignF A (h + 1)}[x = κ] * (if κ j = R then 1 else 0) =
      (A.card : ℝ≥0∞)⁻¹ := by
  have := sum_assignF_expose A h hh j R hR (fun _ => 1)
  simp only [mul_one] at this
  rw [sum_probOutput_assignF', mul_one] at this
  exact this

theorem descFactorial_mul_sub (n h : ℕ) (hh : h ≤ n) (hn : 1 ≤ n) :
    n.descFactorial h * (n - h) = n * (n - 1).descFactorial h := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, mul_comm, ← Nat.descFactorial_succ, Nat.succ_descFactorial_succ]

theorem descFactorial_ne_zero' {n h : ℕ} (hh : h ≤ n) : (n.descFactorial h : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 hh))

/-- The arithmetic of `sum_assignF_avoid`. -/
theorem inv_descFactorial_eq (n h : ℕ) (hh : h + 1 ≤ n) :
    (n.descFactorial h : ℝ≥0∞)⁻¹ =
      ((n - h : ℕ) : ℝ≥0∞) / n * ((n - 1).descFactorial h : ℝ≥0∞)⁻¹ := by
  have hmul := descFactorial_mul_sub n h (by omega) (by omega)
  have hsub : ((n - h : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n - h ≠ 0 by omega)
  rw [div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv (Or.inr (natCast_ne_top _))
    (Or.inl (natCast_ne_top _)), ← Nat.cast_mul, ← hmul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (natCast_ne_top _)) (Or.inl (natCast_ne_top _)), mul_comm,
    mul_assoc, ENNReal.inv_mul_cancel hsub (natCast_ne_top _), mul_one]

/-- **Conditioned on avoiding `R`, an injection is uniform into `A ∖ {R}`.** -/
theorem sum_assignF_avoid (A : Finset S) (h : ℕ) (hh : h ≤ A.card) (R : S) (hR : R ∈ A)
    (g : (Fin h → S) → ℝ≥0∞) :
    ∑ κ : Fin h → S, Pr{let x ← assignF A h}[x = κ] * (if R ∈ used κ then 0 else g κ) =
      (((A.card - h : ℕ) : ℝ≥0∞) / A.card) *
        ∑ κ : Fin h → S, Pr{let x ← assignF (A.erase R) h}[x = κ] * g κ := by
  have hcard : (A.erase R).card = A.card - 1 := Finset.card_erase_of_mem hR
  have hiff : ∀ κ : Fin h → S, (Valid A κ ∧ R ∉ used κ) ↔ Valid (A.erase R) κ := by
    intro κ
    unfold Valid
    constructor
    · rintro ⟨⟨hinj, hmem⟩, hR'⟩
      exact ⟨hinj, fun i => Finset.mem_erase.2 ⟨fun h => hR' ((mem_used κ R).2 ⟨i, h⟩), hmem i⟩⟩
    · rintro ⟨hinj, hmem⟩
      refine ⟨⟨hinj, fun i => Finset.mem_of_mem_erase (hmem i)⟩, fun hR' => ?_⟩
      obtain ⟨i, hi⟩ := (mem_used κ R).1 hR'
      exact Finset.ne_of_mem_erase (hmem i) hi
  rcases eq_or_lt_of_le hh with heq | hlt
  · -- every injection uses every slot
    subst heq
    simp only [Nat.sub_self, Nat.cast_zero, ENNReal.zero_div, zero_mul]
    refine Finset.sum_eq_zero fun κ _ => ?_
    by_cases hv : Valid A κ
    · rw [ite_eq_left (by rw [used_eq_of_valid_card hv]; exact hR), mul_zero]
    · rw [probOutput_assignF A _ le_rfl κ, ite_eq_right hv, zero_mul]
  · have hh' : h ≤ (A.erase R).card := by omega
    simp_rw [probOutput_assignF A h hh, probOutput_assignF (A.erase R) h hh']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    by_cases hv : Valid A κ
    · by_cases hu : R ∈ used κ
      · rw [ite_eq_left hu, mul_zero, ite_eq_right (fun h' => ((hiff κ).2 h').2 hu), zero_mul, mul_zero]
      · rw [ite_eq_right hu, ite_eq_left hv, ite_eq_left ((hiff κ).1 ⟨hv, hu⟩), hcard,
          inv_descFactorial_eq A.card h hlt]
        ring
    · rw [ite_eq_right hv, zero_mul, ite_eq_right (fun h' => hv ((hiff κ).2 h').1), zero_mul, mul_zero]

omit [DecidableEq S] [Fintype S] [Nonempty S] in
theorem insertNth_last_eq_snoc {t : ℕ} (κ : Fin t → S) (W : S) :
    Fin.insertNth (Fin.last t) W κ = (Fin.snoc κ W : Fin (t + 1) → S) := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [Fin.insertNth_apply_same, Fin.snoc_last]
  | cast i =>
      rw [Fin.snoc_castSucc, ← Fin.succAbove_last, Fin.insertNth_apply_succAbove]

/-- **An injection followed by a uniform fresh slot is an injection of one more item.** -/
theorem sum_assignF_snoc (A : Finset S) (t : ℕ) (ht : t + 1 ≤ A.card)
    (g : (Fin (t + 1) → S) → ℝ≥0∞) :
    ∑ κ : Fin t → S, Pr{let x ← assignF A t}[x = κ] *
        ∑ W : S, (Fintype.card S : ℝ≥0∞)⁻¹ *
          (if W ∈ A ∧ W ∉ used κ then g (Fin.snoc κ W) else 0) =
      (((A.card - t : ℕ) : ℝ≥0∞) / Fintype.card S) *
        ∑ κ' : Fin (t + 1) → S, Pr{let x ← assignF A (t + 1)}[x = κ'] * g κ' := by
  rw [← Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => S) (Fin.last t))
    (fun p => Pr{let x ← assignF A (t + 1)}[x = Fin.insertNthEquiv (fun _ => S) (Fin.last t) p] *
      g (Fin.insertNthEquiv (fun _ => S) (Fin.last t) p)) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  have happ : ∀ (k : S) (κ : Fin t → S),
      Fin.insertNthEquiv (fun _ => S) (Fin.last t) (k, κ) = Fin.snoc κ k :=
    fun k κ => insertNth_last_eq_snoc κ k
  simp only [happ]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [probOutput_assignF A t (by omega), probOutput_assignF A (t + 1) ht,
    if_congr (valid_snoc_iff A κ W) rfl rfl]
  by_cases hv : Valid A κ
  · by_cases hW : W ∈ A ∧ W ∉ used κ
    · rw [ite_eq_left hv, ite_eq_left hW, ite_eq_left ⟨hv, Finset.mem_sdiff.2 hW⟩, Nat.descFactorial_succ, Nat.cast_mul,
        ENNReal.mul_inv (Or.inr (natCast_ne_top _)) (Or.inl (natCast_ne_top _))]
      have hsub : ((A.card - t : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show A.card - t ≠ 0 by omega)
      rw [div_eq_mul_inv]
      calc (A.card.descFactorial t : ℝ≥0∞)⁻¹ * ((Fintype.card S : ℝ≥0∞)⁻¹ * g (Fin.snoc κ W))
          = (((A.card - t : ℕ) : ℝ≥0∞) * ((A.card - t : ℕ) : ℝ≥0∞)⁻¹) *
            ((A.card.descFactorial t : ℝ≥0∞)⁻¹ * ((Fintype.card S : ℝ≥0∞)⁻¹ * g (Fin.snoc κ W))) := by
            rw [ENNReal.mul_inv_cancel hsub (natCast_ne_top _), one_mul]
        _ = _ := by ring
    · rw [ite_eq_right hW, mul_zero, ite_eq_right (fun h : Valid A κ ∧ W ∈ A \ used κ =>
        hW (Finset.mem_sdiff.1 h.2)), zero_mul, mul_zero, mul_zero]
  · rw [ite_eq_right hv, zero_mul, ite_eq_right (fun h => hv h.1), zero_mul, mul_zero]

end SphincsG.ITSR.ITSRGRC.Proof.Union
