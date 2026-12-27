import VCVio

/-!
# Uniform injections

The hidden-key game forgets the randomizers of missed grinding attempts; the kernel that relates
it to the real game re-samples them as a uniformly random injection of the hidden points into
the keys not yet used for their message. This file provides that sampler and the two facts the
per-query commutation proofs need:

* `probOutput_assignF`: sampling the slots one item after the other, each uniform among the
  slots not yet taken, gives the uniform law on injections: every injective assignment into `A`
  has probability `1 / (|A|)_h` (falling factorial), the others `0`.
* `sum_assignF_expose`: exposing the item `i` at a prescribed slot `R ∈ A` has probability
  `1 / |A|`, and conditioned on it the remaining items are a uniform injection into `A ∖ {R}`.
  This is the law behind the exposure coin `h / |unused|` of the hidden-key game.
-/

open OracleComp OracleSpec ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

/-! ### Failure-free uniform sampling -/

/-- A uniform element of a nonempty finite type (VCVio's finset selector lives in `OptionT`). -/
noncomputable def uniformOf (α : Type) [Fintype α] [Nonempty α] : ProbComp α :=
  haveI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  (Fintype.equivFin α).symm <$> ($ᵗ Fin (Fintype.card α))

theorem probOutput_uniformOf (α : Type) [Fintype α] [Nonempty α] (x : α) :
    Pr{let y ← uniformOf α}[y = x] = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  unfold uniformOf
  rw [prEvent_map, prEvent_congr _ _ (fun y => y = Fintype.equivFin α x)
    (fun y => (Fintype.equivFin α).symm_apply_eq), SampleableType.prEvent_uniformSample_eq_singleton,
    Fintype.card_fin]

variable {S : Type} [DecidableEq S] [Fintype S] [Nonempty S]

/-- A uniform element of a finset, with a default for the empty set. -/
noncomputable def pickF (A : Finset S) (d : S) : ProbComp S :=
  if h : A.Nonempty then
    haveI : Nonempty {x // x ∈ A} := h.to_subtype
    Subtype.val <$> uniformOf {x // x ∈ A}
  else pure d

omit [Fintype S] [Nonempty S] in
theorem probOutput_pickF {A : Finset S} (hA : A.Nonempty) (d x : S) :
    Pr{let y ← pickF A d}[y = x] = if x ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0 := by
  have : Nonempty {x // x ∈ A} := hA.to_subtype
  unfold pickF
  rw [dite_eq_left hA, prEvent_map, OracleComp.prEvent_eq_tsum_ite, tsum_fintype]
  simp_rw [probOutput_uniformOf, Fintype.card_coe]
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx, Finset.sum_eq_single ⟨x, hx⟩ (fun y _ hy => by
      rw [ite_eq_right]; intro h; exact hy (Subtype.ext h)) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun y _ => by
      rw [ite_eq_right]; intro h; exact hx (by rw [← h]; exact y.2)

/-- The slots taken by an assignment. -/
def used {h : ℕ} (κ : Fin h → S) : Finset S := Finset.univ.image κ

/-- Assign to `h` items distinct slots of `A`, uniformly: the items are processed in order, each
drawing a uniform slot among those not yet taken. -/
noncomputable def assignF (A : Finset S) : (h : ℕ) → ProbComp (Fin h → S)
  | 0 => pure Fin.elim0
  | h + 1 => do
      let κ ← assignF A h
      let k ← pickF (A \ used κ) (Classical.arbitrary S)
      pure (Fin.snoc κ k)

/-- An injective assignment into `A`. -/
def Valid (A : Finset S) {h : ℕ} (κ : Fin h → S) : Prop := Function.Injective κ ∧ ∀ i, κ i ∈ A

instance (A : Finset S) {h : ℕ} (κ : Fin h → S) : Decidable (Valid A κ) := by
  unfold Valid; infer_instance

omit [Fintype S] [Nonempty S] in
theorem card_used_of_injective {h : ℕ} {κ : Fin h → S} (hκ : Function.Injective κ) :
    (used κ).card = h := by
  rw [used, Finset.card_image_of_injective _ hκ, Finset.card_univ, Fintype.card_fin]

omit [Fintype S] [Nonempty S] in
theorem used_subset_of_valid {A : Finset S} {h : ℕ} {κ : Fin h → S} (hκ : Valid A κ) :
    used κ ⊆ A := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact hκ.2 i

omit [Fintype S] [Nonempty S] in
theorem mem_used {h : ℕ} (κ : Fin h → S) (x : S) : x ∈ used κ ↔ ∃ i, κ i = x := by
  simp [used]

omit [Fintype S] [Nonempty S] in
/-- Validity of an assignment extended by one slot. -/
theorem valid_snoc_iff (A : Finset S) {h : ℕ} (κ : Fin h → S) (k : S) :
    Valid A (Fin.snoc κ k : Fin (h + 1) → S) ↔ Valid A κ ∧ k ∈ A \ used κ := by
  unfold Valid
  constructor
  · rintro ⟨hinj, hmem⟩
    refine ⟨⟨fun i j hij => ?_, fun i => by simpa using hmem i.castSucc⟩, ?_⟩
    · have := @hinj i.castSucc j.castSucc (by simpa using hij)
      exact Fin.castSucc_injective _ this
    · rw [Finset.mem_sdiff, mem_used]
      refine ⟨by simpa using hmem (Fin.last h), ?_⟩
      rintro ⟨i, hi⟩
      have := @hinj i.castSucc (Fin.last h) (by simp [hi])
      exact absurd this (Fin.castSucc_lt_last i).ne
  · rintro ⟨⟨hinj, hmem⟩, hk⟩
    rw [Finset.mem_sdiff, mem_used] at hk
    refine ⟨?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
          induction j using Fin.lastCases with
          | last => rfl
          | cast j => simp at hij; exact absurd ⟨j, hij.symm⟩ hk.2
      | cast i =>
          induction j using Fin.lastCases with
          | last => simp at hij; exact absurd ⟨i, hij⟩ hk.2
          | cast j => simp at hij; rw [hinj hij]
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hk.1
      | cast i => simpa using hmem i

/-- **The law of the sequential assignment is uniform on injections.** -/
theorem probOutput_assignF (A : Finset S) :
    ∀ (h : ℕ), h ≤ A.card → ∀ κ : Fin h → S,
      Pr{let x ← assignF A h}[x = κ] = if Valid A κ then ((A.card.descFactorial h : ℕ) : ℝ≥0∞)⁻¹ else 0
  | 0, _, κ => by
      simp only [assignF, prEvent_pure, Nat.descFactorial_zero, Nat.cast_one, inv_one]
      have hv : Valid A κ := ⟨fun i => i.elim0, fun i => i.elim0⟩
      rw [ite_eq_left hv, ite_eq_left (Subsingleton.elim _ _)]
  | h + 1, hle, κ => by
      simp only [assignF, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
      -- only the initial segment and the last value of `κ` contribute
      rw [Finset.sum_eq_single (Fin.init κ)]
      · rw [Finset.sum_eq_single (κ (Fin.last h))]
        · rw [Fin.snoc_init_self, prEvent_pure, ite_eq_left rfl, mul_one,
            probOutput_assignF A h (Nat.le_of_succ_le hle)]
          by_cases hv : Valid A κ
          · have hv' := (valid_snoc_iff A (Fin.init κ) (κ (Fin.last h))).1
              (by rwa [Fin.snoc_init_self])
            have hne : (A \ used (Fin.init κ)).Nonempty := ⟨_, hv'.2⟩
            rw [probOutput_pickF hne, ite_eq_left hv, ite_eq_left hv'.1, ite_eq_left hv'.2, Finset.card_sdiff_of_subset
              (used_subset_of_valid hv'.1), card_used_of_injective hv'.1.1,
              Nat.descFactorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inr (natCast_ne_top _))
              (Or.inl (natCast_ne_top _)), mul_comm]
          · rw [ite_eq_right hv]
            have hv' : ¬ (Valid A (Fin.init κ) ∧ κ (Fin.last h) ∈ A \ used (Fin.init κ)) := by
              rwa [← valid_snoc_iff, Fin.snoc_init_self]
            by_cases h1 : Valid A (Fin.init κ)
            · rw [ite_eq_left h1]
              have hne : (A \ used (Fin.init κ)).Nonempty := by
                rw [← Finset.card_pos, Finset.card_sdiff_of_subset (used_subset_of_valid h1),
                  card_used_of_injective h1.1]
                omega
              rw [probOutput_pickF hne, ite_eq_right fun h2 => hv' ⟨h1, h2⟩, mul_zero]
            · rw [ite_eq_right h1, zero_mul]
        · intro k _ hk
          rw [prEvent_pure, ite_eq_right, mul_zero]
          intro heq
          have := congrFun heq (Fin.last h)
          rw [Fin.snoc_last] at this
          exact hk this
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro κ' _ hκ'
        rw [Finset.sum_eq_zero, mul_zero]
        intro k _
        rw [prEvent_pure, ite_eq_right, mul_zero]
        intro heq
        apply hκ'
        funext i
        have := congrFun heq i.castSucc
        rw [Fin.snoc_castSucc] at this
        exact this
      · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Exposing one item -/

omit [Fintype S] [Nonempty S] in
/-- Validity of an assignment with one item inserted at slot `R`. -/
theorem valid_insertNth_iff (A : Finset S) {h : ℕ} (i : Fin (h + 1)) (R : S) (hR : R ∈ A)
    (κ : Fin h → S) :
    Valid A (Fin.insertNth i R κ) ↔ Valid (A.erase R) κ := by
  unfold Valid
  constructor
  · rintro ⟨hinj, hmem⟩
    refine ⟨fun a b hab => ?_, fun j => ?_⟩
    · have := @hinj (i.succAbove a) (i.succAbove b) (by simpa using hab)
      exact Fin.succAbove_right_injective this
    · rw [Finset.mem_erase]
      refine ⟨?_, by simpa using hmem (i.succAbove j)⟩
      intro hj
      have := @hinj (i.succAbove j) i (by simp [hj])
      exact Fin.succAbove_ne i j this
  · rintro ⟨hinj, hmem⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      rcases eq_or_ne a i with rfl | ha
      · rcases eq_or_ne b a with rfl | hb
        · rfl
        · obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
          exact absurd hab.symm (Finset.ne_of_mem_erase (hmem b'))
      · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
        rcases eq_or_ne b i with rfl | hb
        · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
          exact absurd hab (Finset.ne_of_mem_erase (hmem a'))
        · obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
          simp only [Fin.insertNth_apply_succAbove] at hab
          rw [hinj hab]
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hR
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        simpa using Finset.mem_of_mem_erase (hmem j')

/-- **Exposing item `i` at slot `R`**: probability `1 / |A|`, after which the other items are a
uniform injection into `A ∖ {R}`. -/
theorem sum_assignF_expose (A : Finset S) (h : ℕ) (hh : h + 1 ≤ A.card) (i : Fin (h + 1)) (R : S)
    (hR : R ∈ A) (g : (Fin h → S) → ℝ≥0∞) :
    ∑ κ : Fin (h + 1) → S, Pr{let x ← assignF A (h + 1)}[x = κ] *
        (if κ i = R then g (Fin.removeNth i κ) else 0) =
      (A.card : ℝ≥0∞)⁻¹ * ∑ κ' : Fin h → S, Pr{let x ← assignF (A.erase R) h}[x = κ'] * g κ' := by
  have hcard : (A.erase R).card = A.card - 1 := Finset.card_erase_of_mem hR
  have hpos : 1 ≤ A.card := le_trans (Nat.le_add_left 1 h) hh
  simp_rw [probOutput_assignF A (h + 1) hh, probOutput_assignF (A.erase R) h (by omega)]
  -- reindex the left side by (value at `i`, the rest)
  rw [← Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => S) i)
    (fun p => (if Valid A (Fin.insertNthEquiv (fun _ => S) i p) then
        ((A.card.descFactorial (h + 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) *
      (if (Fin.insertNthEquiv (fun _ => S) i p) i = R then
        g (Fin.removeNth i (Fin.insertNthEquiv (fun _ => S) i p)) else 0))
    _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  have happ : ∀ (k : S) (κ' : Fin h → S),
      Fin.insertNthEquiv (fun _ => S) i (k, κ') = Fin.insertNth i k κ' := fun k κ' => rfl
  simp only [happ, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  rw [Finset.sum_eq_single R (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ' _ => ?_
  rw [if_congr (valid_insertNth_iff A i R hR κ') rfl rfl, hcard]
  split_ifs
  · have hdesc : A.card.descFactorial (h + 1) = A.card * (A.card - 1).descFactorial h := by
      obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := ⟨A.card - 1, by omega⟩
      rw [hn, Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
    rw [hdesc, Nat.cast_mul, ENNReal.mul_inv (Or.inr (natCast_ne_top _)) (Or.inl (natCast_ne_top _)),
      mul_assoc]
  · simp

end SphincsG.ITSR.ITSRGRC.Proof.Union
