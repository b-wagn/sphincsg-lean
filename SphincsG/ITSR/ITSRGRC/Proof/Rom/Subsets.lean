import VCVio

/-!
# Subset-weighted sums

`powSum w T g = Σ_{S ⊆ T} w^|S| g S`: the union-bound-style expectation of `g` over a random
subset `S` of `T` in which every element is present independently with probability `w` (without
the `(1 - w)` factors). The potential of the random-oracle bound uses it with `T` the other
cached candidates on an instance and `g S` the covering term of a candidate *if the members of
`S` were revealed*.

* `powSum_insert`: one more element.
* `powSum_add_le`: the **binomial inequality** `powSum w T g + ε Σ_{a ∈ T} powSum w (T ∖ a)
  (g (insert a ·)) ≤ powSum (w + ε) T g`, from `(w + ε)^s ≥ w^s + s ε w^(s-1)`. This is what pays
  for a landing: with probability `ε` an element `a` is revealed, and the potential with `a`
  revealed is the `insert a` sum.
-/

open ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof

variable {α : Type} [DecidableEq α]

/-- `Σ_{S ⊆ T} w^|S| g S`. -/
noncomputable def powSum (w : ℝ≥0∞) (T : Finset α) (g : Finset α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ S ∈ T.powerset, w ^ S.card * g S

omit [DecidableEq α] in
theorem powSum_congr {w : ℝ≥0∞} {T : Finset α} {g g' : Finset α → ℝ≥0∞}
    (h : ∀ S ⊆ T, g S = g' S) : powSum w T g = powSum w T g' :=
  Finset.sum_congr rfl fun S hS => by rw [h S (Finset.mem_powerset.1 hS)]

omit [DecidableEq α] in
theorem powSum_mono_g {w : ℝ≥0∞} {T : Finset α} {g g' : Finset α → ℝ≥0∞}
    (h : ∀ S ⊆ T, g S ≤ g' S) : powSum w T g ≤ powSum w T g' :=
  Finset.sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.1 hS)) zero_le

omit [DecidableEq α] in
theorem powSum_mono_w {w w' : ℝ≥0∞} (h : w ≤ w') (T : Finset α) (g : Finset α → ℝ≥0∞) :
    powSum w T g ≤ powSum w' T g :=
  Finset.sum_le_sum fun _S _ => mul_le_mul_of_nonneg_right (pow_le_pow_left' h _) zero_le

omit [DecidableEq α] in
@[simp] theorem powSum_empty (w : ℝ≥0∞) (g : Finset α → ℝ≥0∞) : powSum w ∅ g = g ∅ := by
  simp [powSum]

omit [DecidableEq α] in
/-- The empty subset's summand. -/
theorem le_powSum (w : ℝ≥0∞) (T : Finset α) (g : Finset α → ℝ≥0∞) : g ∅ ≤ powSum w T g := by
  unfold powSum
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun S _ => zero_le)
    (Finset.empty_mem_powerset T))
  simp

omit [DecidableEq α] in
theorem powSum_add (w : ℝ≥0∞) (T : Finset α) (g g' : Finset α → ℝ≥0∞) :
    powSum w T (fun S => g S + g' S) = powSum w T g + powSum w T g' := by
  simp [powSum, mul_add, Finset.sum_add_distrib]

omit [DecidableEq α] in
theorem powSum_mul_left (w c : ℝ≥0∞) (T : Finset α) (g : Finset α → ℝ≥0∞) :
    powSum w T (fun S => c * g S) = c * powSum w T g := by
  simp only [powSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- One more element in the ground set. -/
theorem powSum_insert {a : α} {T : Finset α} (ha : a ∉ T) (w : ℝ≥0∞) (g : Finset α → ℝ≥0∞) :
    powSum w (insert a T) g = powSum w T g + w * powSum w T (fun S => g (insert a S)) := by
  unfold powSum
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
  rw [Finset.card_insert_of_notMem haS, pow_succ]
  ring

/-- A new element whose insertion kills `g` does not change the sum. -/
theorem powSum_insert_of_zero {a : α} {T : Finset α} (ha : a ∉ T) (w : ℝ≥0∞)
    {g : Finset α → ℝ≥0∞} (h : ∀ S ⊆ T, g (insert a S) = 0) :
    powSum w (insert a T) g = powSum w T g := by
  rw [powSum_insert ha]
  have : powSum w T (fun S => g (insert a S)) = 0 := by
    unfold powSum
    exact Finset.sum_eq_zero fun S hS => by
      dsimp only
      rw [h S (Finset.mem_powerset.1 hS), mul_zero]
  rw [this, mul_zero, add_zero]

/-- `(w + ε)^(s+1) ≥ w^(s+1) + (s+1) ε w^s`. -/
theorem pow_add_ge' (w ε : ℝ≥0∞) : ∀ s : ℕ, w ^ (s + 1) + ((s + 1 : ℕ) : ℝ≥0∞) * ε * w ^ s ≤ (w + ε) ^ (s + 1)
  | 0 => by simp
  | s + 1 => by
      have ih := pow_add_ge' w ε s
      calc w ^ (s + 2) + ((s + 2 : ℕ) : ℝ≥0∞) * ε * w ^ (s + 1)
          = w * (w ^ (s + 1) + ((s + 1 : ℕ) : ℝ≥0∞) * ε * w ^ s) + ε * w ^ (s + 1) := by
            push_cast; ring
        _ ≤ w * (w + ε) ^ (s + 1) + ε * (w + ε) ^ (s + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left ih zero_le)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left' le_self_add _) zero_le)
        _ = (w + ε) ^ (s + 2) := by ring

/-- `(w + ε)^s ≥ w^s + s ε w^(s-1)`. -/
theorem pow_add_ge (w ε : ℝ≥0∞) (s : ℕ) : w ^ s + (s : ℝ≥0∞) * ε * w ^ (s - 1) ≤ (w + ε) ^ s := by
  rcases s with _ | s
  · simp
  · simpa using pow_add_ge' w ε s

/-- Double counting: inserting each `a ∈ T` into the subsets of `T ∖ a` enumerates every subset
`S ⊆ T` exactly `|S|` times. -/
theorem sum_powSum_erase (w : ℝ≥0∞) (T : Finset α) (g : Finset α → ℝ≥0∞) :
    ∑ a ∈ T, powSum w (T.erase a) (fun S => g (insert a S)) =
      ∑ S ∈ T.powerset, (S.card : ℝ≥0∞) * w ^ (S.card - 1) * g S := by
  have hinner : ∀ a ∈ T, powSum w (T.erase a) (fun S => g (insert a S)) =
      ∑ S ∈ T.powerset, if a ∈ S then w ^ (S.card - 1) * g S else 0 := by
    intro a ha
    have hT : T = insert a (T.erase a) := (Finset.insert_erase ha).symm
    conv_rhs => rw [hT]
    rw [Finset.sum_powerset_insert (Finset.notMem_erase a T)]
    have h1 : ∑ S ∈ (T.erase a).powerset, (if a ∈ S then w ^ (S.card - 1) * g S else 0) = 0 :=
      Finset.sum_eq_zero fun S hS => ite_eq_right fun h =>
        Finset.notMem_erase a T (Finset.mem_powerset.1 hS h)
    rw [h1, zero_add]
    unfold powSum
    refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => Finset.notMem_erase a T (Finset.mem_powerset.1 hS h)
    rw [ite_eq_left (Finset.mem_insert_self a S), Finset.card_insert_of_notMem haS,
      Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.sum_filter]
  have hfilter : T.filter (fun a => a ∈ S) = S := by
    ext a
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => Finset.mem_powerset.1 hS h
  rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The binomial inequality for subset sums.** -/
theorem powSum_add_le (w ε : ℝ≥0∞) (T : Finset α) (g : Finset α → ℝ≥0∞) :
    powSum w T g + ε * ∑ a ∈ T, powSum w (T.erase a) (fun S => g (insert a S)) ≤
      powSum (w + ε) T g := by
  rw [sum_powSum_erase, Finset.mul_sum]
  unfold powSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  calc w ^ S.card * g S + ε * ((S.card : ℝ≥0∞) * w ^ (S.card - 1) * g S)
      = (w ^ S.card + (S.card : ℝ≥0∞) * ε * w ^ (S.card - 1)) * g S := by ring
    _ ≤ (w + ε) ^ S.card * g S := mul_le_mul_of_nonneg_right (pow_add_ge w ε S.card) zero_le


omit [DecidableEq α] in
@[simp] theorem powSum_zero_fun (w : ℝ≥0∞) (T : Finset α) : powSum w T (fun _ => (0 : ℝ≥0∞)) = 0 := by
  simp [powSum]

omit [DecidableEq α] in
/-- Linearity: a weighted sum of subset sums is the subset sum of the weighted sums. -/
theorem sum_mul_powSum {ι : Type} (s : Finset ι) (W : ι → ℝ≥0∞) (w : ℝ≥0∞) (T : Finset α)
    (g : ι → Finset α → ℝ≥0∞) :
    ∑ i ∈ s, W i * powSum w T (g i) = powSum w T fun S => ∑ i ∈ s, W i * g i S := by
  unfold powSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => by ring

/-- Restricting to subsets avoiding `a`: an indicator `[a ∉ S]` removes `a` from the ground set. -/
theorem powSum_insert_indicator {a : α} {T : Finset α} (ha : a ∉ T) (w : ℝ≥0∞)
    (g : Finset α → ℝ≥0∞) :
    powSum w (insert a T) (fun S => (if a ∈ S then 0 else 1) * g S) = powSum w T g := by
  rw [powSum_insert_of_zero ha w (fun S _ => by simp)]
  exact powSum_congr fun S hS => by
    have : a ∉ S := fun h => ha (hS h)
    simp [this]

/-- Summing over ordered pairs of distinct elements in either order. -/
theorem sum_erase_comm (T : Finset α) (h : α → α → ℝ≥0∞) :
    ∑ a ∈ T, ∑ b ∈ T.erase a, h a b = ∑ b ∈ T, ∑ a ∈ T.erase b, h a b := by
  have key : ∀ a ∈ T, ∑ b ∈ T.erase a, h a b = ∑ b ∈ T, if b ≠ a then h a b else 0 := by
    intro a _
    rw [← Finset.sum_filter]
    congr 1
    ext b; simp [Finset.mem_erase, and_comm]
  have key' : ∀ b ∈ T, ∑ a ∈ T.erase b, h a b = ∑ a ∈ T, if a ≠ b then h a b else 0 := by
    intro b _
    rw [← Finset.sum_filter]
    congr 1
    ext a; simp [Finset.mem_erase, and_comm]
  rw [Finset.sum_congr rfl key, Finset.sum_congr rfl key', Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [ne_comm]

end SphincsG.ITSR.ITSRGRC.Proof
