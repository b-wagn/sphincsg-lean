import SphincsG.HW.Proof.Correctness.Resources
import SphincsG.HW.Reductions

/-!
# Correctness bound, step 3: the recursive bound and its closed form

`reserve n t s h` is the abort probability budget for `n` further signatures when the seed table
holds `t` entries, `s` grind seeds are known and the hash cache holds `h` `H_msg` entries: each
signature costs `t/|𝒪| + s/|𝒲| + loss h` and leaves `t + 1`, `s + 1`, `h + L` behind, where
`loss h` is the sum of the per-attempt randomizer collisions `(h + k)/|Y|`, the miss probability
`(1 - B/2^h)^L` and the refill collision `(B - 1)/2^h`. Its closed form at `(0, 0, 0)`, together
with the `Boot` collision `C(B,2)/2^h`, is at most `correctnessBound` (`reserve_zero_le`).
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR SphincsG.ITSR.ITSRGRC.Proof

namespace SphincsG.HW.Proof.Corr

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- The loss of one signature with `h` `H_msg` entries present. -/
noncomputable def loss (h : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range gp.params.L, (h + k) / cardY core +
    (1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h) ^ gp.params.L +
    ((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h

/-- The abort budget for `n` further signatures from resources `(t, s, h)`. -/
noncomputable def reserve : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞
  | 0, _, _, _ => 0
  | n + 1, t, s, h =>
      t / (Nat.card core.Opt : ℝ≥0∞) + s / cardW core + loss core h +
        reserve n (t + 1) (s + 1) (h + gp.params.L)

@[simp] theorem reserve_zero (t s h : ℝ≥0∞) : reserve core 0 t s h = 0 := rfl

theorem reserve_succ (n : ℕ) (t s h : ℝ≥0∞) :
    reserve core (n + 1) t s h =
      t / (Nat.card core.Opt : ℝ≥0∞) + s / cardW core + loss core h +
        reserve core n (t + 1) (s + 1) (h + gp.params.L) := rfl

theorem loss_mono {h h' : ℝ≥0∞} (hh : h ≤ h') : loss core h ≤ loss core h' := by
  unfold loss
  gcongr

theorem reserve_mono : ∀ (n : ℕ) {t t' s s' h h' : ℝ≥0∞}, t ≤ t' → s ≤ s' → h ≤ h' →
    reserve core n t s h ≤ reserve core n t' s' h'
  | 0, _, _, _, _, _, _, _, _, _ => le_rfl
  | n + 1, t, t', s, s', h, h', ht, hs, hh => by
      rw [reserve_succ, reserve_succ]
      gcongr
      · exact loss_mono core hh
      · exact reserve_mono n (add_le_add ht le_rfl) (add_le_add hs le_rfl) (add_le_add hh le_rfl)

/-- The closed form of the budget. -/
theorem reserve_eq : ∀ (n : ℕ) (t s h : ℝ≥0∞),
    reserve core n t s h =
      ∑ j ∈ Finset.range n, (t + j) / (Nat.card core.Opt : ℝ≥0∞) +
        ∑ j ∈ Finset.range n, (s + j) / cardW core +
        ∑ j ∈ Finset.range n, loss core (h + j * gp.params.L)
  | 0, t, s, h => by simp
  | n + 1, t, s, h => by
      rw [reserve_succ, reserve_eq n, Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_range_succ']
      have e1 : ∀ j : ℕ, t + 1 + (j : ℝ≥0∞) = t + ((j + 1 : ℕ) : ℝ≥0∞) := fun j => by
        push_cast; ring
      have e2 : ∀ j : ℕ, s + 1 + (j : ℝ≥0∞) = s + ((j + 1 : ℕ) : ℝ≥0∞) := fun j => by
        push_cast; ring
      have e3 : ∀ j : ℕ, h + gp.params.L + (j : ℝ≥0∞) * gp.params.L =
          h + ((j + 1 : ℕ) : ℝ≥0∞) * gp.params.L := fun j => by
        push_cast; ring
      simp only [e1, e2, e3, Nat.cast_zero, add_zero, zero_mul]
      ring

/-- Splitting a range of length `ℓ * L` into `ℓ` blocks of length `L`. -/
theorem sum_range_mul {M : Type} [AddCommMonoid M] (f : ℕ → M) (L : ℕ) : ∀ ℓ : ℕ,
    ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range L, f (j * L + k) = ∑ i ∈ Finset.range (ℓ * L), f i
  | 0 => by simp
  | ℓ + 1 => by
      rw [Finset.sum_range_succ, sum_range_mul f L ℓ, Nat.succ_mul, Finset.sum_range_add]

/-- The budget from empty resources, in closed form. -/
theorem reserve_zero_eq (ℓ : ℕ) :
    reserve core ℓ 0 0 0 =
      (ℓ.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) + (ℓ.choose 2 : ℝ≥0∞) / cardW core +
        ((ℓ * gp.params.L).choose 2 : ℝ≥0∞) / cardY core +
        (ℓ : ℝ≥0∞) * ((1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h) ^ gp.params.L +
          ((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h) := by
  rw [reserve_eq]
  simp only [zero_add, loss]
  have h1 : ∀ (n : ℕ) (d : ℝ≥0∞), ∑ j ∈ Finset.range n, (j : ℝ≥0∞) / d =
      (n.choose 2 : ℝ≥0∞) / d := by
    intro n d
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]
  have h2 : ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range gp.params.L,
      ((j : ℝ≥0∞) * gp.params.L + k) / cardY core =
      ((ℓ * gp.params.L).choose 2 : ℝ≥0∞) / cardY core := by
    rw [← h1 (ℓ * gp.params.L), ← sum_range_mul (fun i => (i : ℝ≥0∞) / cardY core)]
    push_cast
    rfl
  rw [h1, h1, Finset.sum_add_distrib, Finset.sum_add_distrib, h2, Finset.sum_const,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, mul_add]
  ring

/-- **The budget is within the correctness bound**, together with the `Boot` collision. -/
theorem reserve_zero_le (ℓ : ℕ) :
    (gp.params.B.choose 2 : ℝ≥0∞) / 2 ^ gp.params.toParams.h + reserve core ℓ 0 0 0 ≤
      correctnessBound gp (Nat.card core.Opt) (Nat.card core.W) (Nat.card core.Y) ℓ := by
  rw [reserve_zero_eq, correctnessBound, mul_add]
  have hN : gp.params.B.choose 2 + ℓ * (gp.params.B - 1) ≤ (gp.params.B + ℓ) * (gp.params.B - 1) := by
    rw [Nat.choose_two_right, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_le_self _ _) le_rfl
  have key : (gp.params.B.choose 2 : ℝ≥0∞) / 2 ^ gp.params.toParams.h +
      (ℓ : ℝ≥0∞) * (((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h) ≤
      ((gp.params.B + ℓ : ℕ) : ℝ≥0∞) * ((gp.params.B - 1 : ℕ) : ℝ≥0∞) /
        2 ^ gp.params.toParams.h := by
    rw [← mul_div_assoc, ← Nat.cast_mul, ← Nat.cast_mul, ENNReal.div_add_div_same, ← Nat.cast_add]
    exact ENNReal.div_le_div_right (Nat.cast_le.2 hN) _
  unfold cardW cardY
  set P := (1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h) ^ gp.params.L with hP
  set Q := ((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h with hQ
  set A := (ℓ.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) + (ℓ.choose 2 : ℝ≥0∞) /
    (Nat.card core.W : ℝ≥0∞) + ((ℓ * gp.params.L).choose 2 : ℝ≥0∞) / (Nat.card core.Y : ℝ≥0∞)
    with hA
  calc (gp.params.B.choose 2 : ℝ≥0∞) / 2 ^ gp.params.toParams.h + (A + (ℓ * P + ℓ * Q))
      = A + ℓ * P + ((gp.params.B.choose 2 : ℝ≥0∞) / 2 ^ gp.params.toParams.h + ℓ * Q) := by
        ring
    _ ≤ A + ℓ * P + ((gp.params.B + ℓ : ℕ) : ℝ≥0∞) * ((gp.params.B - 1 : ℕ) : ℝ≥0∞) /
        2 ^ gp.params.toParams.h := add_le_add_right key _
    _ = A + ((gp.params.B + ℓ : ℕ) : ℝ≥0∞) * ((gp.params.B - 1 : ℕ) : ℝ≥0∞) /
        2 ^ gp.params.toParams.h + ℓ * P := by ring

end SphincsG.HW.Proof.Corr
