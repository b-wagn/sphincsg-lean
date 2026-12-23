import SphincsG.HW.Statements.ItsrgrcBound

/-!
# Binomial expectations in `ℝ≥0∞`

`binomExp N p g = E[g X]` for `X ~ Bin(N, p)`, with the facts the potential arguments need:

* the one-step recursion `E_{N+1}[g] = (1-p) E_N[g] + p E_N[g(· + 1)]`,
* monotonicity in `N` for monotone `g`,
* the convolution `E_{N+M}[g] = E_M[γ ↦ E_N[f ↦ g (γ + f)]]`,
* `E_N[1] = 1`.
-/

open ENNReal

namespace SphincsG.Proof.ITSR

open SphincsG

/-- The expectation `E[g X]` for `X ~ Bin(N, p)`. -/
noncomputable def binomExp (N : ℕ) (p : ℝ≥0∞) (g : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ γ ∈ Finset.range (N + 1), binomPMF N γ p * g γ

variable {p : ℝ≥0∞}

lemma binomPMF_zero_zero : binomPMF 0 0 p = 1 := by simp [binomPMF]

lemma binomPMF_of_lt {N γ : ℕ} (h : N < γ) : binomPMF N γ p = 0 := by
  simp [binomPMF, Nat.choose_eq_zero_of_lt h]

lemma binomPMF_succ_zero (N : ℕ) : binomPMF (N + 1) 0 p = (1 - p) * binomPMF N 0 p := by
  simp [binomPMF, pow_succ, mul_comm]

lemma binomPMF_succ_succ (N γ : ℕ) :
    binomPMF (N + 1) (γ + 1) p = (1 - p) * binomPMF N (γ + 1) p + p * binomPMF N γ p := by
  unfold binomPMF
  rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
  rcases lt_or_ge N (γ + 1) with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    have : N - γ = 0 := by omega
    simp [this, pow_succ]
    ring
  · have : N - γ = (N - (γ + 1)) + 1 := by omega
    rw [this, pow_succ]
    ring

@[simp] lemma binomExp_zero (g : ℕ → ℝ≥0∞) : binomExp 0 p g = g 0 := by
  simp [binomExp, binomPMF_zero_zero]

/-- The one-step recursion of binomial expectations. -/
theorem binomExp_succ (N : ℕ) (g : ℕ → ℝ≥0∞) :
    binomExp (N + 1) p g = (1 - p) * binomExp N p g + p * binomExp N p (fun γ => g (γ + 1)) := by
  unfold binomExp
  rw [Finset.sum_range_succ' (fun γ => binomPMF (N + 1) γ p * g γ), binomPMF_succ_zero]
  simp_rw [binomPMF_succ_succ, add_mul]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hlast : binomPMF N (N + 1) p * g (N + 1) = 0 := by
    rw [binomPMF_of_lt (Nat.lt_succ_self N), zero_mul]
  have h1 : ∑ γ ∈ Finset.range (N + 1), (1 - p) * binomPMF N (γ + 1) p * g (γ + 1) +
      (1 - p) * binomPMF N 0 p * g 0 = ∑ γ ∈ Finset.range (N + 1), (1 - p) * (binomPMF N γ p * g γ) := by
    rw [Finset.sum_range_succ' (fun γ => (1 - p) * (binomPMF N γ p * g γ)), Finset.sum_range_succ,
      mul_assoc (1 - p), hlast]
    simp only [mul_zero, add_zero, mul_assoc]
  calc _ = (∑ γ ∈ Finset.range (N + 1), (1 - p) * binomPMF N (γ + 1) p * g (γ + 1) +
        (1 - p) * binomPMF N 0 p * g 0) +
        ∑ γ ∈ Finset.range (N + 1), p * binomPMF N γ p * g (γ + 1) := by ring
    _ = _ := by rw [h1]; simp only [mul_assoc]

/-- Expectation of a constant. -/
theorem binomExp_const (hp : p ≤ 1) (N : ℕ) (c : ℝ≥0∞) : binomExp N p (fun _ => c) = c := by
  induction N with
  | zero => simp
  | succ N ih => rw [binomExp_succ, ih, ← add_mul, tsub_add_cancel_of_le hp, one_mul]

theorem binomExp_mono {N : ℕ} {g g' : ℕ → ℝ≥0∞} (h : ∀ γ, g γ ≤ g' γ) :
    binomExp N p g ≤ binomExp N p g' := by
  unfold binomExp
  gcongr with γ _
  exact h γ

theorem binomExp_le_one (hp : p ≤ 1) {N : ℕ} {g : ℕ → ℝ≥0∞} (h : ∀ γ, g γ ≤ 1) :
    binomExp N p g ≤ 1 :=
  (binomExp_mono h).trans (binomExp_const hp N 1).le

/-- Monotone functions have expectations monotone in the number of trials. -/
theorem binomExp_le_succ (hp : p ≤ 1) (N : ℕ) {g : ℕ → ℝ≥0∞} (hg : Monotone g) :
    binomExp N p g ≤ binomExp (N + 1) p g := by
  rw [binomExp_succ]
  calc binomExp N p g = ((1 - p) + p) * binomExp N p g := by rw [tsub_add_cancel_of_le hp, one_mul]
    _ = (1 - p) * binomExp N p g + p * binomExp N p g := add_mul _ _ _
    _ ≤ _ := by
      gcongr
      exact binomExp_mono fun γ => hg (Nat.le_succ γ)

theorem binomExp_le_of_le (hp : p ≤ 1) {N N' : ℕ} (hN : N ≤ N') {g : ℕ → ℝ≥0∞}
    (hg : Monotone g) : binomExp N p g ≤ binomExp N' p g := by
  induction hN with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (binomExp_le_succ hp _ hg)

/-- Convolution: `N + M` trials are `M` trials followed by `N` trials. -/
theorem binomExp_add (N M : ℕ) (g : ℕ → ℝ≥0∞) :
    binomExp (N + M) p g = binomExp M p (fun γ => binomExp N p (fun f => g (γ + f))) := by
  induction M generalizing g with
  | zero => simp
  | succ M ih =>
      rw [← add_assoc, binomExp_succ, ih, ih (fun γ => g (γ + 1)), binomExp_succ]
      congr 2
      simp only [add_right_comm _ _ 1]

end SphincsG.Proof.ITSR
