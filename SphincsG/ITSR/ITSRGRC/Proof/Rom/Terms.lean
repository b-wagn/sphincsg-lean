import SphincsG.ITSR.ITSRGRC.Proof.Rom.Binomial

/-!
# The covering terms of the potential

For one FORS tree with a fraction `σ` of its leaves already revealed on the candidate's
instance, and `m` further targets on that instance to come (each revealing one uniform leaf),
the probability that the candidate's leaf ends up revealed is

  `cov p σ m = 1 - (1 - σ) (1 - p)^m`,   `p = 2^{-a}`.

`treeTerm p σ m` is the product over the `k` trees, and `term p q σ u n` averages
`treeTerm p σ (u + f)` over the number `f ~ Bin(n, q)` of future presence draws landing on the
candidate's instance (`q = 2^{-h}`), `u` being the presences already in the prepared list.

The martingale identities are stated for abstract weights: `cov_expect` for one tree whose
revealed fraction is updated by a random leaf, `treeTerm_expect` for independent leaves in the
`k` trees, and `term_hit_expect` for a complete target hit (fresh leaves, one presence consumed,
one replacement presence drawn).
-/

open ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof

variable (p q : ℝ≥0∞)

/-- The covering probability of one tree: revealed fraction `σ`, `m` future targets. -/
noncomputable def cov (σ : ℝ≥0∞) (m : ℕ) : ℝ≥0∞ := 1 - (1 - σ) * (1 - p) ^ m

/-- The covering probability of all `k` trees. -/
noncomputable def treeTerm {k : ℕ} (σ : Fin k → ℝ≥0∞) (m : ℕ) : ℝ≥0∞ := ∏ j, cov p (σ j) m

/-- The idealized covering probability: `u` present presences, `n` future presence draws. -/
noncomputable def term {k : ℕ} (σ : Fin k → ℝ≥0∞) (u n : ℕ) : ℝ≥0∞ :=
  binomExp n q (fun f => treeTerm p σ (u + f))

variable {p q}

/-! ### Elementary bounds -/

lemma cov_le_one (σ : ℝ≥0∞) (m : ℕ) : cov p σ m ≤ 1 := tsub_le_self

lemma cov_mono_m (σ : ℝ≥0∞) {m m' : ℕ} (h : m ≤ m') : cov p σ m ≤ cov p σ m' := by
  exact tsub_le_tsub_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right_of_le_one' (tsub_le_self : (1 : ℝ≥0∞) - p ≤ 1) h) zero_le) 1

lemma cov_mono_σ {σ σ' : ℝ≥0∞} (h : σ ≤ σ') (m : ℕ) : cov p σ m ≤ cov p σ' m :=
  tsub_le_tsub_left (mul_le_mul_of_nonneg_right (tsub_le_tsub_left h 1) zero_le) 1

@[simp] lemma cov_one (m : ℕ) : cov p 1 m = 1 := by simp [cov]

lemma treeTerm_le_one {k : ℕ} (σ : Fin k → ℝ≥0∞) (m : ℕ) : treeTerm p σ m ≤ 1 :=
  Finset.prod_le_one fun _j _ => cov_le_one _ _

lemma treeTerm_mono_m {k : ℕ} (σ : Fin k → ℝ≥0∞) : Monotone (treeTerm p σ) := fun _ _ h =>
  Finset.prod_le_prod fun _j _ => cov_mono_m _ h

lemma treeTerm_mono_σ {k : ℕ} {σ σ' : Fin k → ℝ≥0∞} (h : ∀ j, σ j ≤ σ' j) (m : ℕ) :
    treeTerm p σ m ≤ treeTerm p σ' m :=
  Finset.prod_le_prod fun j _ => cov_mono_σ (h j) m

lemma treeTerm_of_all_one {k : ℕ} {σ : Fin k → ℝ≥0∞} (h : ∀ j, σ j = 1) (m : ℕ) :
    treeTerm p σ m = 1 := by
  simp [treeTerm, h]

lemma term_le_one (hq : q ≤ 1) {k : ℕ} (σ : Fin k → ℝ≥0∞) (u n : ℕ) : term p q σ u n ≤ 1 :=
  binomExp_le_one hq fun _ => treeTerm_le_one _ _

lemma term_mono_u {k : ℕ} (σ : Fin k → ℝ≥0∞) {u u' : ℕ} (h : u ≤ u') (n : ℕ) :
    term p q σ u n ≤ term p q σ u' n :=
  binomExp_mono fun f => treeTerm_mono_m σ (Nat.add_le_add_right h f)

lemma term_mono_n (hq : q ≤ 1) {k : ℕ} (σ : Fin k → ℝ≥0∞) (u : ℕ) {n n' : ℕ} (h : n ≤ n') :
    term p q σ u n ≤ term p q σ u n' :=
  binomExp_le_of_le hq h fun _ _ hf => treeTerm_mono_m σ (Nat.add_le_add_left hf u)

lemma term_mono_σ {k : ℕ} {σ σ' : Fin k → ℝ≥0∞} (h : ∀ j, σ j ≤ σ' j) (u n : ℕ) :
    term p q σ u n ≤ term p q σ' u n :=
  binomExp_mono fun _f => treeTerm_mono_σ h _

lemma term_of_all_one (hq : q ≤ 1) {k : ℕ} {σ : Fin k → ℝ≥0∞} (h : ∀ j, σ j = 1) (u n : ℕ) :
    term p q σ u n = 1 := by
  unfold term
  simp_rw [treeTerm_of_all_one h]
  exact binomExp_const hq n 1

/-! ### Recursions -/

/-- One more future presence draw: with probability `q` it lands on the candidate's instance. -/
theorem term_succ_n {k : ℕ} (σ : Fin k → ℝ≥0∞) (u n : ℕ) :
    term p q σ u (n + 1) = (1 - q) * term p q σ u n + q * term p q σ (u + 1) n := by
  unfold term
  rw [binomExp_succ]
  have : (fun f => treeTerm p σ (u + (f + 1))) = fun f => treeTerm p σ (u + 1 + f) := by
    funext f
    rw [← add_assoc, add_right_comm]
  rw [this]

/-- `B` presence draws into an empty list, then `n` more, is `n + B` draws. -/
theorem term_zero_add {k : ℕ} (σ : Fin k → ℝ≥0∞) (n B : ℕ) :
    term p q σ 0 (n + B) = binomExp B q (fun γ => term p q σ γ n) := by
  unfold term
  rw [binomExp_add]
  simp

/-- Linearity of binomial expectations under a weighted sum. -/
theorem sum_mul_binomExp {ι : Type} (s : Finset ι) (W : ι → ℝ≥0∞) (n : ℕ) (g : ι → ℕ → ℝ≥0∞) :
    ∑ x ∈ s, W x * binomExp n q (g x) = binomExp n q (fun f => ∑ x ∈ s, W x * g x f) := by
  unfold binomExp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-! ### Expectations over a random leaf -/

/-- `E[1 - X] = 1 - E[X]` for `X ≤ 1` under a probability weighting. -/
theorem sum_mul_one_sub {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (x : V → ℝ≥0∞) (hx : ∀ v, x v ≤ 1) :
    ∑ v, w v * (1 - x v) = 1 - ∑ v, w v * x v := by
  have hle : ∑ v, w v * x v ≤ 1 := by
    rw [← hw]
    exact Finset.sum_le_sum fun v _ => mul_le_of_le_one_right' (hx v)
  refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top one_ne_top hle) ?_
  rw [← Finset.sum_add_distrib]
  conv_rhs => rw [← hw]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_add, tsub_add_cancel_of_le (hx v), mul_one]

/-- One tree, one random fresh leaf, general form: if the expected unrevealed fraction is
`(1 - σ) κ`, the covering probability with `m` further targets is `1 - (1 - σ) κ (1 - p)^m`. -/
theorem cov_expect_gen {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ κ : ℝ≥0∞) (σ' : V → ℝ≥0∞) (_hσ' : ∀ v, σ' v ≤ 1)
    (h : ∑ v, w v * (1 - σ' v) = (1 - σ) * κ) (m : ℕ) :
    ∑ v, w v * cov p (σ' v) m = 1 - (1 - σ) * κ * (1 - p) ^ m := by
  unfold cov
  rw [sum_mul_one_sub w hw _ fun v => mul_le_one' tsub_le_self (pow_le_one₀ zero_le tsub_le_self)]
  congr 1
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, h]

/-- One tree, one random fresh leaf: if the expected unrevealed fraction shrinks by the factor
`1 - p`, the covering probability with `m` further targets becomes that with `m + 1`. -/
theorem cov_expect {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ : ℝ≥0∞) (σ' : V → ℝ≥0∞) (hσ' : ∀ v, σ' v ≤ 1)
    (h : ∑ v, w v * (1 - σ' v) = (1 - σ) * (1 - p)) (m : ℕ) :
    ∑ v, w v * cov p (σ' v) m = cov p σ (m + 1) := by
  rw [cov_expect_gen w hw σ (1 - p) σ' hσ' h m, cov, pow_succ]
  ring_nf

/-- Independent fresh leaves in the `k` trees, general form. -/
theorem treeTerm_expect_gen {k : ℕ} {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ : Fin k → ℝ≥0∞) (κ : ℝ≥0∞) (σ' : Fin k → V → ℝ≥0∞) (hσ' : ∀ j v, σ' j v ≤ 1)
    (h : ∀ j, ∑ v, w v * (1 - σ' j v) = (1 - σ j) * κ) (m : ℕ) :
    ∑ ℓ : Fin k → V, (∏ j, w (ℓ j)) * treeTerm p (fun j => σ' j (ℓ j)) m =
      ∏ j, (1 - (1 - σ j) * κ * (1 - p) ^ m) := by
  unfold treeTerm
  simp_rw [← Finset.prod_mul_distrib]
  have hc : ∀ j, 1 - (1 - σ j) * κ * (1 - p) ^ m = ∑ v, w v * cov p (σ' j v) m := fun j =>
    (cov_expect_gen w hw (σ j) κ (σ' j) (hσ' j) (h j) m).symm
  simp_rw [hc]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- A fresh candidate's own leaves: its covering indicators average to the revealed fractions. -/
theorem treeTerm_expect_one {k : ℕ} {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ : Fin k → ℝ≥0∞) (σ' : Fin k → V → ℝ≥0∞) (hσ' : ∀ j v, σ' j v ≤ 1)
    (h : ∀ j, ∑ v, w v * (1 - σ' j v) = 1 - σ j) (m : ℕ) :
    ∑ ℓ : Fin k → V, (∏ j, w (ℓ j)) * treeTerm p (fun j => σ' j (ℓ j)) m = treeTerm p σ m := by
  rw [treeTerm_expect_gen w hw σ 1 σ' hσ' (fun j => by rw [h j, mul_one]) m]
  simp [treeTerm, cov]

/-- Independent fresh leaves in the `k` trees. -/
theorem treeTerm_expect {k : ℕ} {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ : Fin k → ℝ≥0∞) (σ' : Fin k → V → ℝ≥0∞) (hσ' : ∀ j v, σ' j v ≤ 1)
    (h : ∀ j, ∑ v, w v * (1 - σ' j v) = (1 - σ j) * (1 - p)) (m : ℕ) :
    ∑ ℓ : Fin k → V, (∏ j, w (ℓ j)) * treeTerm p (fun j => σ' j (ℓ j)) m =
      treeTerm p σ (m + 1) := by
  unfold treeTerm
  simp_rw [← Finset.prod_mul_distrib]
  have hc : ∀ j, cov p (σ j) (m + 1) = ∑ v, w v * cov p (σ' j v) m := fun j =>
    (cov_expect w hw (σ j) (σ' j) (hσ' j) (h j) m).symm
  simp_rw [hc]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **The hit identity.** A target on the candidate's instance with `u + 1` present presences
reveals fresh leaves (shrinking each tree's unrevealed fraction by `1 - p` in expectation),
consumes one presence, and draws one replacement presence (landing on the instance with
probability `q`); with `n + 1 → n` future draws the expected term is unchanged. -/
theorem term_hit_expect {k : ℕ} {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ : Fin k → ℝ≥0∞) (σ' : Fin k → V → ℝ≥0∞) (hσ' : ∀ j v, σ' j v ≤ 1)
    (h : ∀ j, ∑ v, w v * (1 - σ' j v) = (1 - σ j) * (1 - p)) (u n : ℕ) :
    ∑ ℓ : Fin k → V, (∏ j, w (ℓ j)) *
        ((1 - q) * term p q (fun j => σ' j (ℓ j)) u n + q * term p q (fun j => σ' j (ℓ j)) (u + 1) n) =
      term p q σ (u + 1) (n + 1) := by
  simp_rw [← term_succ_n]
  unfold term
  rw [sum_mul_binomExp]
  congr 1
  funext f
  rw [treeTerm_expect w hw σ σ' hσ' h (u + f), add_right_comm u f 1]


/-! ### Shifted terms -/

/-- `term` with `θ` extra guaranteed presences, averaged against `C(F, θ) x^θ`: the covering term
of a candidate when each of `F` *future* candidates lands on its instance and is later revealed by
a landing with probability at most `x` (union-bound style: no `(1 - x)` factors). -/
noncomputable def Fterm (p q : ℝ≥0∞) {k : ℕ} (σ : Fin k → ℝ≥0∞) (u n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    ℝ≥0∞ :=
  ∑ θ ∈ Finset.range (F + 1), (F.choose θ : ℝ≥0∞) * x ^ θ * term p q σ (u + θ) n

/-- Pascal's rule for weighted sums `Σ_θ C(F, θ) x^θ a θ`. -/
theorem choose_sum_succ (x : ℝ≥0∞) (F : ℕ) (a : ℕ → ℝ≥0∞) :
    ∑ θ ∈ Finset.range (F + 2), ((F + 1).choose θ : ℝ≥0∞) * x ^ θ * a θ =
      ∑ θ ∈ Finset.range (F + 1), (F.choose θ : ℝ≥0∞) * x ^ θ * a θ +
        x * ∑ θ ∈ Finset.range (F + 1), (F.choose θ : ℝ≥0∞) * x ^ θ * a (θ + 1) := by
  have hL : ∑ θ ∈ Finset.range (F + 2), ((F + 1).choose θ : ℝ≥0∞) * x ^ θ * a θ =
      ∑ θ ∈ Finset.range (F + 1), ((F.choose θ : ℝ≥0∞) + F.choose (θ + 1)) * x ^ (θ + 1) * a (θ + 1) +
        a 0 := by
    rw [Finset.sum_range_succ' (fun θ => ((F + 1).choose θ : ℝ≥0∞) * x ^ θ * a θ)]
    simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, one_mul]
  have hR : ∑ θ ∈ Finset.range (F + 1), (F.choose θ : ℝ≥0∞) * x ^ θ * a θ =
      ∑ θ ∈ Finset.range (F + 1), (F.choose (θ + 1) : ℝ≥0∞) * x ^ (θ + 1) * a (θ + 1) + a 0 := by
    rw [Finset.sum_range_succ' (fun θ => (F.choose θ : ℝ≥0∞) * x ^ θ * a θ),
      Finset.sum_range_succ (fun θ => (F.choose (θ + 1) : ℝ≥0∞) * x ^ (θ + 1) * a (θ + 1))]
    simp [Nat.choose_succ_self]
  rw [hL, hR, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [pow_succ]
  ring

/-- **Pascal's rule for `Fterm`**: one more future candidate is either never revealed, or lands
and is revealed (weight `x`), which acts as one more presence. -/
theorem Fterm_succ {k : ℕ} (σ : Fin k → ℝ≥0∞) (u n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    Fterm p q σ u n x (F + 1) = Fterm p q σ u n x F + x * Fterm p q σ (u + 1) n x F := by
  unfold Fterm
  rw [choose_sum_succ x F (fun t => term p q σ (u + t) n)]
  congr 2
  exact Finset.sum_congr rfl fun t _ => by rw [← add_assoc, add_right_comm u t 1]

@[simp] theorem Fterm_zero {k : ℕ} (σ : Fin k → ℝ≥0∞) (u n : ℕ) (x : ℝ≥0∞) :
    Fterm p q σ u n x 0 = term p q σ u n := by
  simp [Fterm]

theorem term_le_Fterm {k : ℕ} (σ : Fin k → ℝ≥0∞) (u n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    term p q σ u n ≤ Fterm p q σ u n x F := by
  unfold Fterm
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun t _ => zero_le)
    (Finset.mem_range.2 (Nat.succ_pos F)))
  simp

theorem Fterm_mono_F {k : ℕ} (σ : Fin k → ℝ≥0∞) (u n : ℕ) (x : ℝ≥0∞) {F F' : ℕ} (h : F ≤ F') :
    Fterm p q σ u n x F ≤ Fterm p q σ u n x F' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Fterm_succ]; exact le_self_add)

theorem Fterm_mono_x {k : ℕ} (σ : Fin k → ℝ≥0∞) (u n : ℕ) {x x' : ℝ≥0∞} (h : x ≤ x') (F : ℕ) :
    Fterm p q σ u n x F ≤ Fterm p q σ u n x' F := by
  unfold Fterm
  gcongr with t _

theorem Fterm_mono_u {k : ℕ} (σ : Fin k → ℝ≥0∞) {u u' : ℕ} (h : u ≤ u') (n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    Fterm p q σ u n x F ≤ Fterm p q σ u' n x F := by
  unfold Fterm
  gcongr with t _
  exact term_mono_u σ (Nat.add_le_add_right h t) n

theorem Fterm_mono_n (hq : q ≤ 1) {k : ℕ} (σ : Fin k → ℝ≥0∞) (u : ℕ) {n n' : ℕ} (h : n ≤ n')
    (x : ℝ≥0∞) (F : ℕ) : Fterm p q σ u n x F ≤ Fterm p q σ u n' x F := by
  unfold Fterm
  gcongr with t _
  exact term_mono_n hq σ _ h

theorem Fterm_mono_σ {k : ℕ} {σ σ' : Fin k → ℝ≥0∞} (h : ∀ j, σ j ≤ σ' j) (u n : ℕ) (x : ℝ≥0∞)
    (F : ℕ) : Fterm p q σ u n x F ≤ Fterm p q σ' u n x F := by
  unfold Fterm
  gcongr with t _
  exact term_mono_σ h _ _

/-- Linearity: a weighted sum of `Fterm`s is the `Fterm`-combination of the weighted sums. -/
theorem sum_mul_Fterm {ι : Type} (s : Finset ι) (W : ι → ℝ≥0∞) {k : ℕ} (σ : ι → Fin k → ℝ≥0∞)
    (U : ι → ℕ) (n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    ∑ i ∈ s, W i * Fterm p q (σ i) (U i) n x F =
      ∑ t ∈ Finset.range (F + 1), (F.choose t : ℝ≥0∞) * x ^ t *
        ∑ i ∈ s, W i * term p q (σ i) (U i + t) n := by
  unfold Fterm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring

/-- `term_succ_n` for `Fterm`. -/
theorem Fterm_succ_n {k : ℕ} (σ : Fin k → ℝ≥0∞) (u n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    Fterm p q σ u (n + 1) x F = (1 - q) * Fterm p q σ u n x F + q * Fterm p q σ (u + 1) n x F := by
  unfold Fterm
  simp_rw [term_succ_n, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by ring
  · exact Finset.sum_congr rfl fun t _ => by rw [add_right_comm u t 1]; ring

/-- The expectation of `term` under one fresh uniform leaf per tree (general weights). -/
theorem term_expect {k : ℕ} {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ : Fin k → ℝ≥0∞) (σ' : Fin k → V → ℝ≥0∞) (hσ' : ∀ j v, σ' j v ≤ 1)
    (h : ∀ j, ∑ v, w v * (1 - σ' j v) = (1 - σ j) * (1 - p)) (u n : ℕ) :
    ∑ ℓ : Fin k → V, (∏ j, w (ℓ j)) * term p q (fun j => σ' j (ℓ j)) u n =
      term p q σ (u + 1) n := by
  unfold term
  rw [sum_mul_binomExp]
  congr 1
  funext f
  rw [treeTerm_expect w hw σ σ' hσ' h (u + f), add_right_comm u f 1]

/-- `term_expect` for `Fterm`. -/
theorem Fterm_expect {k : ℕ} {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ : Fin k → ℝ≥0∞) (σ' : Fin k → V → ℝ≥0∞) (hσ' : ∀ j v, σ' j v ≤ 1)
    (h : ∀ j, ∑ v, w v * (1 - σ' j v) = (1 - σ j) * (1 - p)) (u n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    ∑ ℓ : Fin k → V, (∏ j, w (ℓ j)) * Fterm p q (fun j => σ' j (ℓ j)) u n x F =
      Fterm p q σ (u + 1) n x F := by
  rw [sum_mul_Fterm]
  unfold Fterm
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [term_expect w hw σ σ' hσ' h (u + t) n, add_right_comm u t 1]

/-- `term_hit_expect` for `Fterm`. -/
theorem Fterm_hit_expect {k : ℕ} {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ : Fin k → ℝ≥0∞) (σ' : Fin k → V → ℝ≥0∞) (hσ' : ∀ j v, σ' j v ≤ 1)
    (h : ∀ j, ∑ v, w v * (1 - σ' j v) = (1 - σ j) * (1 - p)) (u n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    ∑ ℓ : Fin k → V, (∏ j, w (ℓ j)) *
        ((1 - q) * Fterm p q (fun j => σ' j (ℓ j)) u n x F +
          q * Fterm p q (fun j => σ' j (ℓ j)) (u + 1) n x F) =
      Fterm p q σ (u + 1) (n + 1) x F := by
  simp_rw [← Fterm_succ_n]
  rw [sum_mul_Fterm]
  unfold Fterm
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [add_right_comm u 1 t, ← term_hit_expect w hw σ σ' hσ' h (u + t) n]
  simp_rw [← term_succ_n]

/-- `term_zero_add` with a shift: `t` presences and `n + B` draws is `B` draws into `t`, then `n`. -/
theorem term_shift_add {k : ℕ} (σ : Fin k → ℝ≥0∞) (t n B : ℕ) :
    term p q σ t (n + B) = binomExp B q (fun γ => term p q σ (t + γ) n) := by
  unfold term
  rw [binomExp_add]
  congr 1
  funext γ
  congr 1
  funext f
  rw [add_assoc]


/-- The expectation of `term` over a fresh candidate's own uniform leaves: the covering
indicators average to the revealed fractions. -/
theorem term_expect_one {k : ℕ} {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ : Fin k → ℝ≥0∞) (σ' : Fin k → V → ℝ≥0∞) (hσ' : ∀ j v, σ' j v ≤ 1)
    (h : ∀ j, ∑ v, w v * (1 - σ' j v) = 1 - σ j) (u n : ℕ) :
    ∑ ℓ : Fin k → V, (∏ j, w (ℓ j)) * term p q (fun j => σ' j (ℓ j)) u n = term p q σ u n := by
  unfold term
  rw [sum_mul_binomExp]
  congr 1
  funext f
  exact treeTerm_expect_one w hw σ σ' hσ' h (u + f)

/-- `term_expect_one` for `Fterm`. -/
theorem Fterm_expect_one {k : ℕ} {V : Type} [Fintype V] (w : V → ℝ≥0∞) (hw : ∑ v, w v = 1)
    (σ : Fin k → ℝ≥0∞) (σ' : Fin k → V → ℝ≥0∞) (hσ' : ∀ j v, σ' j v ≤ 1)
    (h : ∀ j, ∑ v, w v * (1 - σ' j v) = 1 - σ j) (u n : ℕ) (x : ℝ≥0∞) (F : ℕ) :
    ∑ ℓ : Fin k → V, (∏ j, w (ℓ j)) * Fterm p q (fun j => σ' j (ℓ j)) u n x F =
      Fterm p q σ u n x F := by
  rw [sum_mul_Fterm]
  unfold Fterm
  exact Finset.sum_congr rfl fun t _ => by rw [term_expect_one w hw σ σ' hσ' h (u + t) n]

end SphincsG.ITSR.ITSRGRC.Proof
