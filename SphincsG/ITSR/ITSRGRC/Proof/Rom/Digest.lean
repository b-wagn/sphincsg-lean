import SphincsG.ITSR.ITSRGRC.Proof.Rom.Balance

/-!
# Distributional facts for the potential argument

* `digest_balanced`: the map `y ↦ (inst y, leaves y)` from `H_msg` digests to
  instance × leaf vector has fibres of equal size (FIPS 205 reads the three components off
  disjoint byte ranges of a uniform digest; proved in `Rom/Balance.lean`). Consequently a fresh
  digest has a uniform instance and independent uniform leaves (`sum_uniform_digest`).
* `sum_revealed_insert`, `sum_indicator_insert`: one fresh leaf shrinks the expected unrevealed
  fraction of a tree by the factor `1 - 2^{-a}`, for the revealed set of an instance and for the
  indicator of a fixed leaf.
* `sum_uniform_inst`: a fresh presence lands on a fixed instance with probability `2^{-h}`.
* `sum_uniform_prepared`: the multiplicity of a fixed instance in a fresh prepared list is
  binomial.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof



variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- **Balance of the digest split**: every pair (instance, leaf vector) has the same number of
digests. -/
theorem digest_balanced (I : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) :
    (Finset.univ.filter fun y : Dig gp => instOf y = I ∧ leafVec y = ℓ).card *
        (Fintype.card (Inst gp) * Fintype.card (LeafIdx gp) ^ gp.params.toParams.k) =
      Fintype.card (Dig gp) :=
  digest_balanced' I ℓ

/-- `(c - a)/c = 1 - a/c` for `a ≤ c`. -/
theorem cast_sub_mul_inv {c a : ℕ} (hc : 0 < c) (_h : a ≤ c) :
    ((c - a : ℕ) : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹ = 1 - (a : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.natCast_sub, ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.2 (by exact_mod_cast hc.ne')),
    ENNReal.mul_inv_cancel (by exact_mod_cast hc.ne') (natCast_ne_top _)]

/-- `(c - 1)/c = 1 - 1/c`. -/
theorem cast_pred_mul_inv {c : ℕ} (hc : 0 < c) :
    ((c - 1 : ℕ) : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹ = 1 - (c : ℝ≥0∞)⁻¹ := by
  rw [cast_sub_mul_inv hc hc, Nat.cast_one, one_mul]

/-- A uniform digest: the instance is uniform and the leaves are independent and uniform. -/
theorem sum_uniform_digest (G : Inst gp → (Fin gp.params.toParams.k → LeafIdx gp) → ℝ≥0∞) :
    ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ * G (instOf y) (leafVec y) =
      ∑ I, ∑ ℓ, qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * G I ℓ := by
  classical
  have hfib : ∀ (I : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp),
      ((Finset.univ.filter fun y : Dig gp => (instOf y, leafVec y) = (I, ℓ)).card : ℝ≥0∞) *
        (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ = qInst gp * ∏ _j : Fin gp.params.toParams.k, pLeaf gp := by
    intro I ℓ
    have h := digest_balanced I ℓ
    simp_rw [Prod.mk.injEq]
    set fib := (Finset.univ.filter fun y : Dig gp => instOf y = I ∧ leafVec y = ℓ).card with hfibdef
    have hD : (Fintype.card (Dig gp) : ℝ≥0∞) =
        (fib : ℝ≥0∞) * ((Fintype.card (Inst gp) : ℝ≥0∞) * (Fintype.card (LeafIdx gp) : ℝ≥0∞) ^
          gp.params.toParams.k) := by
      rw [← h]; push_cast; ring
    have hfib0 : (fib : ℝ≥0∞) ≠ 0 := by
      intro h0
      have : (Fintype.card (Dig gp) : ℝ≥0∞) = 0 := by rw [hD, h0, zero_mul]
      exact (Fintype.card_pos (α := Dig gp)).ne' (by exact_mod_cast this)
    have hI0 : (Fintype.card (Inst gp) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    have hL0 : (Fintype.card (LeafIdx gp) : ℝ≥0∞) ^ gp.params.toParams.k ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast Fintype.card_pos.ne')
    rw [hD, ENNReal.mul_inv (Or.inl hfib0) (Or.inl (natCast_ne_top _)), ← mul_assoc,
      ENNReal.mul_inv_cancel hfib0 (natCast_ne_top _), one_mul,
      ENNReal.mul_inv (Or.inl hI0) (Or.inl (natCast_ne_top _)), ENNReal.inv_pow,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [pLeaf, qInst]
  calc ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ * G (instOf y) (leafVec y)
      = ∑ y : Dig gp, (fun p => (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ * G p.1 p.2) (instOf y, leafVec y) :=
        rfl
    _ = ∑ p : Inst gp × (Fin gp.params.toParams.k → LeafIdx gp),
          ∑ y ∈ Finset.univ.filter (fun y : Dig gp => (instOf y, leafVec y) = p),
            (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ * G p.1 p.2 := by
        rw [← Finset.sum_fiberwise Finset.univ (fun y : Dig gp => (instOf y, leafVec y))]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y hy => ?_
        rw [(Finset.mem_filter.1 hy).2]
    _ = ∑ p : Inst gp × (Fin gp.params.toParams.k → LeafIdx gp),
          qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * G p.1 p.2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hfib p.1 p.2]
    _ = _ := Fintype.sum_prod_type _

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- A uniform digest, as the output distribution of the sampler. -/
theorem sum_probOutput_digest (G : Inst gp → (Fin gp.params.toParams.k → LeafIdx gp) → ℝ≥0∞) :
    ∑ y : Dig gp, Pr{let x ← ($ᵗ Dig gp : ProbComp _)}[x = y] * G (instOf y) (leafVec y) =
      ∑ I, ∑ ℓ, qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * G I ℓ := by
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]
  exact sum_uniform_digest G

/-! ### One fresh leaf -/

omit [SampleableType (Bytes gp.params.m)] in
/-- Inserting a uniform leaf into a set of revealed leaves: the expected unrevealed fraction
shrinks by `1 - 2^{-a}`. -/
theorem sum_revealed_insert (S : Finset (LeafIdx gp)) :
    ∑ v : LeafIdx gp, pLeaf gp * (1 - ((insert v S).card : ℝ≥0∞) * pLeaf gp) =
      (1 - (S.card : ℝ≥0∞) * pLeaf gp) * (1 - pLeaf gp) := by
  classical
  have hcpos : 0 < Fintype.card (LeafIdx gp) := Fintype.card_pos
  have hsub : ∀ T : Finset (LeafIdx gp), 1 - (T.card : ℝ≥0∞) * pLeaf gp =
      ((Fintype.card (LeafIdx gp) - T.card : ℕ) : ℝ≥0∞) * pLeaf gp := fun T =>
    (cast_sub_mul_inv hcpos (Finset.card_le_univ T)).symm
  simp_rw [hsub]
  -- the counting identity
  have hcount : ∑ v : LeafIdx gp, (Fintype.card (LeafIdx gp) - (insert v S).card : ℕ) =
      (Fintype.card (LeafIdx gp) - S.card) * (Fintype.card (LeafIdx gp) - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ S)]
    have h1 : ∀ v ∈ Finset.univ.filter (fun v : LeafIdx gp => v ∈ S),
        Fintype.card (LeafIdx gp) - (insert v S).card = Fintype.card (LeafIdx gp) - S.card := by
      intro v hv
      rw [Finset.card_insert_of_mem (Finset.mem_filter.1 hv).2]
    have h2 : ∀ v ∈ Finset.univ.filter (fun v : LeafIdx gp => v ∉ S),
        Fintype.card (LeafIdx gp) - (insert v S).card =
          Fintype.card (LeafIdx gp) - S.card - 1 := by
      intro v hv
      rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hv).2]
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul]
    have hin : (Finset.univ.filter fun v : LeafIdx gp => v ∈ S).card = S.card := by
      congr 1; ext v; simp
    have hout : (Finset.univ.filter fun v : LeafIdx gp => ¬ v ∈ S).card =
        Fintype.card (LeafIdx gp) - S.card := by
      have hc : (Finset.univ.filter fun v : LeafIdx gp => ¬ v ∈ S) =
          (Finset.univ.filter fun v : LeafIdx gp => v ∈ S)ᶜ := by ext v; simp
      rw [hc, Finset.card_compl, hin]
    rw [hin, hout]
    have hS : S.card ≤ Fintype.card (LeafIdx gp) := Finset.card_le_univ S
    rcases Nat.eq_zero_or_pos (Fintype.card (LeafIdx gp) - S.card) with h0 | hpos'
    · rw [h0]; simp
    · calc S.card * (Fintype.card (LeafIdx gp) - S.card) +
          (Fintype.card (LeafIdx gp) - S.card) * (Fintype.card (LeafIdx gp) - S.card - 1)
          = (Fintype.card (LeafIdx gp) - S.card) *
              (S.card + (Fintype.card (LeafIdx gp) - S.card - 1)) := by ring
        _ = _ := by congr 1; omega
  calc ∑ v : LeafIdx gp, pLeaf gp *
        (((Fintype.card (LeafIdx gp) - (insert v S).card : ℕ) : ℝ≥0∞) * pLeaf gp)
      = ((∑ v : LeafIdx gp, (Fintype.card (LeafIdx gp) - (insert v S).card : ℕ) : ℕ) : ℝ≥0∞) *
          (pLeaf gp * pLeaf gp) := by
        rw [Nat.cast_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = (((Fintype.card (LeafIdx gp) - S.card : ℕ) : ℝ≥0∞) *
          ((Fintype.card (LeafIdx gp) - 1 : ℕ) : ℝ≥0∞)) * (pLeaf gp * pLeaf gp) := by
        rw [hcount, Nat.cast_mul]
    _ = ((Fintype.card (LeafIdx gp) - S.card : ℕ) : ℝ≥0∞) * pLeaf gp *
          (((Fintype.card (LeafIdx gp) - 1 : ℕ) : ℝ≥0∞) * pLeaf gp) := by ring
    _ = _ := by rw [cast_pred_mul_inv hcpos]

omit [SampleableType (Bytes gp.params.m)] in
/-- The indicator of a fixed leaf after inserting a uniform leaf: the expected unrevealed
indicator shrinks by `1 - 2^{-a}`. -/
theorem sum_indicator_insert (S : Finset (LeafIdx gp)) (l : LeafIdx gp) :
    ∑ v : LeafIdx gp, pLeaf gp * (1 - if l ∈ insert v S then (1 : ℝ≥0∞) else 0) =
      (1 - if l ∈ S then (1 : ℝ≥0∞) else 0) * (1 - pLeaf gp) := by
  classical
  by_cases hl : l ∈ S
  · simp [hl, Finset.mem_insert_of_mem hl]
  · have hcard : (Finset.univ.filter fun v : LeafIdx gp => ¬v = l).card =
        Fintype.card (LeafIdx gp) - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ]
    have hnot : ∀ v : LeafIdx gp, (if l ∈ insert v S then (1 : ℝ≥0∞) else 0) =
        if v = l then 1 else 0 := by
      intro v
      by_cases hv : v = l
      · subst hv; simp
      · rw [ite_eq_right hv, ite_eq_right]
        simp [hl, Ne.symm hv]
    simp_rw [hnot]
    rw [ite_eq_right hl, tsub_zero, one_mul]
    have h2 : ∀ v : LeafIdx gp, pLeaf gp * (1 - if v = l then (1 : ℝ≥0∞) else 0) =
        if v = l then 0 else pLeaf gp := by
      intro v
      by_cases hv : v = l <;> simp [hv]
    simp_rw [h2]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, hcard]
    exact cast_pred_mul_inv Fintype.card_pos

omit [SampleableType (Bytes gp.params.m)] in
/-- The uniform weights on leaves sum to one. -/
theorem sum_pLeaf : ∑ _v : LeafIdx gp, pLeaf gp = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (natCast_ne_top _)

/-! ### Fresh instances -/

omit [SampleableType (Bytes gp.params.m)] in
/-- Averaging over a uniform instance a quantity that depends only on whether it is `J`. -/
theorem sum_uniform_ite (E₁ E₀ : ℝ≥0∞) (J : Inst gp) :
    ∑ a : Inst gp, qInst gp * (if a = J then E₁ else E₀) = (1 - qInst gp) * E₀ + qInst gp * E₁ := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ J), ite_eq_left rfl]
  have h : ∀ a ∈ Finset.univ.erase J, qInst gp * (if a = J then E₁ else E₀) = qInst gp * E₀ := by
    intro a ha
    rw [ite_eq_right (Finset.ne_of_mem_erase ha)]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ J),
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc, cast_pred_mul_inv Fintype.card_pos]

omit [SampleableType (Bytes gp.params.m)] in
/-- A uniform instance lands on `J` with probability `2^{-h}`. -/
theorem sum_uniform_inst (F : ℕ → ℝ≥0∞) (u : ℕ) (J : Inst gp) :
    ∑ I' : Inst gp, qInst gp * F (u + if I' = J then 1 else 0) =
      (1 - qInst gp) * F u + qInst gp * F (u + 1) := by
  have : ∀ I' : Inst gp, F (u + if I' = J then 1 else 0) = if I' = J then F (u + 1) else F u := by
    intro I'
    split_ifs <;> rfl
  simp_rw [this]
  exact sum_uniform_ite _ _ J

/-- The number of coordinates of `f` equal to `J`. -/
def cnt {n : ℕ} (J : Inst gp) (f : Fin n → Inst gp) : ℕ := ∑ i, if f i = J then 1 else 0

omit [SampleableType (Bytes gp.params.m)] in
theorem cnt_cons {n : ℕ} (J a : Inst gp) (g : Fin n → Inst gp) :
    cnt J (Fin.cons a g : Fin (n + 1) → Inst gp) = (if a = J then 1 else 0) + cnt J g := by
  unfold cnt
  rw [Fin.sum_univ_succ]
  simp

omit [SampleableType (Bytes gp.params.m)] in
/-- The multiplicity of `J` among `n` independent uniform instances is `Bin(n, 2^{-h})`. -/
theorem sum_uniform_fun (F : ℕ → ℝ≥0∞) (J : Inst gp) :
    ∀ n : ℕ, ∑ f : Fin n → Inst gp, qInst gp ^ n * F (cnt J f) = binomExp n (qInst gp) F
  | 0 => by simp [cnt]
  | n + 1 => by
      classical
      rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Inst gp)
        (fun p => qInst gp ^ (n + 1) * F (cnt J (Fin.cons p.1 p.2))) _ (fun p => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [cnt_cons, pow_succ]
      have h : ∀ a : Inst gp, ∑ g : Fin n → Inst gp, qInst gp ^ n * F ((if a = J then 1 else 0) + cnt J g) =
          if a = J then binomExp n (qInst gp) (fun γ => F (γ + 1)) else binomExp n (qInst gp) F := by
        intro a
        split_ifs with ha
        · simp_rw [add_comm (1 : ℕ)]
          exact sum_uniform_fun (fun γ => F (γ + 1)) J n
        · simp_rw [zero_add]
          exact sum_uniform_fun F J n
      have h' : ∀ a : Inst gp, ∑ g : Fin n → Inst gp,
          qInst gp ^ n * qInst gp * F ((if a = J then 1 else 0) + cnt J g) =
            qInst gp * (if a = J then binomExp n (qInst gp) (fun γ => F (γ + 1))
              else binomExp n (qInst gp) F) := by
        intro a
        rw [← h a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      simp_rw [h']
      rw [binomExp_succ]
      exact sum_uniform_ite _ _ J

omit [SampleableType (Bytes gp.params.m)] in
/-- The multiplicity of `J` in a fresh prepared list is `Bin(B, 2^{-h})`. -/
theorem sum_uniform_prepared (F : ℕ → ℝ≥0∞) (J : Inst gp) :
    ∑ v : ITSRGRC.Prepared (Inst gp) gp.params.B,
        Pr{let x ← ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B : ProbComp _)}[x = v] * F (uCount v J) =
      binomExp gp.params.B (qInst gp) F := by
  classical
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]
  rw [← sum_uniform_fun F J gp.params.B]
  have hcard : (Fintype.card (ITSRGRC.Prepared (Inst gp) gp.params.B) : ℝ≥0∞)⁻¹ =
      qInst gp ^ gp.params.B := by
    rw [Fintype.card_congr (arrayVectorEquivFin (Inst gp) gp.params.B), Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  refine Fintype.sum_equiv (arrayVectorEquivFin (Inst gp) gp.params.B) _ _ fun v => ?_
  rw [hcard]
  rfl

end SphincsG.ITSR.ITSRGRC.Proof
