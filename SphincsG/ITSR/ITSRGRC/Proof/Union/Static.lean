import SphincsG.ITSR.ITSRGRC.Proof.Rom.Digest

/-!
# Static covering probabilities

The union-bound proof reads the revealed leaves off a *pre-sampled* family of presences: `N`
instances `P : Fin N → Inst` with leaf vectors `Lv : Fin N → (Fin k → LeafIdx)`, all uniform
and independent. A hit on presence `p` reveals the leaves `Lv p` on instance `P p`, so the
leaves revealed on `I` are among `{Lv p j : P p = I}`.

* `CoveredBy P Lv I ℓ F`: every coordinate `j ∈ F` of the digest `(I, ℓ)` is among the presence
  leaves of its instance.
* `prob_coveredBy`: for a fixed digest, the probability over the presences is
  `Γ_{|F|}(N) = Σ_γ Bin(N, 2^{-h})(γ) (1 - (1 - 2^{-a})^γ)^{|F|}` (`coverProbJ`), independent
  of the digest. This is claim C4 of the pilot note (the search term) with `N` presences in
  place of `r` challenges.
* `sum_uniform_digest_match`: a uniform digest has a prescribed instance and prescribed leaves
  on `W` with probability `2^{-h} 2^{-a |W|}` (claim C6: the digest structure of a pulled entry).

Only elementary counting over independent uniform draws is used; the lemmas on the digest
split (`Rom/Digest.lean`, `Rom/Balance.lean`) and binomial expectations (`Rom/Binomial.lean`)
are shared with the potential-method proof.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams}

/-- `Γ_j(N)`: the probability that `j` fixed leaves of a fixed instance are all among the
presence leaves of that instance, `N` presences. -/
noncomputable def coverProbJ (N j : ℕ) (ph pa : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ γ ∈ Finset.range (N + 1), binomPMF N γ ph * (1 - (1 - pa) ^ γ) ^ j

theorem coverProbJ_eq_binomExp (N j : ℕ) (ph pa : ℝ≥0∞) :
    coverProbJ N j ph pa = binomExp N ph (fun g => (1 - (1 - pa) ^ g) ^ j) := rfl

theorem coverProb_eq_coverProbJ (N k : ℕ) (ph pa : ℝ≥0∞) :
    coverProb N k ph pa = coverProbJ N k ph pa := by
  unfold coverProb coverProbFrom coverProbJ
  simp

/-- The leaf vectors of a family of presences. -/
abbrev Leaves (gp : ValidatedParams) (N : ℕ) := Fin N → Fin gp.params.toParams.k → LeafIdx gp

/-- The coordinates `F` of the digest `(I, ℓ)` are covered by the presence leaves. -/
def CoveredBy {N : ℕ} (P : Fin N → Inst gp) (Lv : Leaves gp N) (I : Inst gp)
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (F : Finset (Fin gp.params.toParams.k)) : Prop :=
  ∀ j ∈ F, ∃ p, P p = I ∧ Lv p j = ℓ j

instance {N : ℕ} (P : Fin N → Inst gp) (Lv : Leaves gp N) (I : Inst gp)
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (F : Finset (Fin gp.params.toParams.k)) :
    Decidable (CoveredBy P Lv I ℓ F) := by
  unfold CoveredBy; infer_instance

/-! ### Indicators as products -/

/-- The indicator of a bounded universal statement is the product of the indicators. -/
theorem ite_forall_mem_eq_prod {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (p : ι → Prop)
    [DecidablePred p] [Decidable (∀ i ∈ s, p i)] :
    (if ∀ i ∈ s, p i then (1 : ℝ≥0∞) else 0) =
      ∏ i, if i ∈ s then (if p i then (1 : ℝ≥0∞) else 0) else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_boole]
  congr

/-- `1 - [∀ ¬]` is `[∃]`. -/
theorem ite_exists_eq_one_sub {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    [Decidable (∃ i ∈ s, p i)] [Decidable (∀ i ∈ s, ¬ p i)] :
    (if ∃ i ∈ s, p i then (1 : ℝ≥0∞) else 0) = 1 - if ∀ i ∈ s, ¬ p i then (1 : ℝ≥0∞) else 0 := by
  by_cases h : ∃ i ∈ s, p i
  · rw [ite_eq_left h, ite_eq_right, tsub_zero]
    obtain ⟨i, hi, hp⟩ := h
    exact fun h' => h' i hi hp
  · rw [ite_eq_right h, ite_eq_left, tsub_self]
    intro i hi hp
    exact h ⟨i, hi, hp⟩

/-! ### One column of leaves -/

theorem card_fun_inv_eq_prod {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] :
    ((Fintype.card (D → R) : ℝ≥0∞))⁻¹ = ∏ _d : D, (Fintype.card R : ℝ≥0∞)⁻¹ := by
  rw [Fintype.card_fun, Finset.prod_const, Finset.card_univ, Nat.cast_pow, ENNReal.inv_pow]

theorem sum_card_inv_fun {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] :
    ∑ _f : D → R, (Fintype.card (D → R) : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (natCast_ne_top _)

/-- A uniform leaf differs from a fixed one with probability `1 - 2^{-a}`. -/
theorem sum_pLeaf_ne (v : LeafIdx gp) :
    ∑ x : LeafIdx gp, pLeaf gp * (if x ≠ v then (1 : ℝ≥0∞) else 0) = 1 - pLeaf gp := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  exact cast_pred_mul_inv Fintype.card_pos

/-- A uniform column of `N` leaves misses a fixed leaf on all of `G` with probability
`(1 - 2^{-a})^|G|`. -/
theorem sum_column_miss {N : ℕ} (G : Finset (Fin N)) (v : LeafIdx gp) :
    ∑ col : Fin N → LeafIdx gp, (Fintype.card (Fin N → LeafIdx gp) : ℝ≥0∞)⁻¹ *
        (if ∀ p ∈ G, col p ≠ v then (1 : ℝ≥0∞) else 0) =
      (1 - pLeaf gp) ^ G.card := by
  classical
  have hind : ∀ col : Fin N → LeafIdx gp, (if ∀ p ∈ G, col p ≠ v then (1 : ℝ≥0∞) else 0) =
      ∏ p, if p ∈ G then (if col p ≠ v then (1 : ℝ≥0∞) else 0) else 1 :=
    fun col => ite_forall_mem_eq_prod G (fun p => col p ≠ v)
  simp_rw [hind]
  rw [card_fun_inv_eq_prod]
  simp_rw [← Finset.prod_mul_distrib]
  have hswap : (∑ col : Fin N → LeafIdx gp, ∏ p, (Fintype.card (LeafIdx gp) : ℝ≥0∞)⁻¹ *
      (if p ∈ G then (if col p ≠ v then (1 : ℝ≥0∞) else 0) else 1)) =
      ∏ p, ∑ x : LeafIdx gp, (Fintype.card (LeafIdx gp) : ℝ≥0∞)⁻¹ *
        (if p ∈ G then (if x ≠ v then (1 : ℝ≥0∞) else 0) else 1) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hswap]
  have hfac : ∀ p : Fin N, ∑ x : LeafIdx gp, (Fintype.card (LeafIdx gp) : ℝ≥0∞)⁻¹ *
      (if p ∈ G then (if x ≠ v then (1 : ℝ≥0∞) else 0) else 1) =
      if p ∈ G then 1 - pLeaf gp else 1 := by
    intro p
    by_cases hp : p ∈ G
    · simp only [hp, ite_true]
      exact sum_pLeaf_ne v
    · simp only [hp, ite_false, mul_one]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (natCast_ne_top _)
  rw [Finset.prod_congr rfl fun p _ => hfac p, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- A uniform column of `N` leaves contains a fixed leaf somewhere on `G` with probability
`1 - (1 - 2^{-a})^|G|`. -/
theorem sum_column_hit {N : ℕ} (G : Finset (Fin N)) (v : LeafIdx gp) :
    ∑ col : Fin N → LeafIdx gp, (Fintype.card (Fin N → LeafIdx gp) : ℝ≥0∞)⁻¹ *
        (if ∃ p ∈ G, col p = v then (1 : ℝ≥0∞) else 0) =
      1 - (1 - pLeaf gp) ^ G.card := by
  have hind : ∀ col : Fin N → LeafIdx gp, (if ∃ p ∈ G, col p = v then (1 : ℝ≥0∞) else 0) =
      1 - if ∀ p ∈ G, ¬ col p = v then (1 : ℝ≥0∞) else 0 :=
    fun col => ite_exists_eq_one_sub G (fun p => col p = v)
  simp_rw [hind]
  rw [sum_mul_one_sub _ sum_card_inv_fun _ (fun col => by split_ifs <;> simp)]
  exact congrArg (1 - ·) (sum_column_miss G v)

/-! ### The leaf vectors -/

/-- The coordinates `F` of a fixed leaf vector are covered on a fixed set `G` of presences with
probability `(1 - (1 - 2^{-a})^|G|)^|F|`. -/
theorem sum_leaves_covered {N : ℕ} (G : Finset (Fin N)) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (F : Finset (Fin gp.params.toParams.k)) :
    ∑ Lv : Leaves gp N, (Fintype.card (Leaves gp N) : ℝ≥0∞)⁻¹ *
        (if ∀ j ∈ F, ∃ p ∈ G, Lv p j = ℓ j then (1 : ℝ≥0∞) else 0) =
      (1 - (1 - pLeaf gp) ^ G.card) ^ F.card := by
  classical
  -- transpose: columns indexed by the tree
  rw [Fintype.sum_equiv (Equiv.piComm fun (_ : Fin N) (_ : Fin gp.params.toParams.k) => LeafIdx gp)
    (fun Lv => (Fintype.card (Leaves gp N) : ℝ≥0∞)⁻¹ *
      (if ∀ j ∈ F, ∃ p ∈ G, Lv p j = ℓ j then (1 : ℝ≥0∞) else 0))
    (fun C => (Fintype.card (Leaves gp N) : ℝ≥0∞)⁻¹ *
      (if ∀ j ∈ F, ∃ p ∈ G, C j p = ℓ j then (1 : ℝ≥0∞) else 0))
    (fun Lv => rfl)]
  have hcard : (Fintype.card (Leaves gp N) : ℝ≥0∞)⁻¹ =
      ∏ _j : Fin gp.params.toParams.k, (Fintype.card (Fin N → LeafIdx gp) : ℝ≥0∞)⁻¹ := by
    rw [Fintype.card_congr (Equiv.piComm fun (_ : Fin N) (_ : Fin gp.params.toParams.k) => LeafIdx gp),
      Fintype.card_fun, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, ENNReal.inv_pow]
  have hind : ∀ C : Fin gp.params.toParams.k → Fin N → LeafIdx gp,
      (if ∀ j ∈ F, ∃ p ∈ G, C j p = ℓ j then (1 : ℝ≥0∞) else 0) =
        ∏ j, if j ∈ F then (if ∃ p ∈ G, C j p = ℓ j then (1 : ℝ≥0∞) else 0) else 1 :=
    fun C => ite_forall_mem_eq_prod F (fun j => ∃ p ∈ G, C j p = ℓ j)
  simp_rw [hind]
  rw [hcard]
  simp_rw [← Finset.prod_mul_distrib]
  have hswap : (∑ C : Fin gp.params.toParams.k → Fin N → LeafIdx gp, ∏ j,
      (Fintype.card (Fin N → LeafIdx gp) : ℝ≥0∞)⁻¹ *
        (if j ∈ F then (if ∃ p ∈ G, C j p = ℓ j then (1 : ℝ≥0∞) else 0) else 1)) =
      ∏ j, ∑ col : Fin N → LeafIdx gp, (Fintype.card (Fin N → LeafIdx gp) : ℝ≥0∞)⁻¹ *
        (if j ∈ F then (if ∃ p ∈ G, col p = ℓ j then (1 : ℝ≥0∞) else 0) else 1) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hswap]
  have hfac : ∀ j : Fin gp.params.toParams.k,
      ∑ col : Fin N → LeafIdx gp, (Fintype.card (Fin N → LeafIdx gp) : ℝ≥0∞)⁻¹ *
        (if j ∈ F then (if ∃ p ∈ G, col p = ℓ j then (1 : ℝ≥0∞) else 0) else 1) =
      if j ∈ F then 1 - (1 - pLeaf gp) ^ G.card else 1 := by
    intro j
    by_cases hj : j ∈ F
    · simp only [hj, ite_true]
      exact sum_column_hit G (ℓ j)
    · simp only [hj, ite_false, mul_one]
      exact sum_card_inv_fun
  rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-! ### The presences -/

theorem cnt_eq_card_filter {N : ℕ} (I : Inst gp) (P : Fin N → Inst gp) :
    cnt I P = (Finset.univ.filter fun p => P p = I).card := by
  unfold cnt
  rw [Finset.card_filter]

theorem coveredBy_iff {N : ℕ} (P : Fin N → Inst gp) (Lv : Leaves gp N) (I : Inst gp)
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (F : Finset (Fin gp.params.toParams.k)) :
    CoveredBy P Lv I ℓ F ↔ ∀ j ∈ F, ∃ p ∈ Finset.univ.filter (fun p => P p = I), Lv p j = ℓ j := by
  unfold CoveredBy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The search probability.** For a fixed digest `(I, ℓ)`, the probability over uniform
presences that its coordinates `F` are covered is `Γ_{|F|}(N)`. -/
theorem sum_presences_covered (N : ℕ) (I : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (F : Finset (Fin gp.params.toParams.k)) :
    ∑ P : Fin N → Inst gp, ∑ Lv : Leaves gp N,
        (Fintype.card (Fin N → Inst gp) : ℝ≥0∞)⁻¹ * (Fintype.card (Leaves gp N) : ℝ≥0∞)⁻¹ *
          (if CoveredBy P Lv I ℓ F then (1 : ℝ≥0∞) else 0) =
      coverProbJ N F.card (qInst gp) (pLeaf gp) := by
  classical
  have hinner : ∀ P : Fin N → Inst gp, ∑ Lv : Leaves gp N,
      (Fintype.card (Fin N → Inst gp) : ℝ≥0∞)⁻¹ * (Fintype.card (Leaves gp N) : ℝ≥0∞)⁻¹ *
        (if CoveredBy P Lv I ℓ F then (1 : ℝ≥0∞) else 0) =
      (Fintype.card (Fin N → Inst gp) : ℝ≥0∞)⁻¹ * (1 - (1 - pLeaf gp) ^ cnt I P) ^ F.card := by
    intro P
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    rw [cnt_eq_card_filter, ← sum_leaves_covered]
    refine Finset.sum_congr rfl fun Lv _ => ?_
    rw [if_congr (coveredBy_iff P Lv I ℓ F) rfl rfl]
  simp_rw [hinner]
  have hq : (Fintype.card (Fin N → Inst gp) : ℝ≥0∞)⁻¹ = qInst gp ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  simp_rw [hq]
  rw [sum_uniform_fun (fun g => (1 - (1 - pLeaf gp) ^ g) ^ F.card) I N]
  exact (coverProbJ_eq_binomExp _ _ _ _).symm

/-! ### The structure of a uniform digest -/

/-- A uniform digest has a prescribed instance and prescribed leaves on `W` with probability
`2^{-h} 2^{-a |W|}`. -/
theorem sum_uniform_digest_match (I : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp)
    (W : Finset (Fin gp.params.toParams.k)) :
    ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
        (if instOf y = I ∧ ∀ j ∈ W, leafVec y j = ℓ j then (1 : ℝ≥0∞) else 0) =
      qInst gp * pLeaf gp ^ W.card := by
  classical
  rw [sum_uniform_digest fun I' ℓ' => if I' = I ∧ ∀ j ∈ W, ℓ' j = ℓ j then (1 : ℝ≥0∞) else 0]
  have h : ∀ (I' : Inst gp) (ℓ' : Fin gp.params.toParams.k → LeafIdx gp),
      (if I' = I ∧ ∀ j ∈ W, ℓ' j = ℓ j then (1 : ℝ≥0∞) else 0) =
        (if I' = I then 1 else 0) * if ∀ j ∈ W, ℓ' j = ℓ j then 1 else 0 := by
    intro I' ℓ'
    by_cases h1 : I' = I <;> by_cases h2 : ∀ j ∈ W, ℓ' j = ℓ j <;> simp [h1, h2]
  simp_rw [h]
  have hI : ∀ I' : Inst gp, ∑ ℓ' : Fin gp.params.toParams.k → LeafIdx gp,
      qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ((if I' = I then (1 : ℝ≥0∞) else 0) * if ∀ j ∈ W, ℓ' j = ℓ j then 1 else 0) =
      (if I' = I then (1 : ℝ≥0∞) else 0) * (qInst gp * ∑ ℓ' : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * if ∀ j ∈ W, ℓ' j = ℓ j then 1 else 0) := by
    intro I'
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ' _ => by ring
  simp_rw [hI, boole_mul]
  rw [Finset.sum_ite_eq' Finset.univ I, ite_eq_left (Finset.mem_univ I)]
  congr 1
  have hind : ∀ ℓ' : Fin gp.params.toParams.k → LeafIdx gp,
      (if ∀ j ∈ W, ℓ' j = ℓ j then (1 : ℝ≥0∞) else 0) =
        ∏ j, if j ∈ W then (if ℓ' j = ℓ j then (1 : ℝ≥0∞) else 0) else 1 :=
    fun ℓ' => ite_forall_mem_eq_prod W (fun j => ℓ' j = ℓ j)
  simp_rw [hind, ← Finset.prod_mul_distrib]
  have hswap : (∑ ℓ' : Fin gp.params.toParams.k → LeafIdx gp, ∏ j, pLeaf gp *
      (if j ∈ W then (if ℓ' j = ℓ j then (1 : ℝ≥0∞) else 0) else 1)) =
      ∏ j, ∑ x : LeafIdx gp, pLeaf gp * (if j ∈ W then (if x = ℓ j then (1 : ℝ≥0∞) else 0) else 1) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hswap]
  have hfac : ∀ j : Fin gp.params.toParams.k,
      ∑ x : LeafIdx gp, pLeaf gp * (if j ∈ W then (if x = ℓ j then (1 : ℝ≥0∞) else 0) else 1) =
      if j ∈ W then pLeaf gp else 1 := by
    intro j
    by_cases hj : j ∈ W
    · simp only [hj, ite_true]
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ (ℓ j), ite_eq_left (Finset.mem_univ _)]
    · simp only [hj, ite_false, mul_one]
      exact sum_pLeaf
  rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

end SphincsG.ITSR.ITSRGRC.Proof.Union
