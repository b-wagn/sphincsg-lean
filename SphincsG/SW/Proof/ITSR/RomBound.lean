import SphincsG.SW.Proof.ITSR.Rom.Start
import SphincsG.SW.Statements.ItsrgrcsBound

/-!
# The ITSR-GRCS bound in the random-oracle model

`itsrgrcs_rom_bound` proves the random-oracle bound on ITSR-GRCS (the headline theorem
`itsrgrcsRomBound` of `SW/Statements/Security.lean`): every
ITSR-GRCS adversary making at most `q₁` resets, `q₂` starts, `qH` queries to `H_msg` and `qG`
queries to `H^grind` has advantage at most `itsrgrcsBound`, the first ITSR-GRC bound
`F · LCov` with `F = qH + 1 + L q₂` candidates plus the seed terms
`C(q₂, 2)/|𝒲| + q₂ q_G/|𝒲|`; the number of `Finish` queries does not enter.

## Proof

`Eager.lean` replaces the ITSR-GRCS game by the eager game (grind at `Start`, commit at
`Finish`), `Game.lean`/`GameProj.lean` rewrite the eager experiment as one simulation of the
adversary by the flagged ghost handler `KG` (`advantage_eq`), `Potential.lean` defines the ghost
potential, `Steps.lean` and `Start.lean` prove that no query increases it in expectation
(`step_all`), and the hardware engine `probEvent_le_potential_budget` turns that into the bound;
the initial potential is the closed form (`pot_init_expect`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.SW.Proof.ITSR

open SphincsG SphincsG.SW SphincsG.SW.Proof SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### The initial potential -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem σIS_mk_init (Prep : Prep gp) (I : Inst gp) :
    σIS core (mk core Prep [] ∅) I ∅ = fun _ => 0 :=
  σIS_init core Prep I

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The initial potential: no candidates, no ghosts, `Fcnt` future candidates, no known seeds. -/
theorem pot_init (Prep : Prep gp) (b : Budget) :
    pot core b (initG core Prep) =
      ((Fcnt gp b : ℕ) : ℝ≥0∞) * (qInst gp * ∑ I, Fterm (pLeaf gp) (qInst gp)
          (fun _ : Fin gp.params.toParams.k => (0 : ℝ≥0∞)) (uCount Prep I) (nDraws gp b)
          (xw gp (wgt core b)) (Fcnt gp b)) +
      ((b.target : ℝ≥0∞) * b.grind / cardW core + (b.target.choose 2 : ℝ≥0∞) / cardW core) := by
  have hgood : Good core (initG core Prep) := by
    intro t ht
    simp [initG, sessGhost] at ht
  rw [pot_of_good core b rfl hgood, pot₁_of_closed core b rfl]
  have hfin : (hmsgSet core (∅ : Cache core)).Finite := by
    rw [hmsgSet_empty]; exact Set.finite_empty
  show pot₀ core b Prep [] [] ∅ = _
  rw [pot₀_of_finite core b _ _ _ hfin, toFinset_empty core hfin]
  unfold coreE mainE ghostSum res candSumT avgA instA ghostPairs pairs
  simp only [Finset.sum_empty, zero_add, powSum_empty, gI, cind_empty, one_mul, List.append_nil,
    List.map_nil, List.toFinset_nil, Finset.sdiff_empty, σIS_mk_init, seeds_empty, add_zero]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The expected initial potential is the bound.** -/
theorem pot_init_expect (q₁ q₂ qH qG : ℕ) :
    expect ($ᵗ Prep gp) (fun Prep => pot core (qH + 1, qG, q₁, q₂) (initG core Prep)) ≤
      itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
        (Nat.card core.W) := by
  simp_rw [pot_init]
  rw [expect_add, expect_mul_left, expect_mul_left, expect_sum]
  simp_rw [expect_Fterm_init]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq : qInst gp * ((Fintype.card (Inst gp) : ℝ≥0∞) * landingCover (Fcnt gp (qH + 1, qG, q₁, q₂))
      (xw gp (wgt core (qH + 1, qG, q₁, q₂))) (nDraws gp (qH + 1, qG, q₁, q₂) + gp.params.B)
      gp.params.toParams.k (qInst gp) (pLeaf gp)) =
      landingCover (Fcnt gp (qH + 1, qG, q₁, q₂)) (xw gp (wgt core (qH + 1, qG, q₁, q₂)))
        (nDraws gp (qH + 1, qG, q₁, q₂) + gp.params.B) gp.params.toParams.k (qInst gp) (pLeaf gp) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_pos.ne')
      (natCast_ne_top _), one_mul]
  rw [hq]
  have hN : nDraws gp (qH + 1, qG, q₁, q₂) + gp.params.B = presenceCount gp.params.B q₁ q₂ := by
    simp [nDraws, presenceCount, Budget.reset, Budget.target]; ring
  have hF : Fcnt gp (qH + 1, qG, q₁, q₂) = candCount gp.params.L q₂ qH := by
    simp [Fcnt, candCount, Budget.hmsg, Budget.target]
  have hx : xw gp (wgt core (qH + 1, qG, q₁, q₂)) =
      ((2 : ℝ≥0∞) ^ gp.params.toParams.h)⁻¹ *
        ((gp.params.L : ℝ≥0∞) * q₂ / ((Nat.card core.Y : ℕ) : ℝ≥0∞)) := by
    simp only [xw, wgt, qInst, Budget.target, cardY, card_Inst]
  rw [hN, hF, hx]
  unfold itsrgrcsBound
  rw [← card_Inst, ← card_Leaf]
  simp only [Budget.grind, Budget.target]
  refine add_le_add le_rfl ((expect_const_le _ _).trans (le_of_eq ?_))
  rw [add_comm]

/-! ### Budgets of the extended program -/

/-- The final `H_msg` query is cached in the final state. -/
theorem extG_support_cache (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (Prep₀ : Prep gp) (g : GState core) (z)
    (hz : z ∈ support ((simulateQ (KG core) (extG core adv Prep₀)).run g)) :
    z.2.cache (hIdx core z.1.1 z.1.2.1) = some z.1.2.2 := by
  unfold extG at hz
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, StateT.run_bind,
    StateT.run_pure] at hz
  obtain ⟨⟨⟨R, M⟩, g₁⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  simp only [KG] at hz
  obtain ⟨⟨y, g₂⟩, hy, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rw [mem_support_pure_iff] at hz; subst hz
  obtain ⟨c', hg₂, -, hc⟩ := gStep_support core (hIdx core R M) g₁ (y, g₂) hy
  simp only at hg₂ hc
  rw [hg₂]
  exact hc

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The extended program stays within the budget `(qH + 1, qG, q₁, q₂)`. -/
theorem extG_withinBudget (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (q₁ q₂ q₃ qH qG : ℕ) (hq : adv.QueryBound q₁ q₂ q₃) (hH : SW.ITSR.HmsgQueryBound adv qH)
    (hG : SW.ITSR.GrindQueryBound adv qG) (Prep₀ : Prep gp) :
    WithinBudget (P₁ := IsHmsgQuery core) (P₂ := IsGrindQuery core) (P₃ := IsResetQ core)
      (P₄ := IsStartQ core) (extG core adv Prep₀) (qH + 1, qG, q₁, q₂) := by
  have htail : ∀ (P : (advSpec gp core).Domain → Prop) [DecidablePred P] (R : core.Y)
      (M : HmsgInput core),
      IsQueryBoundP ((liftM ((advSpec gp core).query (.inl (.inr (hIdx core R M)))) >>=
        fun y => pure (R, M, y)) : OracleComp (advSpec gp core) _) P
        (if P (.inl (.inr (hIdx core R M))) then 1 else 0) := by
    intro P _ R M
    rw [isQueryBoundP_query_bind_iff]
    split_ifs with h <;> simp [h]
  have hH1 : ∀ (R : core.Y) (M : HmsgInput core),
      IsQueryBoundP ((liftM ((advSpec gp core).query (.inl (.inr (hIdx core R M)))) >>=
        fun y => pure (R, M, y)) : OracleComp (advSpec gp core) _) (IsHmsgQuery core) 1 := by
    intro R M
    have := htail (IsHmsgQuery core) R M
    rwa [ite_eq_left (by simp [IsHmsgQuery])] at this
  have hG0 : ∀ (R : core.Y) (M : HmsgInput core),
      IsQueryBoundP ((liftM ((advSpec gp core).query (.inl (.inr (hIdx core R M)))) >>=
        fun y => pure (R, M, y)) : OracleComp (advSpec gp core) _) (IsGrindQuery core) 0 := by
    intro R M
    have := htail (IsGrindQuery core) R M
    rwa [ite_eq_right (by simp [IsGrindQuery])] at this
  have hR0 : ∀ (R : core.Y) (M : HmsgInput core),
      IsQueryBoundP ((liftM ((advSpec gp core).query (.inl (.inr (hIdx core R M)))) >>=
        fun y => pure (R, M, y)) : OracleComp (advSpec gp core) _) (IsResetQ core) 0 := by
    intro R M
    have := htail (IsResetQ core) R M
    rwa [ite_eq_right (by simp [IsResetQ])] at this
  have hS0 : ∀ (R : core.Y) (M : HmsgInput core),
      IsQueryBoundP ((liftM ((advSpec gp core).query (.inl (.inr (hIdx core R M)))) >>=
        fun y => pure (R, M, y)) : OracleComp (advSpec gp core) _) (IsStartQ core) 0 := by
    intro R M
    have := htail (IsStartQ core) R M
    rwa [ite_eq_right (by simp [IsStartQ])] at this
  have hRes : IsQueryBoundP (adv.main Prep₀) (IsResetQ core) q₁ :=
    (isQueryBoundP_congr_pred fun t => by
      rcases t with (_ | _) | (_ | (_ | _)) <;> simp [IsResetQ]).1 (hq Prep₀).1
  have hSta : IsQueryBoundP (adv.main Prep₀) (IsStartQ core) q₂ :=
    (isQueryBoundP_congr_pred fun t => by
      rcases t with (_ | _) | (_ | (_ | _)) <;> simp [IsStartQ]).1 (hq Prep₀).2.1
  unfold extG
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isQueryBoundP_bind (m := 1) (hH Prep₀) fun RM _ => ?_
    obtain ⟨R, M⟩ := RM
    exact hH1 R M
  · refine isQueryBoundP_bind (m := 0) (hG Prep₀) fun RM _ => ?_
    obtain ⟨R, M⟩ := RM
    exact hG0 R M
  · refine isQueryBoundP_bind (m := 0) hRes fun RM _ => ?_
    obtain ⟨R, M⟩ := RM
    exact hR0 R M
  · refine isQueryBoundP_bind (m := 0) hSta fun RM _ => ?_
    obtain ⟨R, M⟩ := RM
    exact hS0 R M

/-! ### The theorem -/

/-- **ITSR-GRCS of `(H_msg, H^grind)` in the random-oracle model**: every adversary within the
budget `(q₁, q₂, q₃, q_H, q_G)` has advantage at most `itsrgrcsBound` (the manuscript's
conjecture; the bound does not depend on the number `q₃` of `Finish` queries). -/
theorem itsrgrcs_rom_bound (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (q₁ q₂ q₃ qH qG : ℕ) (hq : adv.QueryBound q₁ q₂ q₃) (hH : SW.ITSR.HmsgQueryBound adv qH)
    (hG : SW.ITSR.GrindQueryBound adv qG) :
    ITSRGRCS.advantage (runtime core) adv ≤
      itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
        (Nat.card core.W) := by
  let : Fintype core.Y := Fintype.ofFinite core.Y
  let : Fintype core.W := Fintype.ofFinite core.W
  rw [advantage_eq]
  refine le_trans ?_ (pot_init_expect core q₁ q₂ qH qG)
  unfold ITSR.expect
  refine tsum_le_tsum fun Prep₀ => mul_le_mul_of_nonneg_left ?_ zero_le
  -- the winning event implies the cached winning event
  refine (prEvent_mono_of_support _ _
    (fun z => WinsAtG z ∧ z.2.cache (hIdx core z.1.1 z.1.2.1) = some z.1.2.2)
    fun z hz hw => ⟨hw, extG_support_cache core adv Prep₀ _ z hz⟩).trans ?_
  -- the potential bound
  refine probEvent_le_potential_budget (P₁ := IsHmsgQuery core) (P₂ := IsGrindQuery core)
    (P₃ := IsResetQ core) (P₄ := IsStartQ core) (KG core) (pot core) (pot_mono core) ?_ _
    (fun z hz => one_le_pot_of_wins core 0 z hz.1 hz.2) _ _
    (extG_withinBudget core adv q₁ q₂ q₃ qH qG hq hH hG Prep₀) _
  intro t b s
  exact step_all core t b s

end SphincsG.SW.Proof.ITSR
