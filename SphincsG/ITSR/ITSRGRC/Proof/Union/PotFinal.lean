import SphincsG.ITSR.ITSRGRC.Proof.Union.PotSupp
import SphincsG.ITSR.ITSRGRC.Proof.RomBound

/-!
# The potential bound of the hidden-key game

All step inequalities combined (`step_all`), the win lower bound (`one_le_ΦH_of_wins`), the
closed form of the initial potential (`ΦH_init`, `ΦH_init_expect`), and the bound on the good
winning event of the hidden-key game (`winsH_le_ΦH_init`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### All steps -/

/-- **Every query decreases the budgeted potential in expectation.** -/
theorem step_all (t : (advSpec core).Domain) (b : Budget) (d : HState core) (hI : PInv d) :
    expect ((KH core t).run d) (fun z => ΦH b z.2) ≤ ΦH (b + cost core t) d := by
  rcases t with (n | t) | (⟨⟩ | M)
  · exact step_unif n b d
  · rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
    · exact step_thash pk a xs b d
    · exact step_hmsg R (pk, r, m) b d hI
    · exact step_grind W ctr b d
  · exact step_reset b d
  · exact step_target M b d hI

/-! ### The win lower bound -/

omit [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- A good winning final state whose output pair is visible has potential at least `1`. -/
theorem one_le_ΦH_of_wins (b : Budget) (z : (core.Y × HmsgInput core × Dig gp) × HState core)
    (hI : PInv z.2) (hw : WinsH z) (hb : z.2.bad = false)
    (hv : visDig z.2 z.1.1 z.1.2.1 = some z.1.2.2) : 1 ≤ ΦH b z.2 := by
  obtain ⟨⟨R, M, y⟩, d⟩ := z
  simp only at hI hb hv ⊢
  obtain ⟨hfresh, hcov⟩ := hw
  by_cases hfin : (hmsgSet core d.cache).Finite
  · rw [ΦH_of_finite b hb hfin]
    unfold ΦEH pieces
    refine le_trans ?_ le_self_add
    rcases (visDig_eq_some_iff hI.keyInj R M y).1 hv with hc | ⟨hc, p, hp, hk, hM, hy⟩
    · refine one_le_wsum _ (tbl d) (ents d hfin) _ _ _ (.inl (R, M))
        ((inl_mem_ents d hfin (R, M)).2 (by simp [hc])) (by rw [wt_of_not_hid (isHid_inl d _)]) y
        (by simp [tbl_dig, digOf, hc]) ?_ hcov
      show recOf d (.inl (R, M)) y = false
      rw [← Bool.not_eq_true, recOf_inl_iff]
      rintro ⟨-, hQ⟩
      exact hfresh _ hQ rfl
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
      refine one_le_wsum _ (tbl d) (ents d hfin) _ _ _ (.inr j)
        ((inr_mem_ents d hfin j).2 (List.getElem?_eq_some_iff.1 hj).1) ?_ y
        (by simp [tbl_dig, digOf, hj, hy]) ?_ hcov
      · rw [wt_of_not_hid]
        rintro ⟨q, hq, hqk⟩
        rw [hj] at hq
        obtain rfl := Option.some_injective _ hq
        rw [hk] at hqk
        cases hqk
      · show recOf d (.inr j) y = false
        rw [← Bool.not_eq_true, recOf_inr_iff]
        rintro ⟨q, hq, -, R', hR', hQ⟩
        rw [hj] at hq
        obtain rfl := Option.some_injective _ hq
        rw [hk] at hR'
        obtain rfl := Option.some_injective _ hR'
        exact hfresh _ hQ (by show (R, p.M) = (R, M); rw [hM])
  · rw [ΦH_of_infinite b hb hfin]

/-! ### The initial potential -/

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hmsgSet_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    hmsgSet core (initH core Prep₀).cache = ∅ := hmsgSet_empty core

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem finite_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    (hmsgSet core (initH core Prep₀).cache).Finite := by
  rw [hmsgSet_initH]; exact Set.finite_empty

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem ents_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B)
    (hfin : (hmsgSet core (initH core Prep₀).cache).Finite) : ents (initH core Prep₀) hfin = ∅ := by
  unfold ents
  rw [Set.Finite.toFinset_eq_empty.2 (hmsgSet_initH Prep₀)]
  simp [initH]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem visCnt_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B)
    (hfin : (hmsgSet core (initH core Prep₀).cache).Finite) : visCnt (initH core Prep₀) hfin = 0 := by
  unfold visCnt
  rw [Set.Finite.toFinset_eq_empty.2 (hmsgSet_initH Prep₀)]
  simp [initH]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem σIST_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) (I : Inst gp)
    (j : Fin gp.params.toParams.k) : σIST (tbl (initH core Prep₀)) I ∅ j = 0 := by
  unfold σIST selTT
  simp [initH, revealed_nil]

/-- The initial exposure weight: `b.hmsg / (|Y| - (b.hmsg + b.target))`. -/
noncomputable def ew₀ (core : CorePrimitives gp.params.toParams) [GrindSeed core] (b : Budget) : ℝ≥0∞ :=
  (b.hmsg : ℝ≥0∞) * (cardY core - ((b.hmsg + b.target : ℕ) : ℝ≥0∞))⁻¹

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The initial potential**: no candidates, the reserve at the initial exposure weight times
the average instance term. -/
theorem ΦH_init (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) (b : Budget) :
    ΦH b (initH core Prep₀) =
      resv gp b (ew₀ core b) * (qInst gp * ∑ I, Fterm (pLeaf gp) (qInst gp)
        (fun _ : Fin gp.params.toParams.k => (0 : ℝ≥0∞)) (uCount Prep₀ I) (nDraws gp b)
        (xw gp (wgt core b)) (Fcnt gp b)) := by
  have hfin := finite_initH (core := core) Prep₀
  rw [ΦH_of_finite b rfl hfin]
  unfold ΦEH pieces wsum avgAT instAT
  rw [ents_initH Prep₀ hfin, Finset.sum_empty, zero_add]
  have hew : ew b (initH core Prep₀) hfin = ew₀ core b := by
    unfold ew cY cap ew₀
    rw [visCnt_initH Prep₀ hfin, zero_add]
  rw [hew]
  congr 2
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [powSum_empty]
  unfold gIT
  rw [cindT_empty, one_mul]
  congr 1
  funext j
  exact σIST_initH Prep₀ I j

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem resv_ew₀ (b : Budget) :
    resv gp b (ew₀ core b) =
      (b.hmsg : ℝ≥0∞) * (1 + (gp.params.L : ℝ≥0∞) * b.target *
        (cardY core - ((b.hmsg + b.target : ℕ) : ℝ≥0∞))⁻¹) := by
  unfold resv ew₀
  ring

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The expected initial potential is the covering part of the tight bound.** -/
theorem ΦH_init_expect (q₁ q₂ qH qG : ℕ) :
    expect ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B)
        (fun Prep₀ => ΦH (qH + 1, qG, q₁, q₂) (initH core Prep₀)) =
      ((qH + 1 : ℕ) : ℝ≥0∞) *
        (1 + (gp.params.L : ℝ≥0∞) * q₂ * ((Nat.card core.Y : ℝ≥0∞) - ((qH + 1 + q₂ : ℕ) : ℝ≥0∞))⁻¹) *
        landingCover (candCount gp.params.L q₂ qH)
          (((2 : ℝ≥0∞) ^ gp.params.toParams.h)⁻¹ * ((gp.params.L : ℝ≥0∞) * q₂ / (Nat.card core.Y : ℝ≥0∞)))
          (presenceCount gp.params.B q₁ q₂) gp.params.toParams.k
          ((2 : ℝ≥0∞) ^ gp.params.toParams.h)⁻¹ ((2 : ℝ≥0∞) ^ gp.params.toParams.a)⁻¹ := by
  simp_rw [ΦH_init]
  rw [expect_mul_left, expect_mul_left, expect_sum]
  simp_rw [expect_Fterm_init]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq : qInst gp * ((Fintype.card (Inst gp) : ℝ≥0∞) * landingCover (Fcnt gp (qH + 1, qG, q₁, q₂))
      (xw gp (wgt core (qH + 1, qG, q₁, q₂))) (nDraws gp (qH + 1, qG, q₁, q₂) + gp.params.B)
      gp.params.toParams.k (qInst gp) (pLeaf gp)) =
      landingCover (Fcnt gp (qH + 1, qG, q₁, q₂)) (xw gp (wgt core (qH + 1, qG, q₁, q₂)))
        (nDraws gp (qH + 1, qG, q₁, q₂) + gp.params.B) gp.params.toParams.k (qInst gp) (pLeaf gp) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_pos.ne')
      (natCast_ne_top _), one_mul]
  rw [hq, resv_ew₀]
  have hN : nDraws gp (qH + 1, qG, q₁, q₂) + gp.params.B = presenceCount gp.params.B q₁ q₂ := by
    simp [nDraws, presenceCount, Budget.reset, Budget.target]; ring
  have hF : Fcnt gp (qH + 1, qG, q₁, q₂) = candCount gp.params.L q₂ qH := by
    simp [Fcnt, candCount, Budget.hmsg, Budget.target]
  have hx : xw gp (wgt core (qH + 1, qG, q₁, q₂)) =
      ((2 : ℝ≥0∞) ^ gp.params.toParams.h)⁻¹ *
        ((gp.params.L : ℝ≥0∞) * q₂ / ((Nat.card core.Y : ℕ) : ℝ≥0∞)) := by
    simp only [xw, wgt, qInst, Budget.target, cardY, card_Inst]
  rw [hN, hF, hx, ← card_Inst, ← card_Leaf]

/-! ### The bound on the good winning event -/

/-- **The potential bound of the hidden-key game.** -/
theorem winsH_le_ΦH_init (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (q₁ q₂ qH qG : ℕ) (hq : adv.QueryBound q₁ q₂) (hH : HmsgQueryBound adv qH)
    (hG : GrindQueryBound adv qG) (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    Pr{let z ← (simulateQ (KH core) (ext core adv Prep₀)).run (initH core Prep₀)}[WinsH z ∧ z.2.bad = false] ≤
      ΦH (qH + 1, qG, q₁, q₂) (initH core Prep₀) := by
  refine (prEvent_mono_of_support _ _ (fun z => (WinsH z ∧ z.2.bad = false) ∧ PInv z.2 ∧
      visDig z.2 z.1.1 z.1.2.1 = some z.1.2.2)
    fun z hz hw => ⟨hw, simulateQ_KH_pinv _ _ (pinv_initH Prep₀) z hz,
      ext_support_vis adv Prep₀ _ (pinv_initH Prep₀) z hz hw.2⟩).trans ?_
  refine probEvent_le_potential_budget_inv (P₁ := IsHmsgQuery core) (P₂ := IsGrindQuery core)
    (P₃ := IsResetQ core) (P₄ := IsTargetQ core) (KH core) ΦH PInv (fun b b' s h => ΦH_mono b b' s h)
    (fun t s hs => KH_pinv t s hs) (fun t b s hs => step_all t b s hs) _
    (fun z hz => one_le_ΦH_of_wins 0 z hz.2.1 hz.1.1 hz.1.2 hz.2.2) _ _
    (ext_withinBudget core adv q₁ q₂ qH qG hq hH hG Prep₀) _ (pinv_initH Prep₀)

end SphincsG.ITSR.ITSRGRC.Proof.Union
