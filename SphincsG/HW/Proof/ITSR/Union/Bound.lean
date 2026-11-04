import SphincsG.HW.Proof.ITSR.Union.Seedless
import SphincsG.HW.Proof.ITSR.Union.PotFinal
import SphincsG.HW.Proof.ITSR.Union.Coins
import SphincsG.HW.Proof.ITSR.Union.Hop

/-!
# Assembly of the tight random-oracle bound

The chain: the advantage is the winning probability of the real twin `KB` (`advantage_eq_KB`),
which is below the good winning probability plus the bad probability of the seedless game `KS`
(`winsB_le_seedless`); both are carried to the hidden-key game `KH` (hop B, hypotheses here);
the good winning probability of `KH` is below the initial potential (`winsH_le_ΦH_init`), whose
expectation is the covering part of the tight bound (`ΦH_init_expect`); the bad probability is
the seed term (hypothesis here, `Coins.lean`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.Proof.ITSR.Union

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-- The seed term of the tight bound. -/
noncomputable def coinTerm (q₂ qG : ℕ) : ℝ≥0∞ :=
  (q₂.choose 2 : ℝ≥0∞) / (Nat.card core.W : ℝ≥0∞) +
    (qG : ℝ≥0∞) * q₂ * ((Nat.card core.W : ℝ≥0∞) - ((qG : ℕ) : ℝ≥0∞))⁻¹

/-- **The tight bound, given the hop to the hidden-key game and the seed-coin bound.** -/
theorem itsrgrc_tight_of_hops (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (q₁ q₂ qH qG : ℕ) (hq : adv.QueryBound q₁ q₂) (hH : HmsgQueryBound adv qH)
    (hG : GrindQueryBound adv qG)
    (hopWin : ∀ Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B,
      Pr[fun z => WinsB z ∧ ¬ z.2.2.bad = true |
          (simulateQ (KS core) (ext core adv Prep₀)).run (initB core Prep₀)] ≤
        Pr[fun z => WinsH z ∧ z.2.bad = false |
          (simulateQ (KH core) (ext core adv Prep₀)).run (initH core Prep₀)])
    (hopBad : ∀ Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B,
      Pr[fun z => z.2.2.bad = true |
          (simulateQ (KS core) (ext core adv Prep₀)).run (initB core Prep₀)] ≤
        Pr[fun z => z.2.bad = true |
          (simulateQ (KH core) (ext core adv Prep₀)).run (initH core Prep₀)])
    (coins : ∀ Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B,
      Pr[fun z => z.2.bad = true |
          (simulateQ (KH core) (ext core adv Prep₀)).run (initH core Prep₀)] ≤ coinTerm core q₂ qG) :
    ITSRGRC.advantage (runtime core) adv ≤
      itsrgrcBoundTight gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
        (Nat.card core.W) := by
  rw [advantage_eq_KB]
  have hper : ∀ Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B,
      Pr[WinsB | (simulateQ (KB core) (ext core adv Prep₀)).run (initB core Prep₀)] ≤
        ΦH (qH + 1, qG, q₁, q₂) (initH core Prep₀) + coinTerm core q₂ qG := by
    intro Prep₀
    refine (winsB_le_seedless core adv Prep₀).trans (add_le_add ?_ ?_)
    · exact (hopWin Prep₀).trans (winsH_le_ΦH_init adv q₁ q₂ qH qG hq hH hG Prep₀)
    · exact (hopBad Prep₀).trans (coins Prep₀)
  calc ∑' Prep₀, Pr[= Prep₀ | $ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B] *
        Pr[WinsB | (simulateQ (KB core) (ext core adv Prep₀)).run (initB core Prep₀)]
      ≤ expect ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B)
          (fun Prep₀ => ΦH (qH + 1, qG, q₁, q₂) (initH core Prep₀) + coinTerm core q₂ qG) :=
        ENNReal.tsum_le_tsum fun Prep₀ => mul_le_mul_of_nonneg_left (hper Prep₀) zero_le
    _ ≤ expect ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B)
          (fun Prep₀ => ΦH (qH + 1, qG, q₁, q₂) (initH core Prep₀)) + coinTerm core q₂ qG := by
        rw [expect_add]
        exact add_le_add le_rfl (expect_const_le _ _)
    _ = _ := by
        rw [ΦH_init_expect]
        rfl

/-- **The tight bound, given the hop to the hidden-key game.** -/
theorem itsrgrc_tight_of_hop (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (q₁ q₂ qH qG : ℕ) (hq : adv.QueryBound q₁ q₂) (hH : HmsgQueryBound adv qH)
    (hG : GrindQueryBound adv qG)
    (hopWin : ∀ Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B,
      Pr[fun z => WinsB z ∧ ¬ z.2.2.bad = true |
          (simulateQ (KS core) (ext core adv Prep₀)).run (initB core Prep₀)] ≤
        Pr[fun z => WinsH z ∧ z.2.bad = false |
          (simulateQ (KH core) (ext core adv Prep₀)).run (initH core Prep₀)])
    (hopBad : ∀ Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B,
      Pr[fun z => z.2.2.bad = true |
          (simulateQ (KS core) (ext core adv Prep₀)).run (initB core Prep₀)] ≤
        Pr[fun z => z.2.bad = true |
          (simulateQ (KH core) (ext core adv Prep₀)).run (initH core Prep₀)]) :
    ITSRGRC.advantage (runtime core) adv ≤
      itsrgrcBoundTight gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
        (Nat.card core.W) :=
  itsrgrc_tight_of_hops core adv q₁ q₂ qH qG hq hH hG hopWin hopBad
    (fun Prep₀ => bad_le_coins adv q₁ q₂ qH qG hq hH hG Prep₀)

/-- **The tight ITSR-GRC bound of `(H_msg, H^grind)` in the random-oracle model.** -/
theorem itsrgrc_rom_bound_tight (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (q₁ q₂ qH qG : ℕ) (hq : adv.QueryBound q₁ q₂) (hH : HmsgQueryBound adv qH)
    (hG : GrindQueryBound adv qG) :
    ITSRGRC.advantage (runtime core) adv ≤
      itsrgrcBoundTight gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
        (Nat.card core.W) :=
  itsrgrc_tight_of_hop core adv q₁ q₂ qH qG hq hH hG
    (fun Prep₀ => (seedless_eq_hidden' adv Prep₀).le)
    (fun Prep₀ => (seedless_bad_eq_hidden adv Prep₀).le)

end SphincsG.Proof.ITSR.Union
