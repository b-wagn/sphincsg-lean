import SphincsG.SW.Statements.Assumptions.ItsrGrcsHmsg
import SphincsG.HW.Statements.RomTerm

/-!
# The ITSR-GRCS term of the software-assisted statement

The closed form `itsrgrcsBound` of the random-oracle bound on ITSR-GRCS, and the bound itself as
a proposition (`ItsrgrcsRomBound`), the software-assisted analogue of the hardware
`SphincsG.HW.Statements.RomTerm`. The proposition is proved in `SW/Proof/ITSR/RomBound.lean`.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### The random-oracle bound on ITSR-GRCS

The random-oracle bound on ITSR-GRCS (manuscript, Conjecture on ITSR-GRCS; proved here, see
`Proof/ITSR/RomBound.lean`) is the first ITSR-GRC
bound: `F · LCov` with `F = q_H + 1 + L q₂` candidates, plus the seed terms
`C(q₂, 2)/|𝒲| + q₂ q_G/|𝒲|`. The hidden-key analysis of ITSR-GRC does not apply, since the seed
`W` is handed to the adversary by `Start`; the bound is proved in `Proof/ITSR/Rom/`
(`itsrgrcs_rom_bound : ItsrgrcsRomBound core`) by an eager-game reduction and a ghost potential.
It is stated here as a proposition so that the decomposition and the random-oracle bound remain
separate steps. -/

/-- The ITSR-GRCS bound in the random-oracle model (closed form). -/
noncomputable def itsrgrcsBound (p : SLHDSA.Params) (B L q₁ q₂ qH qG : ℕ) (cardY cardW : ℕ) :
    ℝ≥0∞ :=
  (candCount L q₂ qH : ℝ≥0∞) *
      landingCover (candCount L q₂ qH)
        (((2 : ℝ≥0∞) ^ p.h)⁻¹ * ((L : ℝ≥0∞) * q₂ / (cardY : ℝ≥0∞)))
        (presenceCount B q₁ q₂) p.k ((2 : ℝ≥0∞) ^ p.h)⁻¹ ((2 : ℝ≥0∞) ^ p.a)⁻¹ +
    ((q₂.choose 2 : ℝ≥0∞) / (cardW : ℝ≥0∞) + (q₂ : ℝ≥0∞) * qG / (cardW : ℝ≥0∞))

section romBound

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- **The random-oracle bound on ITSR-GRCS**, as a proposition: every adversary within the
budget `(q₁, q₂, q₃, q_H, q_G)` has advantage at most `itsrgrcsBound` (the bound does not depend
on the number `q₃` of `Finish` queries). Proved in `Proof/ITSR/RomBound.lean`. -/
def ItsrgrcsRomBound : Prop :=
  ∀ (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L) (q₁ q₂ q₃ qH qG : ℕ),
    adv.QueryBound q₁ q₂ q₃ → SW.ITSR.HmsgQueryBound adv qH → SW.ITSR.GrindQueryBound adv qG →
    ITSRGRCS.advantage (runtime core) adv ≤
      itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
        (Nat.card core.W)

end romBound

end SphincsG.SW
