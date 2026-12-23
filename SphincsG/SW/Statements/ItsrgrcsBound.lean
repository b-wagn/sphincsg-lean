import SphincsG.SW.Statements.Assumptions.ItsrGrcsHmsg
import SphincsG.HW.Statements.ItsrgrcBound

/-!
# The ITSR-GRCS bound in the random-oracle model

The closed form `itsrgrcsBound` of the random-oracle bound on ITSR-GRCS, the software-assisted
analogue of the hardware `SphincsG.HW.Statements.ItsrgrcBound`. The bound is the theorem
`itsrgrcsRomBound` of `Statements/Security.lean`, proved in `SW/Proof/ITSR/RomBound.lean`.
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
(`itsrgrcs_rom_bound`) by an eager-game reduction and a ghost potential. The decomposition and
the random-oracle bound are separate theorems (`Statements/Security.lean`). -/

/-- The ITSR-GRCS bound in the random-oracle model (closed form). -/
noncomputable def itsrgrcsBound (p : SLHDSA.Params) (B L q₁ q₂ qH qG : ℕ) (cardY cardW : ℕ) :
    ℝ≥0∞ :=
  (candCount L q₂ qH : ℝ≥0∞) *
      landingCover (candCount L q₂ qH)
        (((2 : ℝ≥0∞) ^ p.h)⁻¹ * ((L : ℝ≥0∞) * q₂ / (cardY : ℝ≥0∞)))
        (presenceCount B q₁ q₂) p.k ((2 : ℝ≥0∞) ^ p.h)⁻¹ ((2 : ℝ≥0∞) ^ p.a)⁻¹ +
    ((q₂.choose 2 : ℝ≥0∞) / (cardW : ℝ≥0∞) + (q₂ : ℝ≥0∞) * qG / (cardW : ℝ≥0∞))

end SphincsG.SW
