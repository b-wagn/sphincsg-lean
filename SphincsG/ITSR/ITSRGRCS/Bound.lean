import SphincsG.ITSR.ITSRGRCS.ClosedForm
import SphincsG.ITSR.ITSRGRCS.Proof.RomBound

/-!
# The random-oracle bound on ITSR-GRCS

With the SLH-DSA hash functions `H_msg` and `H^grind` modelled as random oracles, every ITSR-GRCS
adversary against the SPHINCS-G instantiation `hmsgProblem` within the budget
`(q₁, q₂, q₃, q_H, q_G)` (`q₁` resets, `q₂` started sessions, `q₃` finishes, `q_H` queries to
`H_msg`, `q_G` queries to `H^grind`) has advantage at most the closed form `itsrgrcsBound`
(`ClosedForm.lean`). The proof (`Proof/`) is an eager-game reduction and a ghost potential; the
finish count `q₃` does not enter the bound.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.ITSR.ITSRGRCS

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- **The random-oracle bound on ITSR-GRCS.** Every adversary within the budget
`(q₁, q₂, q₃, q_H, q_G)` has advantage at most `itsrgrcsBound`. -/
theorem romBound :
    ∀ (adv : Adversary (hmsgProblem core) gp.params.B gp.params.L) (q₁ q₂ q₃ qH qG : ℕ),
      adv.QueryBound q₁ q₂ q₃ → HmsgQueryBound adv qH → GrindQueryBound adv qG →
      advantage (runtime core) adv ≤
        itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
          (Nat.card core.W) :=
  fun adv q₁ q₂ q₃ qH qG hq hH hG => Proof.itsrgrcs_rom_bound core adv q₁ q₂ q₃ qH qG hq hH hG

end SphincsG.ITSR.ITSRGRCS
