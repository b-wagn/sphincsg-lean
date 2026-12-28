import SphincsG.ITSR.ITSRGRC.ClosedForm
import SphincsG.ITSR.ITSRGRC.Proof.Union.Bound

/-!
# The random-oracle bound on ITSR-GRC

With the SLH-DSA hash functions `H_msg` and `H^grind` modelled as random oracles, every ITSR-GRC
adversary against the SPHINCS-G instantiation `hmsgProblem` within the budget `(q₁, q₂, q_H, q_G)`
(`q₁` resets, `q₂` target queries, `q_H` queries to `H_msg`, `q_G` queries to `H^grind`) has
advantage at most the closed form `itsrgrcBoundTight` (`ClosedForm.lean`). The proof is the
hidden-key analysis of `Proof/Union/`; the first, weaker bound `itsrgrcBound` is proved in
`Proof/RomBound.lean` and kept as a library, it is not used by the schemes.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.ITSR.ITSRGRC

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- **The random-oracle bound on ITSR-GRC.** Every adversary within the budget
`(q₁, q₂, q_H, q_G)` has advantage at most `itsrgrcBoundTight`. -/
theorem romBound :
    ∀ (adv : Adversary (hmsgProblem core) gp.params.B gp.params.L) (q₁ q₂ qH qG : ℕ),
      adv.QueryBound q₁ q₂ → HmsgQueryBound adv qH → GrindQueryBound adv qG →
      advantage (runtime core) adv ≤
        itsrgrcBoundTight gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
          (Nat.card core.W) :=
  fun adv q₁ q₂ qH qG hq hH hG => by
    let : Fintype core.Y := Fintype.ofFinite core.Y
    let : Fintype core.W := Fintype.ofFinite core.W
    exact Proof.Union.itsrgrc_rom_bound_tight core adv q₁ q₂ qH qG hq hH hG

end SphincsG.ITSR.ITSRGRC
