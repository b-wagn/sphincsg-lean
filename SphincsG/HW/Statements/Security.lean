import SphincsG.HW.Proof.Main

/-!
# SPHINCS-G: the security theorem

**Theorem A**, the main theorem for the hardware-only SPHINCS-G scheme in the random-oracle
model. The statement is written out in full below; the proof is the main theorem of
`Proof/Main.lean` (`forgeAdvantage_le`) together with the query bounds of the reductions
(`Proof/QueryBounds/Reductions.lean`). This file defines nothing.

## The statement

For every adversary `A` against `SphincsG.scheme` within a query budget `q` (at most `q.boot`
boot queries, `q.sigUpd` signing queries, and `q.hmsg`, `q.grind`, `q.thash` queries to the
random oracles `H_msg`, `H^grind`, `T_ℓ`; uniform sampling is free),

  Adv^forge(A) ≤ Adv^PRF_msg(B₁(A)) + C(q_S,2)/|𝒪| + romTerm(gp, |Y|, |𝒲|, q) + Adv^ForsHt(B₃(A)),

together with the query bounds of `B₁(A)` and `B₃(A)` (`q_S` function queries; `B(q_B+1)+q_S`
`HtSign`, `q_S` `ForsSign`, `q_T` `T_ℓ` queries).

* `Adv^PRF_msg` is the PRF assumption on `PRF_msg` (`Statements/Assumptions/PrfMsg.lean`).
* `Adv^ForsHt` is the coverage-unforgeability assumption on FORS + hypertree, the part of the
  analysis shared with SPHINCS+ (`Statements/Assumptions/ForsHtCoverage.lean`).
* `romTerm` is a closed-form function of the parameters `h, a, k, B, L`, of `|Y|`, `|𝒲|` and of the
  query budget (`Statements/Terms.lean`, `Statements/ItsrgrcBound.lean`, `itsrgrcBoundTight`). It is
  what the random-oracle analysis of the *novel* part (interleaved target-subset resilience with
  grind and reset, `Proof/ITSR/Union/`) produces. It does not depend on `q.thash`: the `T_ℓ`
  queries only matter for the FORS-HT assumption, which is read at B₃'s budget.
* The term `C(q_S, 2) / |𝒪|` is the probability that two signing queries sample the same nonce
  `Opt ∈ 𝒪 = core.Opt` (after which the grind seeds are no longer independent); the nonce never
  leaves the signer, so `𝒪` can be larger than `Y`.

The standard SPHINCS+ bound has the same shape with the ITSR term in place of `romTerm` and the
same FORS-HT assumption. See `Statements/Terms.lean` for the reading of the query bounds
(resource accounting) and parameter agnosticism.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG

open SphincsG.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- **Theorem A (main theorem).** For every adversary within the budget `q`,

  Adv^forge(A) ≤ Adv^PRF_msg(B₁(A)) + C(q_S, 2)/|𝒪| + romTerm(gp, |Y|, |𝒲|, q) + Adv^ForsHt(B₃(A)),

where `B₁(A)` makes at most `q_S` function queries and `B₃(A)` at most `B(q_B+1)+q_S` `HtSign`,
`q_S` `ForsSign` and `q_T` `T_ℓ` queries. -/
theorem security :
    ∀ (adv : WSHS.UnforgeableAdversary (romScheme core)) (q : QueryBudget),
      adv.WithinBudget q →
      WSHS.forgeAdvantage (runtime core) adv ≤
        (prfMsg core).prfAdvantage (prfReduction core adv) +
        (q.sigUpd.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
        romTerm gp (Nat.card core.Y) (Nat.card core.W) q +
        ForsHt.advantage core (runtime core) (forsHtReduction core adv) ∧
      (prfReduction core adv).IsQueryBoundP (· matches .inr _) q.sigUpd ∧
      (forsHtReduction core adv).QueryBound (gp.params.B * (q.boot + 1) + q.sigUpd) q.sigUpd ∧
      ∀ pk, ((forsHtReduction core adv).main pk).IsQueryBoundP (IsThashQuery core) q.thash :=
  fun adv q hq =>
    ⟨forgeAdvantage_le core adv q hq, prfReduction_fnQueryBound core adv q hq,
      forsHtReduction_queryBound core adv q hq, forsHtReduction_thashQueryBound core adv q hq⟩

end SphincsG
