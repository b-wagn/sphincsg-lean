import SphincsG.HW.Proof.Main

/-!
# SPHINCS-G: the security theorems

The main theorems for the hardware-only SPHINCS-G scheme in the random-oracle model.
**Theorem A** (`security`) is the decomposition: the forgery advantage is bounded by the
advantages of three explicit reductions built from the adversary, among them an ITSR-GRC
adversary `B₂(A)`. The **corollary** (`securityRom`) replaces the ITSR-GRC term by the
random-oracle bound `ITSRGRC.romBound` (`ITSR/ITSRGRC/Bound.lean`) at `B₂(A)`'s budget, the
closed form `romTerm`. The statements are written out in full below; the proofs are the main
theorems of `Proof/Decomposition.lean` (`forgeAdvantage_le_sum`) and `Proof/Main.lean`
(`forgeAdvantage_le`) together with the query bounds of the reductions
(`Proof/QueryBounds/Reductions.lean`). This file defines nothing.

## The statements

For every adversary `A` against `SphincsG.HW.scheme` within a query budget `q` (at most `q.boot`
boot queries, `q.sigUpd` signing queries, and `q.hmsg`, `q.grind`, `q.thash` queries to the
random oracles `H_msg`, `H^grind`, `T_ℓ`; uniform sampling is free),

  Adv^forge(A) ≤ Adv^PRF_msg(B₁(A)) + C(q_S,2)/|𝒪| + Adv^ITSR-GRC(B₂(A)) + Adv^ForsHt(B₃(A))

(Theorem A), and hence

  Adv^forge(A) ≤ Adv^PRF_msg(B₁(A)) + C(q_S,2)/|𝒪| + romTerm(gp, |Y|, |𝒲|, q) + Adv^ForsHt(B₃(A))

(corollary), together with the query bounds of `B₁(A)`, `B₂(A)` and `B₃(A)` (`q_S` function
queries; `q_B` resets, `q_S` target queries and `q_H`, `q_G` hash queries; `B(q_B+1)+q_S`
`HtSign`, `q_S` `ForsSign`, `q_T` `T_ℓ` queries).

* `Adv^ITSR-GRC` is interleaved target-subset resilience with grind, reset and counter
  (`ITSR/ITSRGRC/Definition.lean`), the novel part of the analysis, instantiated with the
  scheme's `H_msg` and `H^grind` (`ITSR/Instantiation.lean`).
* `Adv^PRF_msg` is the PRF assumption on `PRF_msg` (`Assumptions.lean`).
* `Adv^ForsHt` is the coverage-unforgeability assumption on FORS + hypertree, the part of the
  analysis shared with SPHINCS+ (`Assumptions.lean`).
* `romTerm` is a closed-form function of the parameters `h, a, k, B, L`, of `|Y|`, `|𝒲|` and of the
  query budget (`Reductions.lean`, `ITSR/ITSRGRC/ClosedForm.lean`, `itsrgrcBoundTight`). It is
  what the random-oracle analysis of ITSR-GRC (`ITSR/ITSRGRC/Proof/Union/`) produces. It does not depend on `q.thash`: the `T_ℓ`
  queries only matter for the FORS-HT assumption, which is read at B₃'s budget.
* The term `C(q_S, 2) / |𝒪|` is a union bound on the probability that two signing queries sample
  the same nonce `Opt ∈ 𝒪 = core.Opt` (after which the grind seeds are no longer independent); the nonce never
  leaves the signer, so `𝒪` can be larger than `Y`.

The standard SPHINCS+ bound has the same shape with the ITSR term in place of `romTerm` and the
same FORS-HT assumption. See `Reductions.lean` for the reading of the query bounds
(resource accounting) and parameter agnosticism.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR

namespace SphincsG.HW

open SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- **Theorem A (the decomposition).** For every adversary within the budget `q`,
  Adv^forge(A) ≤ Adv^PRF_msg(B₁(A)) + C(q_S, 2)/|𝒪| + Adv^ITSR-GRC(B₂(A)) + Adv^ForsHt(B₃(A)),

where `B₁(A)` makes at most `q_S` function queries; `B₂(A)` makes at most `q_B` resets, `q_S`
target queries, `q_H` queries to `H_msg` and `q_G` queries to `H^grind`; and `B₃(A)` makes at most
`B(q_B+1)+q_S` `HtSign`, `q_S` `ForsSign` and `q_T` `T_ℓ` queries. The ITSR-GRC term is bounded in
the random-oracle model by `ITSRGRC.romBound`; see `securityRom` below. -/
theorem security :
    ∀ (adv : WSHS.UnforgeableAdversary (romScheme core)) (q : QueryBudget),
      adv.WithinBudget q →
      WSHS.forgeAdvantage (runtime core) adv ≤
        (prfMsg core).prfAdvantage (prfReduction core adv) +
        (q.sigUpd.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
        ITSRGRC.advantage (runtime core) (itsrReduction core adv) +
        ForsHt.advantage core (runtime core) (forsHtReduction core adv) ∧
      (prfReduction core adv).IsQueryBoundP (· matches .inr _) q.sigUpd ∧
      (itsrReduction core adv).QueryBound q.boot q.sigUpd ∧
      ITSRGRC.HmsgQueryBound (itsrReduction core adv) q.hmsg ∧
      ITSRGRC.GrindQueryBound (itsrReduction core adv) q.grind ∧
      (forsHtReduction core adv).QueryBound (gp.params.B * (q.boot + 1) + q.sigUpd) q.sigUpd ∧
      ∀ pk, ((forsHtReduction core adv).main pk).IsQueryBoundP (IsThashQuery core) q.thash :=
  fun adv q hq =>
    ⟨forgeAdvantage_le_sum core adv q hq, prfReduction_fnQueryBound core adv q hq,
      itsrReduction_queryBound core adv q hq, itsrReduction_hmsgQueryBound core adv q hq,
      itsrReduction_grindQueryBound core adv q hq,
      forsHtReduction_queryBound core adv q hq, forsHtReduction_thashQueryBound core adv q hq⟩

/-- **Corollary (the random-oracle bound).** Theorem A with the ITSR-GRC term bounded by the
random-oracle bound `ITSRGRC.romBound` at the budget of `B₂(A)`: for every adversary within the
budget `q`,

  Adv^forge(A) ≤ Adv^PRF_msg(B₁(A)) + C(q_S, 2)/|𝒪| + romTerm(gp, |Y|, |𝒲|, q) + Adv^ForsHt(B₃(A)),

where `B₁(A)` makes at most `q_S` function queries and `B₃(A)` at most `B(q_B+1)+q_S` `HtSign`,
`q_S` `ForsSign` and `q_T` `T_ℓ` queries. -/
theorem securityRom :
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

end SphincsG.HW


/-!
# SPHINCS-G: the correctness theorem

The correctness bound of the hardware-only scheme in the random-oracle model. The statement is
written out in full below; the proof is `Proof/Main.lean` (`correctnessExperiment_ge`, from the
union bound of `Proof/Correctness/`) together with the query bound of the distinguisher
(`Proof/Correctness/Table.lean`). This file defines nothing.

## The statement

For every list of `ℓ` messages, the correctness experiment of `Model/Syntax.lean` (generate
keys, boot, sign the messages in order, verify every signature) succeeds with probability at
least

  1 - Adv^PRF_msg(B(msgs)) - correctnessBound(ℓ),

where `B(msgs)` is the explicit PRF distinguisher `prfCorrReduction core msgs`
(`Reductions.lean`: it runs the abort-free experiment with the grind seed obtained
from its function oracle and outputs whether some signing aborted; it makes `ℓ` function
queries) and

  correctnessBound(ℓ) = C(ℓ,2)/|𝒪| + C(ℓ,2)/|𝒲| + C(ℓL,2)/|Y| + (B + ℓ)(B - 1)/2^h + ℓ (1 - B/2^h)^L.

The last two terms are the manuscript's bound (Section "Correctness Error" of the hardware-only
construction): with `B` distinct prepared instances every grinding attempt hits with probability
`B/2^h`, so a grind of `L` attempts fails with probability `(1 - B/2^h)^L`, and a collision
among the prepared instances (`B` at boot, one refill per signature, each colliding with at most
`B - 1` others) is charged as a failure. That section treats only `H^grind` as a random oracle
and states the bound for every key pair; for a fixed key pair it cannot be proved without
idealizing `PRF_msg` (for a key under which `PRF_msg` is constant, signing the same message
twice reuses the candidate sequence, and the second grind has fewer fresh attempts). The PRF term and the first three terms are what makes
the attempts independent uniform draws: the key is random and `PRF_msg` is replaced by a random
function (the PRF term), the nonces `Opt` of the `ℓ` signatures must be distinct (so that the
seeds `W = F(Opt, m)` are independent), the seeds must be distinct (so that the `H^grind`
queries are fresh), and the `ℓL` randomizers must be distinct (so that the `H_msg` queries are
fresh, the candidate index being computed by two chained random-oracle calls
`R := H^grind(W, ctr)`, `H_msg(R, pk, m)` rather than by one idealized map). The manuscript's
"tighter correctness" section carries the PRF, nonce and seed terms as well; the randomizer term
is specific to the two-oracle model.

The theorem holds for every `B` and `L`; it is informative only where the bound is below `1`,
i.e. for small `ℓ` relative to `2^h / B` (the collision term is about `ℓ B / 2^h`). At the
lifetimes of the manuscript's benchmarks the union bound exceeds `1`; the numbers there come
from the exact analysis of the "tighter correctness" section, which is not formalized.

## What is and is not covered

* The hardware-only scheme `SphincsG.HW.scheme` under the random-oracle runtime `runtime core`,
  with the real `PRF_msg`: the PRF term is an advantage of an explicit distinguisher, as in the
  security statement.
* The exact Markov-chain analysis of the manuscript's "tighter correctness" section is not
  formalized; the bound here is the union bound.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.HW

open SphincsG.HW.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- **The correctness theorem.** For every list of messages, the correctness experiment of the
scheme under the random-oracle runtime succeeds with probability at least
`1 - Adv^PRF(B(msgs)) - correctnessBound(ℓ)`, and the distinguisher `B(msgs)` makes at most `ℓ`
function queries. -/
theorem correctness :
    ∀ msgs : List (List Byte),
      1 - ((prfMsg core).prfAdvantage (prfCorrReduction core msgs) +
          correctnessBound gp (Nat.card core.Opt) (Nat.card core.W) (Nat.card core.Y)
            msgs.length) ≤
        (runtime core).evalDist ((romScheme core).correctnessExperiment msgs) {true} ∧
      (prfCorrReduction core msgs).IsQueryBoundP (· matches .inr _) msgs.length :=
  fun msgs => ⟨correctnessExperiment_ge core msgs, prfCorrReduction_queryBound core msgs⟩

end SphincsG.HW
