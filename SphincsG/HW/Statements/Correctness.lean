import SphincsG.HW.Statements.Security

/-!
# SPHINCS-G: the correctness statement

The correctness bound of the hardware-only scheme in the random-oracle model, as a proposition
(`CorrectnessStatement`). The proof is `SphincsG.Proof.correctness` (`Proof/Main.lean`).

## The statement

For every list of `ℓ` messages, the correctness experiment of `Model/Syntax.lean` (generate
keys, boot, sign the messages in order, verify every signature) succeeds with probability at
least

  1 - Adv^PRF_msg(B(msgs)) - correctnessBound(ℓ),

where `B(msgs)` is the explicit PRF distinguisher `prfCorrReduction core msgs` (it runs the
abort-free experiment with the grind seed obtained from its function oracle and outputs whether
some signing aborted; it makes `ℓ` function queries) and

  correctnessBound(ℓ) = C(ℓ,2)/|𝒪| + C(ℓ,2)/|𝒲| + C(ℓL,2)/|Y| + (B + ℓ)(B - 1)/2^h + ℓ (1 - B/2^h)^L.

The last two terms are the manuscript's bound (Section "Correctness Error" of the hardware-only
construction): with `B` distinct prepared instances every grinding attempt hits with probability
`B/2^h`, so a grind of `L` attempts fails with probability `(1 - B/2^h)^L`, and a collision
among the prepared instances (`B` at boot, one refill per signature, each colliding with at most
`B - 1` others) is charged as a failure. The first three terms are what makes the attempts
independent uniform draws in the formal model, where the candidate index is computed by two
chained random-oracle calls `R := H^grind(W, ctr)`, `H_msg(R, pk, m)` rather than by one
idealized map: the nonces `Opt` of the `ℓ` signatures must be distinct (so that the seeds
`W = F(Opt, m)` of the idealized PRF are independent), the seeds must be distinct (so that the
`H^grind` queries are fresh), and the `ℓL` randomizers must be distinct (so that the `H_msg`
queries are fresh). The manuscript's "tighter correctness" section carries the PRF and nonce
terms as well; the randomizer term is specific to the two-oracle model.

## What is and is not covered

* The hardware-only scheme `SphincsG.scheme` under the random-oracle runtime `runtime core`,
  with the real `PRF_msg`: the PRF term is an advantage of an explicit distinguisher, as in the
  security statement.
* The exact Markov-chain analysis of the manuscript's "tighter correctness" section is not
  formalized; the bound here is the union bound.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- The closed-form part of the correctness bound for `ℓ` signatures:
`C(ℓ,2)/|𝒪| + C(ℓ,2)/|𝒲| + C(ℓL,2)/|Y| + (B + ℓ)(B - 1)/2^h + ℓ (1 - B/2^h)^L`. -/
noncomputable def correctnessBound (gp : ValidatedParams) (cardOpt cardW cardY : ℕ) (ℓ : ℕ) :
    ℝ≥0∞ :=
  (ℓ.choose 2 : ℝ≥0∞) / cardOpt + (ℓ.choose 2 : ℝ≥0∞) / cardW +
    ((ℓ * gp.params.L).choose 2 : ℝ≥0∞) / cardY +
    ((gp.params.B + ℓ : ℕ) : ℝ≥0∞) * ((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h +
    (ℓ : ℝ≥0∞) * (1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h) ^ gp.params.L

section statements

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- **The PRF distinguisher of the correctness analysis**: run the abort-free experiment on
`msgs` with the grind seed obtained from the function oracle (`schemeOracleSeed`), simulating the
scheme's hash oracles lazily (`prfSimImpl`), and output whether some signing aborted. -/
def prfCorrReduction (msgs : List (List Byte)) :
    PRFScheme.PRFAdversary (core.Opt × List Byte) core.W :=
  (simulateQ (prfSimImpl core)
    (Bool.not <$> (schemeOracleSeed core).abortFreeExperiment msgs)).run' ∅

/-- **The correctness statement.** For every list of messages, the correctness experiment of the
scheme under the random-oracle runtime succeeds with probability at least
`1 - Adv^PRF(B(msgs)) - correctnessBound(ℓ)`, and the distinguisher `B(msgs)` makes at most `ℓ`
function queries. -/
def CorrectnessStatement : Prop :=
  ∀ msgs : List (List Byte),
    1 - ((prfMsg core).prfAdvantage (prfCorrReduction core msgs) +
        correctnessBound gp (Nat.card core.Opt) (Nat.card core.W) (Nat.card core.Y)
          msgs.length) ≤
      (runtime core).evalDist ((romScheme core).correctnessExperiment msgs) {true} ∧
    (prfCorrReduction core msgs).IsQueryBoundP (· matches .inr _) msgs.length

end statements

end SphincsG
