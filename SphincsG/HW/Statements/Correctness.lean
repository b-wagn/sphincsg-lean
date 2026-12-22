import SphincsG.HW.Proof.Main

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
(`Statements/Reductions.lean`: it runs the abort-free experiment with the grind seed obtained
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

* The hardware-only scheme `SphincsG.scheme` under the random-oracle runtime `runtime core`,
  with the real `PRF_msg`: the PRF term is an advantage of an explicit distinguisher, as in the
  security statement.
* The exact Markov-chain analysis of the manuscript's "tighter correctness" section is not
  formalized; the bound here is the union bound.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG

open SphincsG.Proof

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

end SphincsG
