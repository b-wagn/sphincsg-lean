# Proof

The proofs of the headline theorems `security`, `securityRom` and `correctness`
(`HW/Statement.lean`, which states them in full and proves them in one line from `Main.lean`), in
layers from most to least exposed. The ITSR-GRC notion, its instantiation and its random-oracle
bounds live in `SphincsG/ITSR/` (`ITSRGRC/Definition.lean`, `Instantiation.lean`,
`ITSRGRC/Bound.lean` with the proofs in `ITSRGRC/Proof/`); the reductions B₁–B₄ are in
`HW/Reductions.lean`. Everything below is proved; the development
has no `sorry` and the headline theorems depend on the axioms `propext`, `Classical.choice`,
`Quot.sound` only.

* `Games.lean`, `Common.lean` — the joint instrumented game `J` (generic `simulateQ`/`StateT`
  lemmas are in `Core/Proof/Infrastructure.lean`), which outputs the three win bits `(forge, itsr, forsHt)`.
* `Faithful/Itsr.lean`, `Faithful/ForsHt.lean` — the ITSR-GRC experiment with B₂ and the FORS-HT
  experiment with B₃ are the corresponding marginals of the fresh-seed joint game `J_W` (exact
  simulation).
* `PrfHop.lean`, `PrfIdeal.lean` — B₁'s real world is `FORGE`; B₁'s ideal world is the forge
  marginal of `J`.
* `SeedSwitch.lean` — the table world is within `C(q_S,2)/|Y|` of the fresh-seed world `J_W`
  (identical until an `Opt` collision).
* `UnionBound.lean` — on `J_W`'s support, the forge bit implies the ITSR-GRC bit or the FORS-HT
  bit (invariant on the bookkeeping and the random-oracle cache).
* `Decomposition.lean` — `forgeAdvantage_le_sum`:
  `Adv^forge(A) ≤ Adv^PRF(B₁A) + C(q_S,2)/|Y| + Adv^ITSR-GRC(B₂A) + Adv^ForsHt(B₃A)`.
* `QueryBounds/ThashOnly.lean`, `QueryBounds/Basic.lean`, `QueryBounds/Reductions.lean` — the
  query budgets of B₁ (`q_S` function queries), B₂ (`q_B` resets, `q_S` targets, `H_msg`/`H^grind`
  forwarded one-to-one) and B₃ (`B(q_B + 1) + q_S` `HtSign`, `q_S` `ForsSign`, `T_ℓ` forwarded
  one-to-one). `ThashOnly` shows via VCVio's naturality lemmas that the SLH-DSA subroutines only
  query `T_ℓ`.
* `Main.lean` — the corollary `securityRom` (`forgeAdvantage_le`): the decomposition with the
  ITSR-GRC summand replaced by `romTerm` via `ITSRGRC.romBound`; and the correctness bound
  (`correctnessExperiment_ge`).

* `Correctness.lean` — correctness. `correctnessExperiment_eq_abortFree`: under the lazy random
  oracle started from any cache (the random-oracle runtime, or fixed hash functions), the
  correctness experiment of `HW/Model.lean` succeeds exactly with the probability that no
  `SignAndUpdate` call returns `⊥` (`WSHS.abortFreeExperiment`, defined with the reduction B₄ in
  `HW/Reductions.lean`); `correct`, `correct_runtime`:
  the scheme is `Correct` with error `correctnessError`, the largest abort probability over all
  lists of `ℓ` messages. Under fixed hash functions every algorithm is a pure function of its
  coins (`simulateQ_unifFwd_*`), a signature of any hit on an honestly prepared list verifies
  (`verifyInternal_sigOf`), and the prepared list stays honest (`HonestState`).
* `Correctness/` — **the bound on the abort probability** (`HW/Statement.lean`, `correctness`,
  via `Main.lean`): the union bound
  `Adv^PRF(B(msgs)) + C(ℓ,2)/|𝒪| + C(ℓ,2)/|𝒲| + C(ℓL,2)/|Y| + (B + ℓ)(B - 1)/2^h + ℓ(1 - B/2^h)^L`.
  * `Table.lean` — the PRF hop: the abort probability is at most the advantage of the
    distinguisher `prfCorrReduction` plus the abort probability of the table world, in which
    the grind seed comes from a lazily sampled table (`abortProbability_le_table`); the
    distinguisher makes `ℓ` function queries (`prfCorrReduction_queryBound`).
  * `Resources.lean` — the resources of a state: entries of the seed table (`tblCount`), known
    seeds (`seeds`, from `ITSR/ITSRGRC/Proof/Rom/State.lean`), `H_msg` entries (`hmCount`), distinct prepared
    instances (`Nodup`); the collision probabilities of a uniform nonce, seed, randomizer, digest
    and refill, and of the `B` booted instances (`sum_boot_le`).
  * `Reserve.lean` — the abort budget `reserve n t s h` of `n` further signatures from resources
    `(t, s, h)`, and that from empty resources it is within `correctnessBound`
    (`reserve_zero_le`).
  * `Step.lean` — running the table world under the pair-state handler `Hideal`; programs
    without `H_msg` and `H^grind` queries (key generation, `HTSign`, `FORSSign`, `prepare`,
    `prepareAll`) leave the resources unchanged (`Unchanged`).
  * `Grind.lean` — the grind: from a cache with no `H^grind` entry at its counters, abort or hit
    payoff at most `grindBound` (`expect_grindFrom_le`).
  * `Sign.lean` — one signature: nonce, seed, grind, refill (`expect_signAndUpdate_le`), the step
    of the induction with payoff `stepPayoff`.
  * `Bound.lean` — the induction over the messages (`abortP_le`), key generation and `Boot`, and
    the bound on the table world (`tableAbortProbability_le`).
  The exact Markov-chain analysis of the manuscript's "tighter correctness" section is not
  formalized.
