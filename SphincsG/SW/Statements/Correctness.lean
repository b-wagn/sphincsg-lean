import SphincsG.SW.Proof.Correctness.Hardware

/-!
# SPHINCS-G software-assisted: the correctness theorem

The correctness bound of the software-assisted scheme `scheme core aSpec arg`
(`Scheme/SphincsGSW.lean`) in the random-oracle model, for a complete argument system. The
statement is written out in full below; the proof is `Proof/Correctness/Hardware.lean`
(`correctnessExperiment_ge`) on top of the hardware-only bound (`HW/Proof/Correctness/`) and
the query bound of the distinguisher (`HW/Proof/Correctness/Table.lean`). This file defines
nothing.

## The statement

Let the argument system `arg` be complete for the language of first hits
(`arg.Complete (grindLang core) (argRuntime core aSpec ∅)`, `Statements/Assumptions/`: in the
random-oracle model, an honest proof of a true statement is rejected with probability `0`).
Then for every list of `ℓ` messages, the correctness experiment of `Model/Syntax.lean` (generate
keys, boot both parties, run the honest four-move signing interaction for the messages in
order, verify every signature) succeeds with probability at least

  1 - Adv^PRF_msg(B(msgs)) - correctnessBound(ℓ),

with **the same** distinguisher `B(msgs) = prfCorrReduction core msgs` and **the same** bound

  correctnessBound(ℓ) = C(ℓ,2)/|𝒪| + C(ℓ,2)/|𝒲| + C(ℓL,2)/|Y| + (B + ℓ)(B - 1)/2^h + ℓ (1 - B/2^h)^L

as for the hardware-only scheme (`HW/Statements/Correctness.lean`, which explains the terms).
This is because, with a complete argument system, the probability that some honest interaction
aborts is *exactly* the probability that some `SignAndUpdate` of the hardware-only scheme aborts
on the same messages (`Proof/Correctness/Hardware.lean`, `abortProbability_eq_hw`): in the
random-oracle model, the prover's and the verifier's queries to the scheme's hash functions are
fresh with respect to the grind of the first move, so they do not change the distribution of the
hardware's recomputation in the second move; the verifier accepts almost surely; and the
hardware signs the hit it recomputes, as the hardware-only scheme would.

## What is and is not covered

* The scheme `scheme core aSpec arg` under the random-oracle runtime `argRuntime core aSpec ∅`
  (the scheme's hash functions and the argument's oracle are random oracles), for every
  argument system `arg` that is complete in that world, with the real `PRF_msg`.
* Completeness enters as the hypothesis `NIArg.Complete`, i.e. with completeness error `0`.
  An argument system with a positive completeness error `ε` is not covered: the bound would
  carry an additional additive term (at most `ℓ · ε` for a suitable adaptive notion), which is
  not formalized.
* The correctness experiment for fixed hash functions (`fixedArgRuntime core aSpec f`) is not
  covered, as it is not for the hardware-only scheme: the equality of abort probabilities is
  proved in the random-oracle model, where the argument's hash queries are fresh.
* The exact Markov-chain analysis of the manuscript's "tighter correctness" section is not
  formalized; the bound here is the union bound.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW

open SphincsG SphincsG.SW.Proof SphincsG.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type} (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)

/-- **The correctness theorem.** If the argument system is complete for the language of first
hits in the random-oracle model, then for every list of messages the correctness experiment of
the software-assisted scheme under the random-oracle runtime succeeds with probability at least
`1 - Adv^PRF(B(msgs)) - correctnessBound(ℓ)`, with the hardware-only scheme's distinguisher
`B(msgs)` and bound, and `B(msgs)` makes at most `ℓ` function queries. -/
theorem correctness (hc : arg.Complete (grindLang core) (argRuntime core aSpec ∅)) :
    ∀ msgs : List (List Byte),
      1 - ((prfMsg core).prfAdvantage (prfCorrReduction core msgs) +
          correctnessBound gp (Nat.card core.Opt) (Nat.card core.W) (Nat.card core.Y)
            msgs.length) ≤
        (argRuntime core aSpec ∅).evalDist ((scheme core aSpec arg).correctnessExperiment msgs)
          {true} ∧
      (prfCorrReduction core msgs).IsQueryBoundP (· matches .inr _) msgs.length :=
  fun msgs =>
    ⟨SW.Proof.correctnessExperiment_ge core aSpec arg hc msgs,
      prfCorrReduction_queryBound core msgs⟩

end SphincsG.SW
