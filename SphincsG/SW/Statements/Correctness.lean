import SphincsG.SW.Proof.Correctness.Hardware

/-!
# SPHINCS-G software-assisted: the correctness theorem

The correctness of the software-assisted scheme `scheme core aSpec arg` (`Scheme/SphincsGSW.lean`)
for fixed scheme hash functions, with the argument's oracle a random oracle, for a complete
argument system: the manuscript's Remark "Correctness" of the software-assisted construction.
The statement is written out in full below; the proof is `Proof/Correctness/Hardware.lean`
(`correctnessExperiment_eq_hw`). This file defines nothing.

## The statement

Fix an instantiation `f` of the scheme's hash functions (`fixedArgRuntime core aSpec f`,
`Scheme/Runtime.lean`: the hash oracles are answered by `f`, the argument's oracle `ρ` is a
random oracle), as in the security theorem `security`. Let the argument system `arg` be complete
for the language of first hits under `f` (`arg.Complete (grindLang core) (fixedArgRuntime …)`,
`Statements/Assumptions/`: an honest proof of a true statement is rejected with probability `0`;
`Proof/Sanity.lean` has an argument satisfying it). Then for every list of messages, the
correctness experiment of `Model/Syntax.lean` (generate keys, boot both parties, run the honest
four-move signing interaction for the messages in order, check that every signature verifies
and is the pair the hardware predicted) succeeds with **exactly** the probability of the
correctness experiment of the hardware-only scheme `SphincsG.scheme` on the same messages,
under the same hash functions (`fixedRuntime core f`). In particular the two schemes have the
same correctness error, and the correctness error of the software-assisted scheme is the
probability that some grind of the hardware-only scheme fails.

Why: in an honest execution the software finds the first hit of the hardware-only grind, the
hardware accepts its proof (completeness), recomputes the same hit and signs it as the
hardware-only scheme would, and both parties replace the same slot by the same entry; the
prover's and the verifier's queries to `ρ` do not influence anything else
(`Proof/Correctness/`, `abortProbability_eq_hw`).

## What is and is not covered

* Every `f` and every argument system complete under `f`, with the real `PRF_msg` and real key
  generation; the probability is over key generation, the nonces, the argument's oracle and the
  coins of the parties, as in the security theorem.
* Completeness enters as the hypothesis `NIArg.Complete`, i.e. with completeness error `0`. An
  argument system with a positive completeness error is not covered.
* A numeric bound: the equality transfers whatever bound holds for the hardware-only scheme
  under `f`. The hardware-only theorem `SphincsG.correctness` (`HW/Statements/Correctness.lean`)
  bounds the correctness error with the hash functions modelled as random oracles; reading it
  for the fixed `f` is the usual random-oracle heuristic, exactly as the security theorem
  `security` is combined with `itsrgrcsRomBound`. The equality cannot be stated with the scheme's
  hash functions as random oracles for an argument that is sound for some fixed `f`: completeness
  under random hash functions means completeness under *every* instantiation, and the verifier,
  which cannot query the scheme's hash functions, would then accept a proof produced under
  another instantiation (`Scheme/Argument.lean`, the manuscript's remark on modelling the hash
  functions as random oracles). The proof is nevertheless carried out from an arbitrary initial
  cache (`Proof/Correctness/Hardware.lean`).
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

/-- **The correctness theorem.** For fixed scheme hash functions `f` and an argument system
complete for the language of first hits under `f`, the correctness experiment of the
software-assisted scheme (with the argument's oracle a random oracle) succeeds, for every list of
messages, with exactly the probability of the correctness experiment of the hardware-only scheme
under `f`. -/
theorem correctness (f : HashFns core)
    (hc : arg.Complete (grindLang core) (fixedArgRuntime core aSpec f)) :
    ∀ msgs : List (List Byte),
      (fixedArgRuntime core aSpec f).evalDist
          ((scheme core aSpec arg).correctnessExperiment msgs) {true} =
        (fixedRuntime core f).evalDist ((romScheme core).correctnessExperiment msgs) {true} :=
  fun msgs => correctnessExperiment_eq_hw core aSpec arg (fullCache core f) hc msgs

end SphincsG.SW
