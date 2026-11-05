import VCVio

/-!
# Non-interactive argument systems

The software-assisted scheme uses a non-interactive argument system for the language of
"first hitting counters" (manuscript, Section "Non-Interactive Arguments" and Subsection
"Proof of Honest Grinding"). This file gives the syntax (a monadic prover and a pure
verifier); the two properties the analysis needs, soundness and completeness, are assumption
games in `SW/Statements/Assumptions/ArgSoundness.lean`.

## The language is a program

The language depends on the hash functions `H^grind` and `H_msg`, which the framework only
provides as oracles. A language is therefore a *program* `lang : X → m Bool` deciding
membership by querying the oracles, and what it means depends on the runtime that answers the
queries. Both properties are parametrized by a runtime:

* under the fixed-function runtime `fixedRuntime core f` (`Scheme/Runtime.lean`) they are
  ordinary standard-model soundness and completeness for the *concrete* language of the
  manuscript instantiated with `f`. This is the only reading the security statement uses
  (`Statements/Security.lean`): the decomposition theorem is stated for every fixed `f`;
* under the lazy random-oracle runtime they would be soundness and completeness for a language
  that changes with the random oracle. For any argument with a pure verifier, succinct or not,
  soundness is unsatisfiable together with completeness (an adversary runs the honest prover
  under its own oracle; the verifier accepts while the statement is false under the real oracle
  with probability close to one), and giving the verifier oracle access does not help a
  *succinct* argument (Chen–Chiesa–Spooner, EUROCRYPT 2022). So the random-oracle bound on
  ITSR-GRCS is a separate theorem, and the two are composed only heuristically
  (`Proof/Main.lean`, decided 2026-10-29 and 2026-11-05).

## Prover and verifier

The verifier is a *pure* function: a succinct verifier whose internal hash is a fixed function
(in a deployment, domain-separated from the scheme's hashes, since the random-oracle heuristic
is applied to those). The hardware checks the hit itself with two hash queries
(`hwSign₁`), so the verifier never needs the scheme's oracles. This is what makes hash-query
counting in the security proof trivial and the soundness game a plain predicate on the
adversary's output (see `Statements/Assumptions/ArgSoundness.lean`). The honest prover has to
evaluate the scheme's hashes to build its proof, so it runs in the monad; it is never run in the
security game, where the software is the adversary.
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.SW

/-- A non-interactive argument system with statements `X` and proofs `Pf`: a prover in the
monad `m` and a pure verifier. -/
structure NIArg (m : Type → Type) [Monad m] (X Pf : Type) where
  /-- `Prove(x) → π`. -/
  prove (x : X) : m Pf
  /-- `Ver(x, π) → b`, deterministic and oracle-free. -/
  verify (x : X) (π : Pf) : Bool

end SphincsG.SW
