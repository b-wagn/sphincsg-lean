import VCVio

/-!
# Pure gates (internal to the proof)

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13), an intermediate game of the proof of the main theorem (`Proof/Main.lean`).

`PureArg m X Pf` is a prover in the monad `m` together with a *pure* predicate
`verify : X → Pf → Bool`. In the pure-gate scheme (`Proof/Pure/Scheme.lean`) the second hardware
move is gated by this predicate instead of the verifier of the argument system; the world has no
argument oracle. The decomposition is proved for an arbitrary pure gate (`decompositionPure`),
and the main theorem applies it to the gate that reads a verdict bit computed by the forger
(`verdictArg`, `Proof/Internalize/Device.lean`).

A pure gate is not the argument system of the scheme (that is `NIArg`, `Scheme/Argument.lean`),
and the soundness game of a pure gate (`Proof/Pure/ArgSoundness.lean`) is not an assumption of
the main theorem: it is bounded by the soundness of the argument system in the random-oracle
model of its own oracle (`Proof/Internalize/Soundness.lean`).
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.SW

/-- A pure gate with statements `X` and submitted values `Pf`: a prover in the monad `m` and a
pure predicate `verify`. -/
structure PureArg (m : Type → Type) [Monad m] (X Pf : Type) where
  /-- `Prove(x) → π`. -/
  prove (x : X) : m Pf
  /-- `Ver(x, π) → b`, deterministic and oracle-free. -/
  verify (x : X) (π : Pf) : Bool

end SphincsG.SW
