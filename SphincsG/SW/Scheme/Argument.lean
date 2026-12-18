import VCVio

/-!
# Non-interactive argument systems

The argument system of the software-assisted scheme (manuscript, Section "Non-Interactive
Arguments" and Subsection "Proof of Honest Grinding"): a non-interactive argument for the
language of "first hitting counters". The prover and the verifier have access to a random oracle
`aSpec` that is used **only inside the argument system** (think of the hash of a Fiat–Shamir or
BCS-compiled argument). It is a different oracle family from the scheme's hash functions (`T_ℓ`,
`H_msg`, `H^grind`), which define the language of first hits:

* the **verifier** is a computation over the argument's oracle alone, `OracleComp aSpec Bool`:
  it makes no oracle query to the scheme's hash functions and it has no random coins, so its
  verdict is a function of the statement, the proof and the oracle;
* the **prover** runs in the ambient world extended by the argument's oracle,
  `OracleComp (spec + aSpec)`: it evaluates the scheme's hash functions to find the witness and
  the argument's oracle to build the proof;
* a **language** is a program over the ambient world alone, `X → OracleComp spec Bool`
  (`Statements/Assumptions/ArgSoundness.lean`): by its type it does not depend on the argument's
  oracle.

Soundness is therefore the usual soundness in the random-oracle model *of the argument's oracle*,
for a language that is fixed once the scheme's hash functions are fixed (`Scheme/Runtime.lean`).
The soundness game has challenger randomness (the oracle). The properties themselves (soundness,
completeness) are games in `Statements/Assumptions/ArgSoundness.lean`.

## What the types do and do not say

* "No oracle query to the scheme's hash functions" is a statement about the oracle interface.
  In the main theorem the scheme's hash functions are fixed functions `f`, and nothing prevents a
  verifier from evaluating `f` itself; the non-succinct verifier of `Proof/Sanity.lean` does. A
  succinct verifier does not, and this matters for the heuristic reading of the query budgets
  (`Proof/Main.lean`).
* That the argument's oracle is independent of the scheme's hash functions is a modelling
  assumption (`Scheme/Runtime.lean`); in a deployment the two have to be domain-separated.
* There is no setup algorithm: an argument system with a common reference string is not covered.
-/

open OracleComp OracleSpec

namespace SphincsG.SW

/-- A non-interactive argument system in the random-oracle model, with statements `X` and proofs
`Pf`: `aSpec` is the argument's own random oracle, `spec` the ambient oracle world in which
statements are evaluated. The prover may query both; the verifier only the argument's oracle. -/
structure NIArg {ι κ : Type} (spec : OracleSpec ι) (aSpec : OracleSpec κ) (X Pf : Type) where
  /-- `Prove^{ρ}(x) → π`, with access to the ambient oracles and the argument's oracle `ρ`. -/
  prove (x : X) : OracleComp (spec + aSpec) Pf
  /-- `Ver^{ρ}(x, π) → b`, deterministic given the argument's oracle `ρ`. -/
  verify (x : X) (π : Pf) : OracleComp aSpec Bool

end SphincsG.SW
