import SphincsG.SW.Scheme.Argument

/-!
# Soundness and completeness of the argument system

The two properties of an argument system with its own random oracle (`NIArg`,
`Scheme/Argument.lean`), as games in the world `spec + aSpec` (ambient oracles plus the
argument's oracle), parametrized by a runtime for that world:

* **soundness** (`soundExperiment`, `soundAdvantage`): the adversary, with access to the ambient
  oracles and to the argument's oracle, outputs a statement and a proof; it wins if the verifier,
  querying the *same* argument oracle, accepts while the language rejects. This is the assumption
  `Adv^sound(S(A))` of the main theorem (`Statements/Security.lean`), read under
  `fixedArgRuntime core aSpec f` (`Scheme/Runtime.lean`): the scheme's hash functions are the
  fixed functions `f`, so the language of first hits is a fixed set of statements, and the
  argument's oracle is a random oracle. It is the standard notion of (adaptive) soundness in
  the random-oracle model. For arguments whose soundness there is information-theoretic in the
  number of oracle queries (BCS-compiled interactive oracle proofs, Fiat–Shamir of statistically
  sound public-coin protocols) it is bounded for every adversary with a bounded number of
  queries to the argument's oracle; for arguments that are only computationally sound it is in
  addition an assumption on the adversary's running time;
* **completeness** (`completenessFailure`, `Complete`): the honest proof of a statement in the
  language is accepted with probability one. The honest software relies on it; the security
  statement does not use it.

The language is a program over the ambient oracles only (`lang : X → OracleComp spec Bool`), so
by its type it does not depend on the argument's oracle.
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.SW

namespace NIArg

variable {ι κ : Type} {spec : OracleSpec ι} {aSpec : OracleSpec κ} {X Pf : Type}

/-- A soundness adversary: a program with access to the ambient oracles and the argument's
oracle, outputting a statement and a proof. -/
structure SoundnessAdversary (_arg : NIArg spec aSpec X Pf) where
  /-- The adversary's program. -/
  main : OracleComp (spec + aSpec) (X × Pf)

/-- The soundness experiment for the language `lang`: the adversary wins if the verifier (with
the same argument oracle) accepts its proof while `lang` rejects its statement. -/
def soundExperiment (arg : NIArg spec aSpec X Pf) (lang : X → OracleComp spec Bool)
    (adv : arg.SoundnessAdversary) : OracleComp (spec + aSpec) Bool := do
  let (x, π) ← adv.main
  let ok ← liftComp (arg.verify x π) (spec + aSpec)
  let inLang ← liftComp (lang x) (spec + aSpec)
  return ok && !inLang

/-- The soundness advantage `Adv^sound` of `adv` against `arg` for `lang` under `runtime`. -/
noncomputable def soundAdvantage (arg : NIArg spec aSpec X Pf) (lang : X → OracleComp spec Bool)
    (runtime : ProbCompRuntime (OracleComp (spec + aSpec))) (adv : arg.SoundnessAdversary) :
    ℝ≥0∞ :=
  runtime.evalDist (arg.soundExperiment lang adv) {true}

/-- The completeness experiment on statement `x`: it fails if `lang` accepts `x` but the verifier
rejects the honest proof. -/
def completenessFailure (arg : NIArg spec aSpec X Pf) (lang : X → OracleComp spec Bool) (x : X) :
    OracleComp (spec + aSpec) Bool := do
  let inLang ← liftComp (lang x) (spec + aSpec)
  let π ← arg.prove x
  let ok ← liftComp (arg.verify x π) (spec + aSpec)
  return inLang && !ok

/-- Completeness of `arg` for `lang` under `runtime`: for every statement, the honest proof of a
statement in the language is accepted with probability one. -/
def Complete (arg : NIArg spec aSpec X Pf) (lang : X → OracleComp spec Bool)
    (runtime : ProbCompRuntime (OracleComp (spec + aSpec))) : Prop :=
  ∀ x : X, runtime.evalDist (arg.completenessFailure lang x) {true} = 0

end NIArg

end SphincsG.SW
