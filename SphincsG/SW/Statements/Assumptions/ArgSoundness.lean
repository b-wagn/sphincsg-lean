import SphincsG.SW.Scheme.Argument

/-!
# Soundness and completeness of the argument system

The two properties of a non-interactive argument system (`SW/Scheme/Argument.lean`) that the
software-assisted analysis assumes, as games parametrized by a runtime (the language is a
program querying the hash oracles, so what the properties mean depends on the runtime that
answers the queries, see the scheme file):

* **soundness** (`soundExperiment`, `soundAdvantage`): a soundness adversary outputs a statement
  and a proof and wins if the verifier accepts while the language rejects. This is the
  assumption `Adv^sound(S(A))` of the decomposition theorem (`Statements/Security.lean`), with
  the reduction `S` of `Statements/Reductions/Soundness.lean`. The statement reads it under the
  fixed-function runtime `fixedRuntime core f` (`Scheme/Runtime.lean`), i.e. as standard-model
  soundness for the concrete language of first hits under `f`, a named-reduction assumption
  (`Proof/Main.lean`); under the random-oracle runtime the notion is unsatisfiable together
  with completeness for every argument with a pure verifier (see `Scheme/Argument.lean`);
* **completeness** (`completenessFailure`, `Complete`): the honest proof of a statement in the
  language is accepted with probability one. It is what the honest software relies on; the
  security statement does not use it.

The sanity section shows the notions are satisfiable: for a language decided by a pure
predicate, the non-succinct argument whose verifier recomputes the predicate is perfectly sound
and complete under the canonical runtime. `Proof/FixedSanity.lean` does the same for the actual
language `grindLang` under `fixedRuntime core f`, where it is a pure predicate of `f`
(`recomputeGrind`); it is not the situation under a random oracle.
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.SW

namespace NIArg

variable {m : Type → Type} [Monad m] {X Pf : Type}

/-- A soundness adversary: a program (with access to the ambient oracles) outputting a statement
and a proof. -/
structure SoundnessAdversary (_arg : NIArg m X Pf) where
  /-- The adversary's program. -/
  main : m (X × Pf)

/-- The soundness experiment for the language `lang`: the adversary wins if the verifier accepts
its proof while `lang` rejects its statement. -/
def soundExperiment (arg : NIArg m X Pf) (lang : X → m Bool) (adv : arg.SoundnessAdversary) :
    m Bool := do
  let (x, π) ← adv.main
  let inLang ← lang x
  return arg.verify x π && !inLang

/-- The soundness advantage `Adv^sound` of `adv` against `arg` for `lang` under `runtime`. -/
noncomputable def soundAdvantage (arg : NIArg m X Pf) (lang : X → m Bool)
    (runtime : ProbCompRuntime m) (adv : arg.SoundnessAdversary) : ℝ≥0∞ :=
  runtime.evalDist (arg.soundExperiment lang adv) {true}

/-- The completeness experiment on statement `x`: it fails if `lang` accepts `x` but the verifier
rejects the honest proof. -/
def completenessFailure (arg : NIArg m X Pf) (lang : X → m Bool) (x : X) : m Bool := do
  let inLang ← lang x
  let π ← arg.prove x
  return inLang && !arg.verify x π

/-- Completeness of `arg` for `lang` under `runtime`: for every statement, the honest proof of a
statement in the language is accepted with probability one. -/
def Complete (arg : NIArg m X Pf) (lang : X → m Bool) (runtime : ProbCompRuntime m) : Prop :=
  ∀ x : X, runtime.evalDist (arg.completenessFailure lang x) {true} = 0

end NIArg

/-! ### Sanity: a non-succinct argument exists

The soundness/completeness notion above is not vacuously unsatisfiable. For a language decided by a
*pure* predicate `p`, the argument whose verifier simply recomputes `p` (and whose proofs carry no
information) is perfectly sound and complete under the canonical runtime
`ProbCompRuntime.probComp`. This is the standard-model "the
hardware grinds the statement itself" instance; a *succinct* argument is exactly what spares the
verifier from re-running the grind, which is the point of using one in the scheme. The example also
pins down that the verifier being pure is no obstacle to satisfiability. -/

section Sanity

variable {X : Type} (p : X → Bool)

/-- The trivial non-succinct argument for a pure predicate `p`: the verifier recomputes `p`,
proofs are empty. -/
def recompute : NIArg ProbComp X Unit where
  prove _ := pure ()
  verify x _ := p x

/-- The language decided by the pure predicate `p`, as a program that queries nothing. -/
def pureLang : X → ProbComp Bool := fun x => pure (p x)

/-- The recompute verifier never accepts a statement outside its language, so its soundness
advantage is zero under the canonical runtime. -/
theorem soundAdvantage_recompute (adv : (recompute p).SoundnessAdversary) :
    (recompute p).soundAdvantage (pureLang p) ProbCompRuntime.probComp adv = 0 := by
  have h : (recompute p).soundExperiment (pureLang p) adv = adv.main >>= fun _ => pure false := by
    simp only [NIArg.soundExperiment, recompute, pureLang, pure_bind]
    refine bind_congr fun xπ => ?_
    simp [Bool.and_not_self]
  rw [NIArg.soundAdvantage, h]
  simp only [ProbCompRuntime.probComp_evalDist, evalDist_apply_singleton, probOutput_bind_eq_tsum,
    probOutput_pure]
  simp

/-- The recompute verifier accepts the honest proof of every statement in its language, so it is
complete under the canonical runtime. -/
theorem complete_recompute : (recompute p).Complete (pureLang p) ProbCompRuntime.probComp := by
  intro x
  have h : (recompute p).completenessFailure (pureLang p) x = (pure false : ProbComp Bool) := by
    simp only [NIArg.completenessFailure, recompute, pureLang, pure_bind]
    simp [Bool.and_not_self]
  rw [h]
  simp only [ProbCompRuntime.probComp_evalDist, evalDist_apply_singleton, probOutput_pure]
  simp

end Sanity

end SphincsG.SW
