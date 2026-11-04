import VCVio

/-!
# Non-interactive argument systems

The software-assisted scheme uses a non-interactive argument system for the language of
"first hitting counters" (manuscript, Section "Non-Interactive Arguments" and Subsection
"Proof of Honest Grinding"). This file gives the syntax and the two properties the analysis
needs, soundness and completeness.

## The language is a program

The language depends on the hash functions `H^grind` and `H_msg`, which the framework only
provides as oracles. A language is therefore a *program* `lang : X → m Bool` deciding
membership by querying the oracles, and what it means depends on the runtime that answers the
queries. Both properties below are parametrized by a runtime:

* under a runtime answering with fixed functions they are ordinary soundness and completeness
  for the concrete language of the manuscript;
* under the lazy random-oracle runtime they are soundness and completeness for the language
  defined by the random oracle. The decomposition theorem of the software-assisted scheme is
  stated for an arbitrary runtime; only the final corollary that plugs in the random-oracle bound
  on ITSR-GRCS relies on soundness under the random-oracle runtime. This keeps the two
  idealizations in separate steps (decided 2026-10-29).

## Prover and verifier

The verifier is a *pure* function: a succinct verifier whose internal hash is a fixed function
separate from the scheme's hashes. This is what makes hash-query counting in the security proof
trivial and the soundness game a plain predicate on the adversary's output. The honest prover
has to evaluate the scheme's hashes to build its proof, so it runs in the monad; it is never run
in the security game, where the software is the adversary.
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
information) is perfectly sound and complete under every runtime. This is the standard-model "the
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
