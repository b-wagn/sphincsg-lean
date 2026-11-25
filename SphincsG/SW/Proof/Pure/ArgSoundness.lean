import SphincsG.SW.Proof.Pure.Argument

/-!
# The soundness game of a pure gate (internal to the proof)

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13), an intermediate game of the proof of the main theorem (`Proof/Main.lean`).

The soundness game of a pure gate (`PureArg`, `Proof/Pure/Argument.lean`), parametrized by a
runtime: an adversary outputs a statement and a submitted value and wins if the gate accepts
while the language (a program querying the scheme's hash oracles) rejects. Its advantage is the
soundness term of the pure-gate decomposition (`Proof/Pure/Security.lean`), with the reduction
`soundnessAdvPure` of `Proof/Pure/Reductions/Soundness.lean`.

It is **not** an assumption of the main theorem. There the gate is the verdict gate
(`Proof/Internalize/Device.lean`) and this advantage is bounded by the soundness advantage of
the argument system in the random-oracle model of its own oracle
(`soundAdvantage_internalize_le`, `Proof/Internalize/Soundness.lean`).
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.SW

namespace PureArg

variable {m : Type → Type} [Monad m] {X Pf : Type}

/-- A soundness adversary: a program (with access to the ambient oracles) outputting a statement
and a proof. -/
structure SoundnessAdversary (_arg : PureArg m X Pf) where
  /-- The adversary's program. -/
  main : m (X × Pf)

/-- The soundness experiment for the language `lang`: the adversary wins if the verifier accepts
its proof while `lang` rejects its statement. -/
def soundExperiment (arg : PureArg m X Pf) (lang : X → m Bool) (adv : arg.SoundnessAdversary) :
    m Bool := do
  let (x, π) ← adv.main
  let inLang ← lang x
  return arg.verify x π && !inLang

/-- The soundness advantage `Adv^sound` of `adv` against `arg` for `lang` under `runtime`. -/
noncomputable def soundAdvantage (arg : PureArg m X Pf) (lang : X → m Bool)
    (runtime : ProbCompRuntime m) (adv : arg.SoundnessAdversary) : ℝ≥0∞ :=
  runtime.evalDist (arg.soundExperiment lang adv) {true}

end PureArg

end SphincsG.SW
