import SphincsG.SW.Scheme.SphincsGSW
import SphincsG.SW.Statements.Assumptions.ArgSoundness
import SphincsG.SW.Proof.Pure.Reductions.Itsr
import SphincsG.SW.Proof.Pure.Reductions.ForsHt
import SphincsG.SW.Proof.Pure.Reductions.Soundness
import SphincsG.SW.Statements.Reductions.Soundness

/-!
# The verdict gate and the internalized forger (internal to the proof)

The first hop of the proof of the main theorem (`Proof/Main.lean`, `Proof/PLAN.md` §12) moves
from the scheme, whose forger `A` queries the argument's random oracle, to the *pure-gate* scheme
of `Proof/Pure/`, which lives in the scheme's world without that oracle:

* `verdictArg` is the pure gate whose submitted values carry a verdict bit next to the proof and
  which accepts iff the bit says so;
* `internalize A` is a forger against the pure-gate scheme with that gate. It runs `A`, answers
  `A`'s queries to the argument's oracle from a lazily sampled table, keeps track of the hardware
  state (the game returns it after every hardware call), and on a second-move query `(ctr, π)`
  evaluates the verifier on the statement of the pending session with the same table
  (`verdictRun`) and submits `(ctr, (π, v))` where `v` encodes the verdict.

Against the verdict gate a forger may claim any verdict, which is exactly what `internalize A`
uses to reproduce the behaviour of the hardware of the scheme. The accepting value of the bit
(`acceptBit`) is chosen as the complement of the bit of the default value
`Classical.arbitrary (Pf × Bool)`, so that the default value, which the soundness adversary of
the pure-gate development outputs when it has recorded nothing, is a rejected one.

Nothing here is part of the statement of the main theorem: the reductions of the statement
(`Statements/Reductions*.lean`) are defined directly, and `Proof/Internalize/Reductions.lean`
shows that they are the pure-gate reductions applied to `internalize A`.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

open SphincsG SphincsG.SW SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-! ### The verdict argument -/

/-- The accepting value of the verdict bit: the complement of the bit of the default proof. -/
noncomputable def acceptBit (Pf : Type) [Nonempty Pf] : Bool :=
  !(Classical.arbitrary (Pf × Bool)).2

/-- Encode a verdict as a verdict bit. -/
noncomputable def encVerdict (Pf : Type) [Nonempty Pf] (ok : Bool) : Bool :=
  if ok then acceptBit Pf else !acceptBit Pf

/-- **The verdict argument**: proofs carry a verdict bit, and the verifier accepts iff the bit is
the accepting one. A tool of the proof (see the module docstring). -/
noncomputable def verdictArg (Pf : Type) [Nonempty Pf] :
    PureArg (OracleComp (romSpec core)) (GrindStatement gp core) (Pf × Bool) where
  prove _ := pure (Classical.arbitrary (Pf × Bool))
  verify _ p := p.2 == acceptBit Pf

/-! ### The internalized forger -/

/-- The verifier's verdict on a second-move message `p₂ = (ctr, π)` in hardware state `hst`,
evaluated on the lazily sampled table `cache` of the argument's oracle: the verifier is run only
if a session is pending and the counter is below `L` (otherwise the verdict is `false` and the
table is untouched), exactly as the hardware of `scheme` does. -/
def verdictRun (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (hst : HwStateSW gp core) (p₂ : ℕ × Pf)
    (cache : aSpec.QueryCache) : ProbComp (Bool × aSpec.QueryCache) :=
  match hst.pending with
  | none => pure (false, cache)
  | some (msg, W) =>
      if p₂.1 < gp.params.L then
        (simulateQ aSpec.randomOracle
          (arg.verify ⟨W, msg, pk, insts hst.prep, p₂.1⟩ p₂.2)).run cache
      else pure (false, cache)

/-- The oracle world of the internalized forger: the scheme's oracles and the hardware oracles of
the pure-verifier scheme with verdict-carrying proofs. -/
abbrev internSpec (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] (Pf : Type) :=
  romSpec core + hwSpecSW (gp := gp) core (Pf := Pf × Bool)

/-- The query translation of the internalized forger: scheme-world queries are forwarded, queries
to the argument's oracle are answered from the lazily sampled table (first state component), the
hardware state is tracked (second state component), and a second-move query is forwarded with
the verifier's verdict attached to the proof. -/
noncomputable def internImpl [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) (pk : PublicKeyCore core) :
    QueryImpl ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (aSpec.QueryCache × HwStateSW gp core) (OracleComp (internSpec gp core Pf)))
  | .inl (.inl t) => StateT.lift (liftM ((internSpec gp core Pf).query (.inl t)))
  | .inl (.inr t) => StateT.mk fun s => do
      let r ← embed core (hwSpecSW (gp := gp) core (Pf := Pf × Bool))
        (liftComp ((aSpec.randomOracle t).run s.1) (romSpec core))
      return (r.1, (r.2, s.2))
  | .inr (.inl ()) => StateT.mk fun s => do
      let r ← liftM ((internSpec gp core Pf).query (.inr (.inl ())))
      return (r, (s.1, r.2))
  | .inr (.inr (.inl msg)) => StateT.mk fun s => do
      let r ← liftM ((internSpec gp core Pf).query (.inr (.inr (.inl msg))))
      match r with
      | none => return (none, s)
      | some (W, hst') => return (some (W, hst'), (s.1, hst'))
  | .inr (.inr (.inr p₂)) => StateT.mk fun s => do
      let v ← embed core (hwSpecSW (gp := gp) core (Pf := Pf × Bool))
        (liftComp (verdictRun core aSpec arg pk s.2 p₂ s.1) (romSpec core))
      let r ← liftM ((internSpec gp core Pf).query
        (.inr (.inr (.inr (p₂.1, (p₂.2, encVerdict Pf v.1))))))
      match r with
      | none => return (none, (v.2, s.2))
      | some (p₃, hst') => return (some (p₃, hst'), (v.2, hst'))

/-- **The internalized forger** `internalize A`: `A` with the argument's oracle simulated by lazy
sampling and the verifier evaluated on the proofs `A` submits (see the module docstring). It is a
forger against the pure-verifier scheme with the verdict argument, in the world without the
argument's oracle. -/
noncomputable def internalize [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    WSSHS.UnforgeableAdversary (schemePure core (verdictArg core Pf)) where
  main pk bm hst := (simulateQ (internImpl core aSpec arg pk) (adv.main pk bm hst)).run' (∅, hst)

end SphincsG.SW
