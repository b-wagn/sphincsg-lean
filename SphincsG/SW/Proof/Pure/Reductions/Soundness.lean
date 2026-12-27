import SphincsG.SW.Proof.Pure.ArgSoundness
import SphincsG.SW.Proof.Pure.Games

/-!
# The soundness adversary S (soundness hop)

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

The first hop of the decomposition replaces the real scheme (`hwSign₁Pure`, which locates the hit at
the *submitted* counter, `locateAt`) by the hybrid (`hwSign₁HybridPure`, which grinds from `0`,
`locateFirst`). The two second moves differ exactly when `arg.verify` accepted a statement outside
the language of first hits, i.e. a soundness break. `soundnessAdvPure arg A` is the soundness
adversary that extracts such a break.

It runs the **real** forgery game, instrumenting the second move `sndImplPure`: whenever a session is
pending, the counter is below `L` and `arg.verify` accepts, it performs a *dead* grind from `0`
(`grindLang`, its result discarded except for the flag) and, if the submitted counter is not the
first hit, records the statement and proof. The real behaviour (`hwSign₁Pure`, `locateAt`) is then
performed unchanged, so the adversary's view is exactly that of the real game and the dead grind
only reads the oracle. `soundnessAdvPure` outputs the first recorded break; the identical-until-bad
argument (`Proof/Pure/SoundnessHop.lean`) charges the real/hybrid gap to its advantage.

The fallback statement, used only when no break occurred (and then weighing nothing against the
bound), is built from the real public key, so no extra inhabitation of the core types is needed.
-/

open OracleComp OracleSpec SLHDSA SphincsG.HW

namespace SphincsG.SW

open SphincsG.HW SphincsG.SW

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- The state of the instrumented real second move: the hardware state and the first recorded
soundness break, if any. -/
abbrev SndStatePure (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core]
    (Pf : Type) := HwStateSW gp core × Option (GrindStatement gp core × Pf)

/-- The instrumented real hardware oracles: the real scheme's `Boot`, `Sig₀` and `Sig₁`, with the
second move detecting and recording a soundness break (a dead grind decides membership, its result
discarded except for the flag). -/
def sndImplPure (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (SndStatePure gp core Pf) (OracleComp (romSpec core)))
  | .inl () => do
      let (bm, hst') ← StateT.lift (hwBoot core sk)
      modify fun s => (hst', s.2)
      return (bm, hst')
  | .inr (.inl msg) => do
      let (hst, _) ← get
      let r ← StateT.lift (hwSign₀ core sk hst msg)
      match r with
      | none => return none
      | some (W, hst') =>
          modify fun s => (hst', s.2)
          return some (W, hst')
  | .inr (.inr p₂) => do
      let (ctr, π) := p₂
      let (hst, _) ← get
      match hst.pending with
      | none => return none
      | some (msg, W) =>
          let pk := SecretKeyCore.pk core sk
          let x : GrindStatement gp core := ⟨W, msg, pk, insts hst.prep, ctr⟩
          if ctr < gp.params.L then
            if arg.verify x π then
              let inLang ← StateT.lift (grindLang core x)
              if inLang then pure ()
              else modify fun s => (s.1, s.2 <|> some (x, π))
            else pure ()
          else pure ()
          let r ← StateT.lift (hwSign₁Pure core arg sk hst p₂)
          match r with
          | none => return none
          | some (p₃, _pred, hst') =>
              modify fun s => (hst', s.2)
              return some (p₃, hst')

/-- `H_msg` queries of a program over the ambient oracles alone (the world of the soundness
adversary, which has no hardware oracles). -/
abbrev IsHmsgQuery₀ : (romSpec core).Domain → Prop := fun t => IsHmsgQuery core (κ := Empty) (.inl t)

/-- `H^grind` queries of a program over the ambient oracles alone. -/
abbrev IsGrindQuery₀ : (romSpec core).Domain → Prop :=
  fun t => IsGrindQuery core (κ := Empty) (.inl t)

/-- **The soundness adversary S**: run the real forgery game under the instrumented second move
and output the first recorded soundness break (a real-public-key fallback otherwise). Its hash
queries are the adversary's, the simulated hardware's, and the dead grind's: at most
`q_H + q_F (L + 1)` queries to `H_msg` and `q_G + q_F (L + 1)` to `H^grind`
(`Proof/QueryBounds/Reductions.lean`, `soundnessAdvPure_hmsgQueryBound`,
`soundnessAdvPure_grindQueryBound`). -/
noncomputable def soundnessAdvPure [Nonempty Pf]
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) : arg.SoundnessAdversary where
  main := do
    let (pk, sk) ← keygen core
    let (bm, hst₀) ← hwBoot core sk
    let fallback : GrindStatement gp core × Pf :=
      (⟨Classical.arbitrary core.W, [], pk, insts hst₀.prep, 0⟩, Classical.arbitrary Pf)
    let (_, (_, w?)) ←
      (simulateQ ((romSpec core).passthrough + sndImplPure core arg sk) (adv.main pk bm hst₀)).run
        (hst₀, none)
    return w?.getD fallback

end SphincsG.SW
