import SphincsG.SW.Statements.Assumptions.ArgSoundness
import SphincsG.SW.Statements.Reductions

/-!
# The soundness adversary `S` (soundness hop)

The first hop of the decomposition replaces the scheme (`hwSign₁`, which locates the hit at the
*submitted* counter, `locateAt`) by the hybrid (`hwSign₁Hybrid`, which grinds from `0`,
`locateFirst`). The two second moves differ exactly when the verifier accepted a statement
outside the language of first hits, i.e. a soundness break. `soundnessAdvSW arg A` is the
soundness adversary that extracts such a break. It lives in the world of the scheme, with the
argument's random oracle: it forwards the forger's queries to that oracle, and the simulated
hardware runs the verifier on it.

It runs the **real** forgery game, instrumenting the second move (`sndImpl`): whenever a session
is pending, the counter is below `L` and the verifier accepts, it performs a *dead* grind from
`0` (`grindLang`, its result used for nothing else) and, if the submitted counter is not the
first hit, records the statement and the proof; the move is then finished as in the scheme
(`sndFinish`). `soundnessAdvSW` outputs the first recorded break.

The fallback output, used only when no break occurred, is built from the real public key, so no
extra inhabitation of the core types is needed. It is a fixed statement with a fixed proof; if
the verifier happens to accept it although the statement is false, this only increases
`Adv^sound(S(A))`, and it is covered by the soundness of the argument system (a constant output
needs no oracle query).
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

open SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-- The state of the instrumented second move: the hardware state and the first recorded
soundness break, if any. -/
abbrev SndState (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core]
    (Pf : Type) := HwStateSW gp core × Option (GrindStatement gp core × Pf)

/-- The instrumented second hardware move once the verifier has accepted the proof `π` of the
statement `x` of the pending session `(msg, _)`: a dead grind decides whether `x` is in the
language (its result is used for nothing else), the first accepted statement outside the language
is recorded with its proof, and the move is finished as in the scheme (`hwFinish` at the
submitted counter). Returns the answer of the oracle and the new state (hardware state and
recorded break). -/
def sndFinish (sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (w : Option (GrindStatement gp core × Pf)) (msg : List Byte) (x : GrindStatement gp core)
    (π : Pf) :
    OracleComp (romSpec core) (Option (Msg₃ gp core × HwStateSW gp core) × SndState gp core Pf) :=
      do
  let inLang ← grindLang core x
  let w' := if inLang then w else w <|> some (x, π)
  let r ← hwFinish core (locateAt core) sk hst msg x
  match r with
  | none => return (none, (hst, w'))
  | some (p₃, _pred, hst') => return (some (p₃, hst'), (hst', w'))

/-- The instrumented real hardware oracles of `scheme`: `Boot`, `Sig₀` and `Sig₁` as in the
scheme, with the second move recording a soundness break. On a pending session and a counter
below `L` the verifier is run (on the argument's oracle); if it accepts, the move continues with
`sndFinish` (dead grind, record, finish). -/
def sndImpl (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (SndState gp core Pf) (OracleComp (romSpec core + aSpec)))
  | .inl () => StateT.mk fun s => do
      let r ← embed core aSpec (hwBoot (m := OracleComp (romSpec core)) core sk)
      return (r, (r.2, s.2))
  | .inr (.inl msg) => StateT.mk fun s => do
      let r ← embed core aSpec (hwSign₀ (m := OracleComp (romSpec core)) core sk s.1 msg)
      match r with
      | none => return (none, s)
      | some (W, hst') => return (some (W, hst'), (hst', s.2))
  | .inr (.inr p₂) => StateT.mk fun s =>
      match s.1.pending with
      | none => pure (none, s)
      | some (msg, W) =>
          if p₂.1 < gp.params.L then do
            let x : GrindStatement gp core :=
              ⟨W, msg, SecretKeyCore.pk core sk, insts s.1.prep, p₂.1⟩
            let ok ← liftComp (arg.verify x p₂.2) (romSpec core + aSpec)
            if ok then embed core aSpec (sndFinish core sk s.1 s.2 msg x p₂.2)
            else pure (none, s)
          else pure (none, s)

/-- **The soundness adversary S**, in the world with the argument's oracle: run the real forgery
game of `scheme` under the instrumented second move and output the first recorded soundness
break (a real-public-key fallback otherwise). Its queries to the argument's oracle are those of
the forger and those of the verifier in the simulated hardware. -/
noncomputable def soundnessAdvSW [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) : arg.SoundnessAdversary where
  main := do
    let (pk, sk) ← embed core aSpec (keygen (m := OracleComp (romSpec core)) core)
    let (bm, hst₀) ← embed core aSpec (hwBoot (m := OracleComp (romSpec core)) core sk)
    let fallback : GrindStatement gp core × Pf :=
      (⟨Classical.arbitrary core.W, [], pk, insts hst₀.prep, 0⟩, Classical.arbitrary Pf)
    let (_, (_, w?)) ←
      (simulateQ ((romSpec core + aSpec).passthrough + sndImpl core aSpec arg sk)
        (adv.main pk bm hst₀)).run (hst₀, none)
    return w?.getD fallback

end SphincsG.SW
