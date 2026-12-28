import SphincsG.SW.Proof.Pure.Games

/-!
# The fresh-seed joint game with a dead-session marker

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

The hybrid scheme keeps a session pending after a *miss* of the local grind (the second move
returns `⊥` and changes nothing), so a later second move on the same session grinds the same
seed again; under the random oracle this is a deterministic replay of the miss. The ITSR-GRCS
game instead *closes* the session when `Finish` finds no hit, and `B₂` (which calls `Finish`
directly) then answers every later second move of that session with `⊥` without grinding.

To make `B₂`'s faithfulness a syntactic projection, this file defines the fresh-seed joint game
`jointExperimentDSW` whose handler `jImplDSW` behaves exactly like `jImplWSW` except that it
carries a *dead* marker: a miss sets it (keeping the session pending), a second move on a dead
session returns `⊥` without grinding, `Boot` clears it. `Faithful/Dead.lean` shows that the
marker is invisible (the two joint games have the same output distribution, by replay), and
`Faithful/Itsr.lean` identifies the ITSR-GRCS experiment with `B₂` with the ITSR marginal of
this game.
-/

open OracleComp OracleSpec SLHDSA SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- The state of the dead-marker joint game: the joint state and the dead marker. -/
abbrev JStateDSW (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] := JStateSW gp core × Bool

/-- The fresh-seed joint handler with a dead-session marker (see the module docstring). -/
def jImplDSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateDSW gp core) (OracleComp (romSpec core)))
  | .inl () => do
      let Is ← StateT.lift ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B)
      let σs ← Vector.ofFnM fun i => do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => ({ s.1 with ht := s.1.ht ++ [(Is[i], σ)] }, s.2)
        pure σ
      let prep : HwState gp core := Vector.ofFn fun i => ⟨Is[i], σs[i]⟩
      modify fun s => ({ s.1 with hst := ⟨prep, none⟩ }, false)
      return (prep, ⟨prep, none⟩)
  | .inr (.inl msg) => do
      let s ← get
      match s.1.hst.pending with
      | some _ => return none
      | none =>
          let Opt ← StateT.lift ($ᵗ core.Opt)
          let W ← StateT.lift ($ᵗ core.W)
          modify fun s => ({ seedUpdSW core s.1 Opt msg W with
            hst := ⟨s.1.hst.prep, some (msg, W)⟩ }, s.2)
          let s ← get
          return some (W, s.1.hst)
  | .inr (.inr p₂) => do
      let (ctr, π) := p₂
      let s ← get
      match s.1.hst.pending with
      | none => return none
      | some (msg, W) =>
          if ctr < gp.params.L then
            if arg.verify ⟨W, msg, pk, insts s.1.hst.prep, ctr⟩ π then
              if s.2 then return none
              else
                let hit ← StateT.lift (grind core pk (insts s.1.hst.prep) msg W)
                match hit with
                | none =>
                    modify fun s => (s.1, true)
                    return none
                | some (_, i, R, digest) =>
                    let parts := splitDigest gp.params.toParams digest
                    let I' ← StateT.lift ($ᵗ ForsInstance gp.params.toParams)
                    let forsSig ← StateT.lift (forsSign core sk parts.forsInstance parts.md)
                    modify fun s => ({ s.1 with
                      fs := s.1.fs ++ [(parts.forsInstance, parts.md, forsSig)] }, s.2)
                    let σ : SignatureCore gp.params.toParams core :=
                      ⟨R, forsSig, s.1.hst.prep[i].htSig⟩
                    let σHT' ← StateT.lift (htSign core sk I')
                    modify fun s => ({ s.1 with ht := s.1.ht ++ [(I', σHT')] }, s.2)
                    let prep' := s.1.hst.prep.set i ⟨I', σHT'⟩
                    modify fun s => ({ s.1 with
                      hst := ⟨prep', none⟩, Q := s.1.Q ++ [(msg, σ)],
                      Qi := s.1.Qi ++ [(R, (pk.pkSeed, pk.pkRoot, msg), digest)] }, false)
                    return some (⟨R, forsSig, s.1.hst.prep[i].htSig, ⟨I', σHT'⟩⟩, ⟨prep', none⟩)
            else return none
          else return none

/-- **The fresh-seed joint game with the dead marker.** Same experiment as
`jointExperimentWSW`, run with `jImplDSW` from `(jInitSW, false)`; the win bits are read off the
joint-state component. -/
noncomputable def jointExperimentDSW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) :
    OracleComp (romSpec core) (Bool × Bool × Bool) := do
  let (pk, sk) ← keygen core
  let ((msg, σ), s) ←
    (simulateQ ((romSpec core).passthrough + jImplDSW core arg pk sk)
      (withBootPure core arg adv pk)).run (jInitSW core, false)
  let digest ← PublicHash.hmsg core σ.randomness pk.pkSeed pk.pkRoot msg
  let parts := splitDigest gp.params.toParams digest
  let v ← forsHtVerify core pk parts.forsInstance parts.md σ.fors σ.hypertree
  return winBitsSW core pk s.1 msg σ digest v

end SphincsG.SW.Proof
