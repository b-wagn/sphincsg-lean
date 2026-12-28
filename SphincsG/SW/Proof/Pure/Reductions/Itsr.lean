import SphincsG.SW.Proof.Pure.Reductions
import SphincsG.ITSR.Instantiation

/-!
# Reduction B₂: from the software-assisted forgery game to ITSR-GRCS

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

`itsrsReductionPure arg A` is an ITSR-GRCS adversary. It generates the SLH-DSA key pair itself, so
it holds `sk` and can produce every FORS and hypertree signature; what it cannot choose is which
FORS instance a signature uses, which is decided by the game's prepared list `Prep`, mirrored by
the reduction's hardware state (`hst.prep[i].inst = Prep[i]`).

The four-move protocol is translated to the `Reset`/`Start`/`Finish` oracles of ITSR-GRCS:

* `Boot` → `Reset`: receive the fresh list and pre-sign every entry, clearing the pending session.
* `Sig₀(m)` → `Start(pk.seed, pk.root, m)`: while a session is pending, refuse (`⊥`); otherwise
  sample a dead `Opt` (keeping the random tape aligned with the fresh-seed joint game), call
  `Start`, store the pending session `(m, W)` and return `W`.
* `Sig₁(ctr, π)` → the `arg.verify` gate, then, on an accepted proof below `L`, call `Finish`.
  `Finish` grinds on the open session, records the transcript, and returns the hit directly (as
  the hardware `itsrReduction`'s `Target`), so it costs no `H^grind` query of the reduction. On a
  miss (`⊥`), keep the session pending, exactly as the hybrid `hwSign₁HybridPure` does; on a hit, sign
  the digest, refill the slot with the returned replacement, and close the session.
* From `A`'s forgery `(m*, σ*)` it outputs `(σ*.R, (pk.seed, pk.root, m*))`.

`arg.verify` is a pure, oracle-free gate; it never costs a query, so the reduction forwards the
adversary's `H_msg`/`H^grind` queries one-to-one. The faithfulness proof (`Proof/Pure/Faithful/Itsr.lean`)
identifies this reduction with the ITSR projection of the fresh-seed joint game; on a post-miss
retry the joint game re-grinds the same cached seed (deterministically a miss) while `Finish`
finds no open session, and both return `⊥` keeping the session pending.
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR SphincsG.HW

namespace SphincsG.SW

open SphincsG.HW SphincsG.SW SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- Translate the software-assisted hardware oracles into the ITSR-GRCS oracles, keeping the
hardware state aligned with the game's prepared list. -/
def itsrsTranslatePure (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwStateSW gp core) (OracleComp (itsrsWorldSpec core)))
  | .inl () => do
      let Prep ← StateT.lift (liftM ((romSpec core + itsrsOracleSpec core).query (.inr (.inl ()))))
      let prepHst ← StateT.lift (embed core (itsrsOracleSpec core) (prepareAll core sk Prep))
      set (⟨prepHst, none⟩ : HwStateSW gp core)
      return (prepHst, ⟨prepHst, none⟩)
  | .inr (.inl msg) => do
      let s ← get
      match s.pending with
      | some _ => return none
      | none =>
          -- a dead sample standing in for the signer's `Opt`, keeping the simulation of the
          -- fresh-seed joint game syntactically exact
          let _Opt ← StateT.lift (embed core (itsrsOracleSpec core) ($ᵗ core.Opt))
          let w? ← StateT.lift (liftM ((romSpec core + itsrsOracleSpec core).query
            (.inr (.inr (.inl (pk.pkSeed, pk.pkRoot, msg))))))
          match w? with
          | none => return none
          | some W =>
              set (⟨s.prep, some (msg, W)⟩ : HwStateSW gp core)
              return some (W, ⟨s.prep, some (msg, W)⟩)
  | .inr (.inr p₂) => do
      let (ctr, π) := p₂
      let s ← get
      match s.pending with
      | none => return none
      | some (msg, W) =>
          if ctr < gp.params.L then
            if arg.verify ⟨W, msg, pk, insts s.prep, ctr⟩ π then
              -- the game grinds and records the transcript; `Finish` returns the hit directly
              -- (as the hardware `itsrReduction`'s `Target`), costing no `H^grind` query of ours
              let fin? ← StateT.lift (liftM ((romSpec core + itsrsOracleSpec core).query
                (.inr (.inr (.inr ())))))
              match fin? with
              | none => return none  -- a miss keeps the session pending (as the hybrid)
              | some (R, y, i, I') =>
                  let parts := splitDigest gp.params.toParams y
                  let forsSig ← StateT.lift (embed core (itsrsOracleSpec core)
                    (forsSign core sk parts.forsInstance parts.md))
                  let σ : SignatureCore gp.params.toParams core := ⟨R, forsSig, s.prep[i].htSig⟩
                  let fresh ← StateT.lift (embed core (itsrsOracleSpec core)
                    (prepare core sk I'))
                  set (⟨s.prep.set i fresh, none⟩ : HwStateSW gp core)
                  return some (⟨R, forsSig, s.prep[i].htSig, fresh⟩, ⟨s.prep.set i fresh, none⟩)
            else return none
          else return none

/-- **Reduction B₂**: the ITSR-GRCS adversary. The game's initial prepared list `Prep₀` becomes
the initial hardware state by pre-signing its instances; every `Boot` of the forgery adversary
becomes a `Reset`. -/
noncomputable def itsrsReductionPure
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) :
    ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L where
  main Prep₀ := do
    let (pk, sk) ← embed core (itsrsOracleSpec core) (keygen core)
    let hst₀ ← embed core (itsrsOracleSpec core) (prepareAll core sk Prep₀)
    let ((msg, σ), _) ←
      (simulateQ (ambientImpl core (itsrsOracleSpec core) (σ := HwStateSW gp core)
          + itsrsTranslatePure core arg pk sk)
        (adv.main pk hst₀ ⟨hst₀, none⟩)).run ⟨hst₀, none⟩
    return (σ.randomness, (pk.pkSeed, pk.pkRoot, msg))

end SphincsG.SW
