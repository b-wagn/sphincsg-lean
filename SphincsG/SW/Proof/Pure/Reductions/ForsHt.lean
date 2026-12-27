import SphincsG.SW.Proof.Pure.Games

/-!
# Reduction B₃: from the software-assisted forgery game to FORS-HT coverage

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

`forsHtReductionPure arg A` is a FORS-HT adversary. It has no secret key; it answers the hardware's
pre-signatures and FORS signatures through the `HtSign` and `ForsSign` oracles, and runs the grind
on the public hash oracles.

The four-move protocol is translated to the FORS-HT world (`fhBoot`, `fhSeed`, `fhPrepare` of the
hardware development are reused):

* `Boot` → `fhBoot`: sample and pre-sign `B` instances through `HtSign`, clearing the session.
* `Sig₀(m)` → `fhSeed`: while pending, refuse; otherwise sample a dead `Opt` and a fresh seed `W`,
  store the pending session `(m, W)`, and return `W`.
* `Sig₁(ctr, π)` → the `arg.verify` gate, then, on an accepted proof below `L`, grind on the
  public oracles. A miss returns `⊥` and keeps the session pending (as the hybrid); a hit signs
  the digest through `ForsSign`, reuses the slot's pre-signature, refills the slot through
  `HtSign`, and closes the session.
* From `A`'s forgery it outputs the FORS-HT part `(I*, md*, σ_F*, σ_HT*)` of the forged signature.
-/

open OracleComp OracleSpec SLHDSA SphincsG.HW

namespace SphincsG.SW

open SphincsG.HW SphincsG.SW SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- Simulate the software-assisted hardware oracles without the secret key: `HtSign` for
pre-signatures, `ForsSign` for message signatures; the grind runs on the public hash oracles. -/
def fhsTranslatePure (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwStateSW gp core) (OracleComp (fhWorldSpec core)))
  | .inl () => do
      let hst ← StateT.lift (fhBoot core)
      set (⟨hst, none⟩ : HwStateSW gp core)
      return (hst, ⟨hst, none⟩)
  | .inr (.inl msg) => do
      let s ← get
      match s.pending with
      | some _ => return none
      | none =>
          let W ← StateT.lift (fhSeed core)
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
              let hit ← StateT.lift (embed core (ForsHt.oracleSpec core)
                (grind core pk (insts s.prep) msg W))
              match hit with
              | none => return none
              | some (_, i, R, digest) =>
                  let parts := splitDigest gp.params.toParams digest
                  let I' ← StateT.lift (embed core (ForsHt.oracleSpec core)
                    ($ᵗ ForsInstance gp.params.toParams))
                  let forsSig ← StateT.lift (liftM ((romSpec core + ForsHt.oracleSpec core).query
                    (.inr (.inr (parts.forsInstance, parts.md)))))
                  let σ : SignatureCore gp.params.toParams core := ⟨R, forsSig, s.prep[i].htSig⟩
                  let fresh ← StateT.lift (fhPrepare core I')
                  set (⟨s.prep.set i fresh, none⟩ : HwStateSW gp core)
                  return some (⟨R, forsSig, s.prep[i].htSig, fresh⟩, ⟨s.prep.set i fresh, none⟩)
            else return none
          else return none

/-- **Reduction B₃**: the FORS-HT adversary. -/
noncomputable def forsHtReductionPure
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) :
    ForsHt.Adversary core (romSpec core) where
  main pk := do
    let ((msg, σ), _) ←
      (simulateQ (ambientImpl core (ForsHt.oracleSpec core) (σ := HwStateSW gp core)
          + fhsTranslatePure core arg pk)
        (withBootPure core arg adv pk)).run (⟨dummyHst core, none⟩ : HwStateSW gp core)
    let digest ← embed core (ForsHt.oracleSpec core)
      (PublicHash.hmsg core σ.randomness pk.pkSeed pk.pkRoot msg)
    let parts := splitDigest gp.params.toParams digest
    return (parts.forsInstance, parts.md, σ.fors, σ.hypertree)

end SphincsG.SW
