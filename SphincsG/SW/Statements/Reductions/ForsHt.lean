import SphincsG.SW.Statements.Reductions

/-!
# Reduction B₃: from the software-assisted forgery game to FORS-HT coverage

`forsHtReductionSW arg A` is a FORS-HT adversary. It has no secret key; it answers the hardware's
pre-signatures and FORS signatures through the `HtSign` and `ForsSign` oracles, and runs the grind
on the public hash oracles.

The four-move protocol is translated to the FORS-HT world (`fhBoot`, `fhSeed`, `fhPrepare` of the
hardware development are reused):

* `Boot` → `fhBoot`: sample and pre-sign `B` instances through `HtSign`, clearing the session.
* `Sig₀(m)` → `fhSeed`: while pending, refuse; otherwise sample a dead `Opt` and a fresh seed `W`,
  store the pending session `(m, W)`, and return `W`.
* `Sig₁(ctr, π)` → the verifier's gate, then, on an accepted proof below `L`, grind on the
  public oracles (`fhsFinish`). A miss returns `⊥` and keeps the session pending (as the
  hybrid); a hit signs the digest through `ForsSign`, reuses the slot's pre-signature, refills
  the slot through `HtSign`, and closes the session.
* From `A`'s forgery it outputs the FORS-HT part `(I*, md*, σ_F*, σ_HT*)` of the forged signature.

The FORS-HT game has no argument oracle: the reduction answers `A`'s queries to the argument's
oracle from a lazily sampled table and runs the verifier on that table (`ambientArgImpl`,
`lazyVerify`, `Statements/Reductions.lean`).
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

open SphincsG SphincsG.SW

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-- The second move of `B₃` once the gate has been passed, for the pending session `(msg, W)` in
hardware state `s`: grind on the public oracles; on a miss return `⊥`, on a hit sign the digest
through `ForsSign`, refill the slot through `HtSign` and close the session. Returns the third
protocol message and the new hardware state. -/
def fhsFinish (pk : PublicKeyCore core) (s : HwStateSW gp core) (msg : List Byte) (W : core.W) :
    OracleComp (fhWorldSpec core) (Option (Msg₃ gp core × HwStateSW gp core)) := do
  let hit ← embed core (ForsHt.oracleSpec core) (grind core pk (insts s.prep) msg W)
  match hit with
  | none => return none
  | some (_, i, R, digest) =>
      let parts := splitDigest gp.params.toParams digest
      let I' ← embed core (ForsHt.oracleSpec core) ($ᵗ ForsInstance gp.params.toParams)
      let forsSig ← liftM ((romSpec core + ForsHt.oracleSpec core).query
        (.inr (.inr (parts.forsInstance, parts.md))))
      let fresh ← fhPrepare core I'
      return some (⟨R, forsSig, s.prep[i].htSig, fresh⟩, ⟨s.prep.set i fresh, none⟩)

/-- Simulate the software-assisted hardware oracles without the secret key: `HtSign` for
pre-signatures, `ForsSign` for message signatures; the grind runs on the public hash oracles.
The second state component is the lazily sampled table of the argument's oracle. -/
def fhsTranslate (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwStateSW gp core × aSpec.QueryCache) (OracleComp (fhWorldSpec core)))
  | .inl () => do
      let hst ← StateT.lift (fhBoot core)
      modify fun t => ((⟨hst, none⟩ : HwStateSW gp core), t.2)
      return (hst, ⟨hst, none⟩)
  | .inr (.inl msg) => do
      let s := (← get).1
      match s.pending with
      | some _ => return none
      | none =>
          let W ← StateT.lift (fhSeed core)
          modify fun t => ((⟨s.prep, some (msg, W)⟩ : HwStateSW gp core), t.2)
          return some (W, ⟨s.prep, some (msg, W)⟩)
  | .inr (.inr p₂) => do
      let s := (← get).1
      match s.pending with
      | none => return none
      | some (msg, W) =>
          if p₂.1 < gp.params.L then
            if ← lazyVerify core aSpec (ForsHt.oracleSpec core) arg
                ⟨W, msg, pk, insts s.prep, p₂.1⟩ p₂.2 then
              match ← StateT.lift (fhsFinish core pk s msg W) with
              | none => return none
              | some (p₃, s') =>
                  modify fun t => (s', t.2)
                  return some (p₃, s')
            else return none
          else return none

/-- **Reduction B₃**: the FORS-HT adversary. The argument's oracle is simulated by lazy sampling,
from the empty table. -/
noncomputable def forsHtReductionSW
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    ForsHt.Adversary core (romSpec core) where
  main pk := do
    let ((msg, σ), _) ←
      (simulateQ (ambientArgImpl core aSpec (ForsHt.oracleSpec core) (σ := HwStateSW gp core)
          + fhsTranslate core aSpec arg pk)
        (withBootSW core aSpec arg adv pk)).run
        ((⟨dummyHst core, none⟩ : HwStateSW gp core), ∅)
    let digest ← embed core (ForsHt.oracleSpec core)
      (PublicHash.hmsg core σ.randomness pk.pkSeed pk.pkRoot msg)
    let parts := splitDigest gp.params.toParams digest
    return (parts.forsInstance, parts.md, σ.fors, σ.hypertree)

end SphincsG.SW
