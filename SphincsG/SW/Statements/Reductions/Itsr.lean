import SphincsG.SW.Statements.Reductions
import SphincsG.SW.Statements.Assumptions.ItsrGrcsHmsg

/-!
# Reduction B₂: from the software-assisted forgery game to ITSR-GRCS

`itsrsReductionSW arg A` is an ITSR-GRCS adversary. It generates the SLH-DSA key pair itself, so
it holds `sk` and can produce every FORS and hypertree signature; what it cannot choose is which
FORS instance a signature uses, which is decided by the game's prepared list `Prep`, mirrored by
the reduction's hardware state (`hst.prep[i].inst = Prep[i]`).

The four-move protocol is translated to the `Reset`/`Start`/`Finish` oracles of ITSR-GRCS:

* `Boot` → `Reset`: receive the fresh list and pre-sign every entry, clearing the pending session.
* `Sig₀(m)` → `Start(pk.seed, pk.root, m)`: while a session is pending, refuse (`⊥`); otherwise
  sample a dead `Opt` (keeping the random tape aligned with the fresh-seed joint game), call
  `Start`, store the pending session `(m, W)` and return `W`.
* `Sig₁(ctr, π)` → the verifier's gate, then, on an accepted proof below `L`, call `Finish`
  (`itsrsFinish`). `Finish` grinds on the open session, records the transcript, and returns the
  hit directly, so it costs no `H^grind` query of the reduction. On a miss (`⊥`), keep the
  session pending, exactly as the hybrid `hwSign₁Hybrid` does; on a hit, sign the digest, refill
  the slot with the returned replacement, and close the session. (After a miss the game has
  closed its session while the reduction keeps its own pending: on a retried second move
  `Finish` returns `⊥` because no session is open, and the hybrid returns `⊥` because grinding
  the same seed over the same list misses again.)
* From `A`'s forgery `(m*, σ*)` it outputs `(σ*.R, (pk.seed, pk.root, m*))`.

The ITSR-GRCS game has no argument oracle: the reduction answers `A`'s queries to the argument's
oracle from a lazily sampled table and runs the verifier on that table (`ambientArgImpl`,
`lazyVerify`, `Statements/Reductions.lean`). This costs no hash query, so the reduction forwards
`A`'s `H_msg`/`H^grind` queries one-to-one.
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

/-- The second move of `B₂` once the gate has been passed, in hardware state `s`: call `Finish`;
on a miss return `⊥`, on a hit sign the digest, refill the slot with the returned replacement and
close the session. Returns the third protocol message and the new hardware state. -/
def itsrsFinish (sk : SecretKeyCore core) (s : HwStateSW gp core) :
    OracleComp (itsrsWorldSpec core) (Option (Msg₃ gp core × HwStateSW gp core)) := do
  -- the game grinds and records the transcript; `Finish` returns the hit directly
  let fin? ← liftM ((romSpec core + itsrsOracleSpec core).query (.inr (.inr (.inr ()))))
  match fin? with
  | none => return none  -- a miss keeps the session pending (as the hybrid)
  | some (R, y, i, I') =>
      let parts := splitDigest gp.params.toParams y
      let forsSig ← embed core (itsrsOracleSpec core)
        (forsSign core sk parts.forsInstance parts.md)
      let fresh ← embed core (itsrsOracleSpec core) (prepare core sk I')
      return some (⟨R, forsSig, s.prep[i].htSig, fresh⟩, ⟨s.prep.set i fresh, none⟩)

/-- Translate the software-assisted hardware oracles into the ITSR-GRCS oracles, keeping the
hardware state (first state component) aligned with the game's prepared list. The second state
component is the lazily sampled table of the argument's oracle. -/
def itsrsTranslate (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwStateSW gp core × aSpec.QueryCache) (OracleComp (itsrsWorldSpec core)))
  | .inl () => do
      let Prep ← StateT.lift (liftM ((romSpec core + itsrsOracleSpec core).query (.inr (.inl ()))))
      let prepHst ← StateT.lift (embed core (itsrsOracleSpec core) (prepareAll core sk Prep))
      modify fun t => ((⟨prepHst, none⟩ : HwStateSW gp core), t.2)
      return (prepHst, ⟨prepHst, none⟩)
  | .inr (.inl msg) => do
      let s := (← get).1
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
              modify fun t => ((⟨s.prep, some (msg, W)⟩ : HwStateSW gp core), t.2)
              return some (W, ⟨s.prep, some (msg, W)⟩)
  | .inr (.inr p₂) => do
      let s := (← get).1
      match s.pending with
      | none => return none
      | some (msg, W) =>
          if p₂.1 < gp.params.L then
            if ← lazyVerify core aSpec (itsrsOracleSpec core) arg
                ⟨W, msg, pk, insts s.prep, p₂.1⟩ p₂.2 then
              match ← StateT.lift (itsrsFinish core sk s) with
              | none => return none
              | some (p₃, s') =>
                  modify fun t => (s', t.2)
                  return some (p₃, s')
            else return none
          else return none

/-- **Reduction B₂**: the ITSR-GRCS adversary. The game's initial prepared list `Prep₀` becomes
the initial hardware state by pre-signing its instances; every `Boot` of the forgery adversary
becomes a `Reset`. The argument's oracle is simulated by lazy sampling, from the empty table. -/
noncomputable def itsrsReductionSW
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L where
  main Prep₀ := do
    let (pk, sk) ← embed core (itsrsOracleSpec core) (keygen core)
    let hst₀ ← embed core (itsrsOracleSpec core) (prepareAll core sk Prep₀)
    let ((msg, σ), _) ←
      (simulateQ (ambientArgImpl core aSpec (itsrsOracleSpec core) (σ := HwStateSW gp core)
          + itsrsTranslate core aSpec arg pk sk)
        (adv.main pk hst₀ ⟨hst₀, none⟩)).run (⟨hst₀, none⟩, ∅)
    return (σ.randomness, (pk.pkSeed, pk.pkRoot, msg))

end SphincsG.SW
