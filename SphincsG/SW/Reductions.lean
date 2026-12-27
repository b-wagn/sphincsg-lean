import SphincsG.HW.Reductions
import SphincsG.SW.Scheme
import SphincsG.ITSR.Instantiation
import SphincsG.SW.Assumptions
import SphincsG.HW.Assumptions
import SphincsG.ITSR.ITSRGRCS.ClosedForm

/-!
# Reductions of the software-assisted scheme: common tools and the PRF distinguisher `B₁`

The forger `A` against `scheme core aSpec arg` lives in the world `romSpec core + aSpec` and
queries the argument's random oracle. The games of PRF_msg, ITSR-GRCS and FORS-HT do not have
that oracle, so the reductions `B₁`, `B₂`, `B₃` **simulate the argument's oracle themselves**, by
lazy sampling, and run the verifier on the table they have sampled:

* `ambientArgImpl X`: the ambient part of a reduction living in the world `romSpec core + X`.
  The forger's queries to the scheme's oracles are forwarded; its queries to the argument's
  oracle are answered from the lazily sampled table, which is part of the reduction's state;
* `lazyVerify X arg x π`: the verifier's verdict on `(x, π)`, evaluated on the same table.

This file also defines the PRF distinguisher:

* `schemeOracleSeedSW arg`: the hybrid scheme (the second move signs the actual first hit,
  `hwSign₁Hybrid`) with `PRF_msg` replaced by the function oracle of the PRF game;
* `prfReductionSW arg A c` (**reduction B₁**): run the forgery game of that scheme with `A`,
  answering the argument's oracle by lazy sampling and the scheme's hash oracles from the initial
  cache `c` (the total cache of the hash functions in the fixed-function model, see
  `Scheme.lean`).

`B₁` is a whole game, so its argument oracle is interpreted on the game (`prfArgImpl`); `B₂` and
`B₃` translate the hardware oracles one by one and carry the table in their state
(`ambientArgImpl`). Both are the same lazy sampling.

`B₂` and `B₃` are in `Reductions.lean`, the soundness adversary `S` in
`Reductions.lean`.
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR SphincsG.HW

namespace SphincsG.SW

open SphincsG.HW

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-! ### The argument's oracle inside a reduction -/

/-- The ambient part of a reduction in the world `romSpec core + X`: queries to the scheme's
oracles are forwarded, queries to the argument's oracle are answered from the lazily sampled
table (second state component), sampling fresh entries with the uniform-sampling oracle. -/
def ambientArgImpl {κ' : Type} (X : OracleSpec κ') {σ : Type} :
    QueryImpl (romSpec core + aSpec)
      (StateT (σ × aSpec.QueryCache) (OracleComp (romSpec core + X)))
  | .inl t => StateT.lift (liftM ((romSpec core + X).query (.inl t)))
  | .inr t => StateT.mk fun s => do
      let r ← embed core X (liftComp ((aSpec.randomOracle t).run s.2) (romSpec core))
      return (r.1, (s.1, r.2))

/-- The verifier's verdict on the statement `x` and the proof `π`, evaluated by a reduction on
its lazily sampled table of the argument's oracle (second state component). -/
def lazyVerify {κ' : Type} (X : OracleSpec κ') {σ : Type}
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) (x : GrindStatement gp core)
    (π : Pf) : StateT (σ × aSpec.QueryCache) (OracleComp (romSpec core + X)) Bool :=
  StateT.mk fun s => do
    let r ← embed core X
      (liftComp ((simulateQ aSpec.randomOracle (arg.verify x π)).run s.2) (romSpec core))
    return (r.1, (s.1, r.2))

/-! ### The PRF distinguisher `B₁` -/

/-- Run a program of the scheme's world with the argument's oracle in the PRF distinguisher's
world with the argument's oracle, forwarding every query unchanged. -/
def embedPrfArg {α : Type} (x : OracleComp (romSpec core + aSpec) α) :
    OracleComp (prfWorldSpec core + aSpec) α :=
  simulateQ (fun t => match t with
    | .inl t => liftM ((prfWorldSpec core + aSpec).query (.inl (.inl t)))
    | .inr t => liftM ((prfWorldSpec core + aSpec).query (.inr t))) x

/-- Run a program of the PRF distinguisher's world in that world extended by the argument's
oracle, forwarding every query unchanged. -/
def embedPrfLeft {α : Type} (x : OracleComp (prfWorldSpec core) α) :
    OracleComp (prfWorldSpec core + aSpec) α :=
  simulateQ (fun t => liftM ((prfWorldSpec core + aSpec).query (.inl t))) x

/-- Run a forger (scheme oracles, argument's oracle, hardware oracles) in the PRF
distinguisher's world, forwarding every query unchanged. -/
def embedHwPrfArg {α : Type}
    (oa : OracleComp ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)) α) :
    OracleComp ((prfWorldSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)) α :=
  simulateQ (fun t => match t with
    | .inl (.inl t) => liftM (((prfWorldSpec core + aSpec) +
        hwSpecSW (gp := gp) core (Pf := Pf)).query (.inl (.inl (.inl t))))
    | .inl (.inr t) => liftM (((prfWorldSpec core + aSpec) +
        hwSpecSW (gp := gp) core (Pf := Pf)).query (.inl (.inr t)))
    | .inr t => liftM (((prfWorldSpec core + aSpec) +
        hwSpecSW (gp := gp) core (Pf := Pf)).query (.inr t))) oa

/-- The hybrid scheme (second move `hwSign₁Hybrid`) with `PRF_msg` replaced by the function
oracle. -/
def schemeOracleSeedSW (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) :
    WSSHS (OracleComp (prfWorldSpec core + aSpec)) (List Byte) (PublicKeyCore core)
      (SecretKeyCore core) (SignatureCore gp.params.toParams core) (HwStateSW gp core)
      (HwState gp core) (SwState gp core) (Session gp core) core.W (ℕ × Pf) (Msg₃ gp core) where
  keygen := embedPrfArg core aSpec (scheme core aSpec arg).keygen
  hwBoot sk := embedPrfArg core aSpec ((scheme core aSpec arg).hwBoot sk)
  swBoot pk bm := embedPrfArg core aSpec ((scheme core aSpec arg).swBoot pk bm)
  hwSign₀ sk hst msg :=
    embedPrfLeft core aSpec (hwSign₀With core (fun msg => seedOracle core msg) sk hst msg)
  swSign₀ sst msg p₁ := embedPrfArg core aSpec (swSign₀ core aSpec arg sst msg p₁)
  hwSign₁ sk hst p₂ := embedPrfArg core aSpec (hwSign₁Hybrid core aSpec arg sk hst p₂)
  swSign₁ sess p₃ := embedPrfArg core aSpec ((scheme core aSpec arg).swSign₁ sess p₃)
  verify pk msg σ := embedPrfArg core aSpec ((scheme core aSpec arg).verify pk msg σ)

/-- The forgery game of the hybrid scheme in the PRF distinguisher's world. -/
def prfWorldGameSW (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    OracleComp (prfWorldSpec core + aSpec) Bool :=
  WSSHS.forgeExperiment (scheme := schemeOracleSeedSW core aSpec arg)
    ⟨fun pk bm hst => embedHwPrfArg core aSpec (adv.main pk bm hst)⟩

/-- The argument's oracle answered by lazy sampling inside the PRF distinguisher's world. -/
def prfArgImpl :
    QueryImpl (prfWorldSpec core + aSpec)
      (StateT aSpec.QueryCache (OracleComp (prfWorldSpec core)))
  | .inl t => StateT.lift (liftM ((prfWorldSpec core).query t))
  | .inr t => StateT.mk fun a =>
      embed core (prfSpec core) (liftComp ((aSpec.randomOracle t).run a) (romSpec core))

/-- **Reduction B₁**: the PRF distinguisher. It runs the forgery game of the hybrid scheme whose
grind seed comes from its function oracle, answers the argument's oracle by lazy sampling, and
simulates the scheme's hash oracles lazily from the initial cache `c`. -/
def prfReductionSW (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (c : (hashSpec core).QueryCache) :
    PRFScheme.PRFAdversary (core.Opt × List Byte) core.W :=
  (simulateQ (prfSimImpl core)
    ((simulateQ (prfArgImpl core aSpec) (prfWorldGameSW core aSpec arg adv)).run' ∅)).run' c

/-- The forger preceded by the initial `Boot` of the forgery game, issued through the hardware
oracle interface so that the boot state flows through the handler. -/
def withBootSW (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (pk : PublicKeyCore core) :
    OracleComp ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf))
      (List Byte × SignatureCore gp.params.toParams core) := do
  let (bm, hst₀) ← liftM (((romSpec core + aSpec) +
    hwSpecSW (gp := gp) core (Pf := Pf)).query (.inr (.inl ())))
  adv.main pk bm hst₀

end SphincsG.SW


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
`lazyVerify`, `Reductions.lean`). This costs no hash query, so the reduction forwards
`A`'s `H_msg`/`H^grind` queries one-to-one.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

open SphincsG.HW SphincsG.SW SphincsG.ITSR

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
`lazyVerify`, `Reductions.lean`).
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

open SphincsG.HW SphincsG.SW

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

open SphincsG.HW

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


/-!
# SPHINCS-G software-assisted: the quantities of the statements

The query budget of a software-assisted forgery adversary (`QueryBudgetSW`, `WithinBudgetSW`)
and the query predicates with which the headline theorems of `Statement.lean` are
stated. The reductions are explicit programs (`Reductions.lean`); the closed form of
the random-oracle bound on ITSR-GRCS is `itsrgrcsBound` (`ITSR/ITSRGRCS/ClosedForm.lean`).
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW

open SphincsG.HW SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- A predicate on the queries of an oracle world, read in a world extended on the right: the
additional oracles (here: the hardware oracles) never satisfy it. -/
def inWorld {ι κ : Type} (P : ι → Prop) : ι ⊕ κ → Prop
  | .inl t => P t
  | .inr _ => False

instance {ι κ : Type} (P : ι → Prop) [DecidablePred P] : DecidablePred (inWorld (κ := κ) P) := by
  intro t
  unfold inWorld
  split <;> infer_instance

/-- Queries to the right summand of an oracle world (here: to the argument's oracle, in the
world `romSpec core + aSpec`). -/
def IsArgQuery {ι κ : Type} : ι ⊕ κ → Prop
  | .inl _ => False
  | .inr _ => True

instance {ι κ : Type} : DecidablePred (IsArgQuery (ι := ι) (κ := κ)) := by
  intro t
  unfold IsArgQuery
  split <;> infer_instance

section statements

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-- A query budget for a software-assisted forgery adversary: the three hardware-oracle counts
`q_B`, `q_S` (first move), `q_F` (second move), the hash-query counts, and the number of queries
to the argument's oracle. -/
structure QueryBudgetSW where
  /-- Boot queries `q_B`. -/
  boot : ℕ
  /-- First-move queries `q_S` (seeds are drawn here). -/
  sig0 : ℕ
  /-- Second-move queries `q_F`. -/
  sig1 : ℕ
  /-- `H_msg` queries `q_H`. -/
  hmsg : ℕ
  /-- `H^grind` queries `q_G`. -/
  grind : ℕ
  /-- `T_ℓ` queries `q_T`. -/
  thash : ℕ
  /-- Queries to the argument's oracle `q_ρ`. -/
  arg : ℕ

variable {core aSpec} in
/-- The adversary stays within the budget `q` on every input: at most `q.boot` boots, `q.sig0`
first moves, `q.sig1` second moves, `q.hmsg`/`q.grind`/`q.thash` queries to the scheme's hash
functions and `q.arg` queries to the argument's oracle. -/
def WSSHS.UnforgeableAdversary.WithinBudgetSW
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (q : QueryBudgetSW) : Prop :=
  adv.QueryBound q.boot q.sig0 q.sig1 ∧
  ∀ pk bm hst,
    (adv.main pk bm hst).IsQueryBoundP (inWorld (IsHmsgQuery core)) q.hmsg ∧
    (adv.main pk bm hst).IsQueryBoundP (inWorld (IsGrindQuery core)) q.grind ∧
    (adv.main pk bm hst).IsQueryBoundP (inWorld (IsThashQuery core)) q.thash ∧
    (adv.main pk bm hst).IsQueryBoundP (inWorld IsArgQuery) q.arg

end statements

end SphincsG.SW
