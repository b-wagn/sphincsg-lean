import SphincsG.SW.Proof.Statement.Reductions
import SphincsG.HW.Proof.Games

/-!
# The joint instrumented game (software-assisted)

The software-assisted counterpart of `SphincsG.Proof.jointExperiment`. One game `J` is run in the
scheme's own oracle world and the three experiments (forgery after the PRF hop, ITSR-GRC with
`B₂`, FORS-HT with `B₃`) are read off it as projections.

`J` is the forgery game of the **hybrid** scheme (second move grinds from `0`, `hwSign₁Hybrid`)
with the grind seed derived from a lazily sampled table `f` (the world after the PRF hop). Its
hardware handler `jImplSW` performs exactly the effects of the hybrid scheme's three hardware
oracles and additionally records, **at the second move** `Sig₁`:

* `Q`, the pairs the hardware predicts (the forgery game's list);
* `Qi`, the ITSR-GRC transcript `(R, (pk.seed, pk.root, m), digest)` of successful signings;
* `ht` and `fs`, the FORS-HT logs of the `HtSign` and `ForsSign` answers.

The first move `Sig₀` only samples the nonce, derives the seed `W` and sets the pending session;
`Boot` resamples and pre-signs. The initial `Boot` of the forgery game is issued *through the
handler* (`withBootSW`), so every state change happens in `jImplSW`; the initial hardware state is
then irrelevant.

The output of `jointExperimentSW` is the triple of win bits `(forge, itsr, forsHt)`, all computed
from one final `H_msg` query on the forgery.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- The state of the joint game: the hybrid scheme's hardware state (prepared list and pending
session), the predicted pairs, the seed table, and the three transcripts. -/
structure JStateSW (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] where
  /-- The hardware state (prepared list and pending session). -/
  hst : HwStateSW gp core
  /-- The pairs predicted by the hardware. -/
  Q : List (List Byte × SignatureCore gp.params.toParams core)
  /-- The seed table `f : (Opt, m) ↦ W`. -/
  f : SeedTable core
  /-- The ITSR-GRC transcript. -/
  Qi : ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m)
  /-- The `HtSign` log. -/
  ht : List (ForsInstance gp.params.toParams × GeneralHypertree.Signature gp.slh core)
  /-- The `ForsSign` log. -/
  fs : List (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core)

/-- The initial joint state: an arbitrary hardware state with no pending session, empty logs. -/
noncomputable def jInitSW : JStateSW gp core :=
  ⟨⟨Classical.arbitrary _, none⟩, [], ∅, [], [], []⟩

/-- Derive the seed `W := f(Opt, m)` from the table in the joint state (the table world). -/
def jSeedSW (Opt : core.Opt) (msg : List Byte) :
    StateT (JStateSW gp core) (OracleComp (romSpec core)) core.W :=
  StateT.mk fun s => do
    let (W, f') ← (liftM ((((core.Opt × List Byte) →ₒ core.W).randomOracle (Opt, msg)).run s.f) :
      OracleComp (romSpec core) (core.W × SeedTable core))
    return (W, { s with f := f' })

/-- The grind seed of the fresh-seed world: a fresh uniform `W`, recorded at `(Opt, m)` if that
key is unused (bookkeeping only; the table is never read). -/
def seedUpdSW (s : JStateSW gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    JStateSW gp core :=
  match s.f (Opt, msg) with
  | some _ => s
  | none => { s with f := s.f.cacheQuery (Opt, msg) W }

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
@[simp] lemma seedUpdSW_hst (s : JStateSW gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    (seedUpdSW core s Opt msg W).hst = s.hst := by unfold seedUpdSW; split <;> rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
@[simp] lemma seedUpdSW_Q (s : JStateSW gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    (seedUpdSW core s Opt msg W).Q = s.Q := by unfold seedUpdSW; split <;> rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
@[simp] lemma seedUpdSW_Qi (s : JStateSW gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    (seedUpdSW core s Opt msg W).Qi = s.Qi := by unfold seedUpdSW; split <;> rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
@[simp] lemma seedUpdSW_ht (s : JStateSW gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    (seedUpdSW core s Opt msg W).ht = s.ht := by unfold seedUpdSW; split <;> rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
@[simp] lemma seedUpdSW_fs (s : JStateSW gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    (seedUpdSW core s Opt msg W).fs = s.fs := by unfold seedUpdSW; split <;> rfl

/-- The grind seed of the fresh-seed world, as a state computation. -/
def jSeedWSW (Opt : core.Opt) (msg : List Byte) :
    StateT (JStateSW gp core) (OracleComp (romSpec core)) core.W :=
  StateT.mk fun s => do
    let W ← ($ᵗ core.W : OracleComp (romSpec core) core.W)
    return (W, seedUpdSW core s Opt msg W)

/-- The joint handler with a parametric seed derivation: the hybrid scheme's three hardware
oracles after the PRF hop, with bookkeeping recorded at the second move. -/
def jImplWithSW (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (seed : core.Opt → List Byte → StateT (JStateSW gp core) (OracleComp (romSpec core)) core.W)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateSW gp core) (OracleComp (romSpec core)))
  | .inl () => do
      let Is ← StateT.lift ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B)
      let σs ← Vector.ofFnM fun i => do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ
      let prep : HwState gp core := Vector.ofFn fun i => ⟨Is[i], σs[i]⟩
      modify fun s => { s with hst := ⟨prep, none⟩ }
      return (prep, ⟨prep, none⟩)
  | .inr (.inl msg) => do
      let s ← get
      match s.hst.pending with
      | some _ => return none
      | none =>
          let Opt ← StateT.lift ($ᵗ core.Opt)
          let W ← seed Opt msg
          modify fun s => { s with hst := ⟨s.hst.prep, some (msg, W)⟩ }
          let s ← get
          return some (W, s.hst)
  | .inr (.inr p₂) => do
      let (ctr, π) := p₂
      let s ← get
      match s.hst.pending with
      | none => return none
      | some (msg, W) =>
          if ctr < gp.params.L then
            if arg.verify ⟨W, msg, pk, insts s.hst.prep, ctr⟩ π then
              let hit ← StateT.lift (grind core pk (insts s.hst.prep) msg W)
              match hit with
              | none => return none
              | some (_, i, R, digest) =>
                  let parts := splitDigest gp.params.toParams digest
                  let I' ← StateT.lift ($ᵗ ForsInstance gp.params.toParams)
                  let forsSig ← StateT.lift (forsSign core sk parts.forsInstance parts.md)
                  modify fun s => { s with fs := s.fs ++ [(parts.forsInstance, parts.md, forsSig)] }
                  let σ : SignatureCore gp.params.toParams core := ⟨R, forsSig, s.hst.prep[i].htSig⟩
                  let σHT' ← StateT.lift (htSign core sk I')
                  modify fun s => { s with ht := s.ht ++ [(I', σHT')] }
                  let prep' := s.hst.prep.set i ⟨I', σHT'⟩
                  modify fun s => { s with
                    hst := ⟨prep', none⟩, Q := s.Q ++ [(msg, σ)],
                    Qi := s.Qi ++ [(R, (pk.pkSeed, pk.pkRoot, msg), digest)] }
                  return some (⟨R, forsSig, s.hst.prep[i].htSig, ⟨I', σHT'⟩⟩, ⟨prep', none⟩)
            else return none
          else return none

/-- The joint handler of the table world (the world after the PRF hop). -/
abbrev jImplSW (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateSW gp core) (OracleComp (romSpec core))) :=
  jImplWithSW core arg (jSeedSW core) pk sk

/-- The joint handler of the fresh-seed world (the world the reductions `B₂`, `B₃` simulate). -/
abbrev jImplWSW (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateSW gp core) (OracleComp (romSpec core))) :=
  jImplWithSW core arg (jSeedWSW core) pk sk

/-- The adversary preceded by the initial `Boot` of the forgery game, issued through the hardware
oracle interface so that the boot state flows through the handler. -/
def withBootSW (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (pk : PublicKeyCore core) :
    OracleComp (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (List Byte × SignatureCore gp.params.toParams core) := do
  let (bm, hst₀) ← liftM ((romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).query (.inr (.inl ())))
  adv.main pk bm hst₀

/-- The three win bits, computed from the final state, the forgery, its digest and the
verification bit. -/
def winBitsSW (pk : PublicKeyCore core) (s : JStateSW gp core) (msg : List Byte)
    (σ : SignatureCore gp.params.toParams core) (digest : Bytes gp.params.toParams.m)
    (v : Bool) : Bool × Bool × Bool :=
  let parts := splitDigest gp.params.toParams digest
  (!decide ((msg, σ) ∈ s.Q) && v,
   decide (ITSRGRC.Wins (hmsgProblem core) s.Qi σ.randomness (hmsgInputOf core pk msg) digest),
   (decide (ForsHt.Uncovered (s.fs.map fun q => (q.1, q.2.1)) parts.forsInstance parts.md) ||
     decide (ForsHt.Mismatch core (s.ht, s.fs) parts.forsInstance parts.md σ.fors σ.hypertree))
     && v)

/-- The joint game with a parametric hardware handler. -/
noncomputable def jointExperimentWithSW
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (impl : PublicKeyCore core → SecretKeyCore core →
      QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
        (StateT (JStateSW gp core) (OracleComp (romSpec core))))
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) :
    OracleComp (romSpec core) (Bool × Bool × Bool) := do
  let (pk, sk) ← keygen core
  let ((msg, σ), s) ←
    (simulateQ ((romSpec core).passthrough + impl pk sk) (withBootSW core arg adv pk)).run
      (jInitSW core)
  let digest ← PublicHash.hmsg core σ.randomness pk.pkSeed pk.pkRoot msg
  let parts := splitDigest gp.params.toParams digest
  let v ← forsHtVerify core pk parts.forsInstance parts.md σ.fors σ.hypertree
  return winBitsSW core pk s msg σ digest v

/-- **The joint game** of the table world: the hybrid forgery game after the PRF hop. -/
noncomputable abbrev jointExperimentSW
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) :
    OracleComp (romSpec core) (Bool × Bool × Bool) :=
  jointExperimentWithSW core arg (jImplSW core arg) adv

/-- **The joint game** of the fresh-seed world: as `jointExperimentSW`, with a fresh uniform
grind seed per first move. This is the world the reductions `B₂`, `B₃` simulate exactly. -/
noncomputable abbrev jointExperimentWSW
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) :
    OracleComp (romSpec core) (Bool × Bool × Bool) :=
  jointExperimentWithSW core arg (jImplWSW core arg) adv

end SphincsG.SW.Proof
