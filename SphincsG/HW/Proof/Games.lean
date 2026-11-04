import SphincsG.HW.Statements.Security
import SphincsG.HW.Proof.ITSR.Instantiation
import SphincsG.HW.Proof.Infrastructure

/-!
# The joint instrumented game

The decomposition proof runs one game `J` in the scheme's own oracle world and reads the three
experiments (forgery after the PRF hop, ITSR-GRC with `B₂`, FORS-HT with `B₃`) off it as
projections.

`J` is the forgery game with the grind seed derived from a lazily sampled table `f` (the world
after the PRF hop). Its hardware handler `jImpl` performs exactly the effects of the scheme's
`Boot` and `SigUpd` and additionally records

* `Q`, the returned `(m, σ)` pairs (the forgery game's list);
* `Qi`, the ITSR-GRC transcript `(R, (pk.seed, pk.root, m), digest)` of successful signings;
* `ht` and `fs`, the FORS-HT logs of `HtSign` and `ForsSign` answers.

The initial `Boot` of the forgery game is issued *through the handler* (`withBoot`), so that
every state change happens in `jImpl`; the initial hardware state is then irrelevant and set to an
arbitrary value.

The output of `jointExperiment` is the triple of win bits `(forge, itsr, forsHt)`; all three are
computed from one final `H_msg` query on the forgery.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.Proof

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The random function replacing `PRF_msg` after the PRF hop, as a lazily sampled table. -/
abbrev SeedTable := ((core.Opt × List Byte) →ₒ core.W).QueryCache

/-- The state of the joint game. -/
structure JState (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] where
  /-- The hardware state. -/
  hst : HwState gp core
  /-- Returned `(m, σ)` pairs. -/
  Q : List (List Byte × SignatureCore gp.params.toParams core)
  /-- The seed table `f : (Opt, m) ↦ W`. -/
  f : SeedTable core
  /-- The ITSR-GRC transcript. -/
  Qi : ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m)
  /-- The `HtSign` log. -/
  ht : List (ForsInstance gp.params.toParams × GeneralHypertree.Signature gp.slh core)
  /-- The `ForsSign` log. -/
  fs : List (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core)

/-- The initial joint state. -/
noncomputable def jInit : JState gp core := ⟨dummyHst core, [], ∅, [], [], []⟩

/-- Derive the seed `W := f(Opt, m)` from the table in the joint state. -/
def jSeed (Opt : core.Opt) (msg : List Byte) :
    StateT (JState gp core) (OracleComp (romSpec core)) core.W :=
  StateT.mk fun s => do
    let (W, f') ← (liftM ((((core.Opt × List Byte) →ₒ core.W).randomOracle (Opt, msg)).run s.f) :
      OracleComp (romSpec core) (core.W × SeedTable core))
    return (W, { s with f := f' })

/-- The grind seed of the fresh-seed world: a fresh uniform `W`, recorded in the table at
`(Opt, m)` if that key is unused (bookkeeping only; the table is never read). On a fresh key this
is exactly `jSeed`, which is what the seed switch (`Proof/SeedSwitch.lean`) exploits. -/
def seedUpd (s : JState gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) : JState gp core :=
  match s.f (Opt, msg) with
  | some _ => s
  | none => { s with f := s.f.cacheQuery (Opt, msg) W }

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
@[simp] lemma seedUpd_hst (s : JState gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    (seedUpd core s Opt msg W).hst = s.hst := by unfold seedUpd; split <;> rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
@[simp] lemma seedUpd_Q (s : JState gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    (seedUpd core s Opt msg W).Q = s.Q := by unfold seedUpd; split <;> rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
@[simp] lemma seedUpd_Qi (s : JState gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    (seedUpd core s Opt msg W).Qi = s.Qi := by unfold seedUpd; split <;> rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
@[simp] lemma seedUpd_ht (s : JState gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    (seedUpd core s Opt msg W).ht = s.ht := by unfold seedUpd; split <;> rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
@[simp] lemma seedUpd_fs (s : JState gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    (seedUpd core s Opt msg W).fs = s.fs := by unfold seedUpd; split <;> rfl

def jSeedW (Opt : core.Opt) (msg : List Byte) :
    StateT (JState gp core) (OracleComp (romSpec core)) core.W :=
  StateT.mk fun s => do
    let W ← ($ᵗ core.W : OracleComp (romSpec core) core.W)
    return (W, seedUpd core s Opt msg W)

/-- The joint handler with a parametric seed derivation: the scheme's hardware oracles after the
PRF hop, with bookkeeping. -/
def jImplWith (seed : core.Opt → List Byte → StateT (JState gp core) (OracleComp (romSpec core)) core.W)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpec' core) (StateT (JState gp core) (OracleComp (romSpec core)))
  | .inl () => do
      let Is ← StateT.lift ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B)
      let σs ← Vector.ofFnM fun i => do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ
      let hst : HwState gp core := Vector.ofFn fun i => ⟨Is[i], σs[i]⟩
      modify fun s => { s with hst := hst }
      return hst
  | .inr msg => do
      let Opt ← StateT.lift ($ᵗ core.Opt)
      let W ← seed Opt msg
      let s ← get
      let hit ← StateT.lift (grind core pk s.hst msg W)
      match hit with
      | none => return (none, s.hst)
      | some (i, R, digest) =>
          let parts := splitDigest gp.params.toParams digest
          let I' ← StateT.lift ($ᵗ ForsInstance gp.params.toParams)
          let forsSig ← StateT.lift (forsSign core sk parts.forsInstance parts.md)
          modify fun s => { s with fs := s.fs ++ [(parts.forsInstance, parts.md, forsSig)] }
          let σ : SignatureCore gp.params.toParams core := ⟨R, forsSig, s.hst[i].htSig⟩
          let σHT' ← StateT.lift (htSign core sk I')
          modify fun s => { s with ht := s.ht ++ [(I', σHT')] }
          let hst' := s.hst.set i ⟨I', σHT'⟩
          modify fun s => { s with
            hst := hst', Q := s.Q ++ [(msg, σ)],
            Qi := s.Qi ++ [(R, (pk.pkSeed, pk.pkRoot, msg), digest)] }
          return (some σ, hst')

/-- The joint handler of the table world (the world after the PRF hop). -/
abbrev jImpl (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpec' core) (StateT (JState gp core) (OracleComp (romSpec core))) :=
  jImplWith core (jSeed core) pk sk

/-- The joint handler of the fresh-seed world. -/
abbrev jImplW (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpec' core) (StateT (JState gp core) (OracleComp (romSpec core))) :=
  jImplWith core (jSeedW core) pk sk

/-- The joint handler with ambient queries passed through. -/
abbrev jHandler (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpec' core) (StateT (JState gp core) (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + jImpl core pk sk

/-- The joint handler of the fresh-seed world with ambient queries passed through. -/
abbrev jHandlerW (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpec' core) (StateT (JState gp core) (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + jImplW core pk sk

/-- The message input of `H_msg` for the forgery. -/
abbrev hmsgInputOf (pk : PublicKeyCore core) (msg : List Byte) : HmsgInput core :=
  (pk.pkSeed, pk.pkRoot, msg)

/-- The three win bits, computed from the final state, the forgery, its digest and the
verification bit. -/
def winBits (pk : PublicKeyCore core) (s : JState gp core) (msg : List Byte)
    (σ : SignatureCore gp.params.toParams core) (digest : Bytes gp.params.toParams.m)
    (v : Bool) : Bool × Bool × Bool :=
  let parts := splitDigest gp.params.toParams digest
  (!decide ((msg, σ) ∈ s.Q) && v,
   decide (ITSRGRC.Wins (hmsgProblem core) s.Qi σ.randomness (hmsgInputOf core pk msg)
     digest),
   (decide (ForsHt.Uncovered (s.fs.map fun q => (q.1, q.2.1)) parts.forsInstance parts.md) ||
     decide (ForsHt.Mismatch core (s.ht, s.fs) parts.forsInstance parts.md σ.fors σ.hypertree))
     && v)

/-- The joint game with a parametric hardware handler. -/
noncomputable def jointExperimentWith
    (impl : PublicKeyCore core → SecretKeyCore core →
      QueryImpl (hwSpec' core) (StateT (JState gp core) (OracleComp (romSpec core))))
    (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    OracleComp (romSpec core) (Bool × Bool × Bool) := do
  let (pk, sk) ← keygen core
  let ((msg, σ), s) ←
    (simulateQ ((romSpec core).passthrough + impl pk sk) (withBoot core adv pk)).run
      (jInit core)
  let digest ← PublicHash.hmsg core σ.randomness pk.pkSeed pk.pkRoot msg
  let parts := splitDigest gp.params.toParams digest
  let v ← forsHtVerify core pk parts.forsInstance parts.md σ.fors σ.hypertree
  return winBits core pk s msg σ digest v

/-- **The joint game** of the table world: the forgery game after the PRF hop. -/
noncomputable abbrev jointExperiment (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    OracleComp (romSpec core) (Bool × Bool × Bool) :=
  jointExperimentWith core (jImpl core) adv

/-- **The joint game** of the fresh-seed world: as `jointExperiment`, with a fresh uniform grind
seed per signing query. This is the world the reductions `B₂`, `B₃` simulate exactly. -/
noncomputable abbrev jointExperimentW (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    OracleComp (romSpec core) (Bool × Bool × Bool) :=
  jointExperimentWith core (jImplW core) adv

end SphincsG.Proof
