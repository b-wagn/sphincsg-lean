import SphincsG.HW.Scheme.SphincsG
import SphincsG.HW.Statements.Reductions
import SphincsG.SW.Model.Unforgeability
import SphincsG.SW.Scheme.Argument
import SphincsG.SW.Scheme.Runtime

/-!
# The SPHINCS-G software-assisted scheme

The software-assisted construction of the manuscript (Section "Solution with Software-Assisted
Grinding") as a `WSSHS`. It reuses the hardware-only building blocks of
`SphincsG.HW.Scheme.SphincsG` (`Prepared`, `HwState`, `boot`, `prepare`, `hgrind`, `seedPrf`,
`verify`) without modifying them; the hardware-only scheme stays as it is.

The scheme is parametrized by a non-interactive argument system `arg` for the language of first
hits, whose prover and verifier have access to a random oracle `aSpec` of their own (`NIArg`,
`Scheme/Argument.lean`). The scheme therefore lives in the oracle world `romSpec core + aSpec`:
uniform sampling, the scheme's hash functions, and the argument's oracle (`Scheme/Runtime.lean`).
Only the prover and the verifier query the argument's oracle; every other algorithm is an
algorithm over the scheme's world, run unchanged in the larger world (`embed core aSpec`, which
forwards every query).

## The protocol (decisions of 2026-10-29)

* **Boot.** The hardware samples and pre-signs `B` FORS instances exactly as in the hardware-only
  scheme and sends the whole prepared list to the software. The hardware keeps the list (with the
  hypertree signatures, so that it can predict signatures) and an empty pending session.
* **First move** (`hwSign₀`). If a session is pending, the hardware returns `⊥` and changes
  nothing. Otherwise it derives the grind seed `W := PRF_msg(sk.prf, Opt, m)` with a fresh nonce
  `Opt ∈ 𝒪`, stores the pending session `(m, W)`, and sends `W`.
* **Software reply** (`swSign₀`). The software grinds with `W` over its copy of the prepared
  list, finds the first hitting counter `ctr`, and sends `ctr` together with a proof that `ctr`
  is the first hit (statement `GrindStatement`: seed, message, public key, prepared instances,
  counter). The prover may query the argument's oracle.
* **Second move** (`hwSign₁`). If no session is pending, the counter is not below `L`, or the
  verifier (which queries the argument's oracle and nothing else) rejects the proof, the hardware
  returns `⊥` and the session stays pending. Otherwise (`hwFinish`) it recomputes
  `R := H^grind(W, ctr)` and the digest with two hash evaluations, looks up the selected instance
  in its list (again `⊥` on a miss), signs the digest with FORS, reuses the prepared hypertree
  signature, samples and prepares a replacement, and sends `R`, the FORS signature, the
  hypertree signature of the consumed slot and the replacement entry. The pair it predicts is
  `(m, (R, σ_F, σ_HT))`, and the session is closed.
* **Software completion** (`swSign₁`). The software assembles the signature from the third
  message and replaces the consumed slot in its copy by the replacement entry.
* **Verify** is SLH-DSA verification, unchanged.

How the second move locates the hit after the verifier accepted is a parameter (`hwSign₁With`):
the scheme recomputes the hit at the submitted counter (`locateAt`), the security proof's hybrid
grinds locally and signs the actual first hit, ignoring the submitted counter (`locateFirst`,
`hwSign₁Hybrid`). The two differ only when the verifier accepted a false statement, so the game
hop costs the soundness of the argument system; the hybrid is what the ITSR-GRCS reduction can
simulate with `Finish`.

## Deviations from the manuscript figure (to be written)

* The prepared list is positional (`Vector _ B`), as in the hardware-only scheme; the statement
  of the argument contains the instances only, not the hypertree signatures.
* The order of events in the second move (replacement sampled right after the hit, before the
  FORS signature) follows `signFromSeed` of the hardware-only scheme and the `Finish` oracle of
  ITSR-GRCS.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### Grinding over a list of instances -/

/-- The prepared instances of a hardware state, without the hypertree signatures. -/
abbrev Instances (gp : ValidatedParams) : Type :=
  Vector (ForsInstance gp.params.toParams) gp.params.B

variable {core} in
/-- The instances of a prepared list, without the hypertree signatures. -/
def insts (hst : HwState gp core) : Instances gp := hst.map Prepared.inst

/-- The first slot of an instance list holding instance `I`, if any. -/
def Instances.findSlot (Is : Instances gp) (I : ForsInstance gp.params.toParams) :
    Option (Fin gp.params.B) :=
  Is.findFinIdx? fun J => decide (J = I)

section grinding

variable {m : Type → Type} [Monad m]
  [HasQuery (publicHashSpec core) m] [HasQuery (grindSpec core) m]

/-- One grinding attempt at counter `ctr` over an instance list: `R := H^grind(W, ctr)`, the
digest `H_msg(R, pk.seed, pk.root, m)`, and the slot of the selected instance. -/
def grindStep (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte) (W : core.W)
    (ctr : ℕ) : m (core.Y × Bytes gp.params.toParams.m × Option (Fin gp.params.B)) := do
  let R ← hgrind core W ctr
  let digest ← PublicHash.hmsg core R pk.pkSeed pk.pkRoot msg
  return (R, digest, Is.findSlot (splitDigest gp.params.toParams digest).forsInstance)

/-- Grind from counter `ctr` for at most `fuel` attempts, returning the first hit as
`(ctr, slot, R, digest)`. -/
def grindFrom (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte) (W : core.W) :
    (ctr fuel : ℕ) →
      m (Option (ℕ × Fin gp.params.B × core.Y × Bytes gp.params.toParams.m))
  | _, 0 => pure none
  | ctr, fuel + 1 => do
      let (R, digest, slot?) ← grindStep core pk Is msg W ctr
      match slot? with
      | some i => return some (ctr, i, R, digest)
      | none => grindFrom pk Is msg W (ctr + 1) fuel

/-- The software's grind: counters `0, …, L - 1`, returning the first hit with its counter. -/
def grind (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte) (W : core.W) :
    m (Option (ℕ × Fin gp.params.B × core.Y × Bytes gp.params.toParams.m)) :=
  grindFrom core pk Is msg W 0 gp.params.L

/-! ### The language of first hits -/

/-- A statement of the argument system: "`ctr` is the first counter below `L` whose randomizer
`H^grind(W, ctr)` selects, via `H_msg(·, pk, m)`, an instance of the list `insts`". -/
structure GrindStatement (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] where
  /-- The grind seed sent by the hardware. -/
  W : core.W
  /-- The message. -/
  msg : List Byte
  /-- The public key. -/
  pk : PublicKeyCore core
  /-- The prepared instances. -/
  insts : Instances gp
  /-- The claimed first hitting counter. -/
  ctr : ℕ

/-- Membership in the language, decided by grinding: `x ∈ L^grind` iff the grind over `x.insts`
stops at counter `x.ctr`. -/
def grindLang (x : GrindStatement gp core) : m Bool := do
  let hit ← grind core x.pk x.insts x.msg x.W
  match hit with
  | some (ctr, _, _, _) => return decide (ctr = x.ctr)
  | none => return false

end grinding

/-! ### States and protocol messages -/

/-- The hardware state: the prepared list and the pending session `(m, W)`, if any. -/
structure HwStateSW (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] where
  /-- The prepared entries, as in the hardware-only scheme. -/
  prep : HwState gp core
  /-- The pending session: the message and the grind seed sent for it. -/
  pending : Option (List Byte × core.W)

/-- The software state: the public key and the software's copy of the prepared list. -/
structure SwState (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] where
  /-- The public key. -/
  pk : PublicKeyCore core
  /-- The software's copy of the prepared list. -/
  prep : HwState gp core

/-- The software's session state: its state together with the message, the seed and the slot
of the hit it reported. -/
structure Session (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] where
  /-- The software state at the start of the session. -/
  sst : SwState gp core
  /-- The message being signed. -/
  msg : List Byte
  /-- The grind seed received from the hardware. -/
  W : core.W
  /-- The slot of the reported hit. -/
  slot : Fin gp.params.B

/-- The third protocol message: the randomizer, the FORS signature, the hypertree signature of
the consumed slot, and the replacement entry for that slot. -/
structure Msg₃ (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] where
  /-- The randomizer `R` of the hit. -/
  R : core.Y
  /-- The FORS signature `σ_F`. -/
  forsSig : ForsSigCore gp.params.toParams core
  /-- The prepared hypertree signature `σ_HT^I` of the consumed slot. -/
  htSig : GeneralHypertree.Signature gp.slh core
  /-- The replacement entry for the consumed slot. -/
  fresh : Prepared gp core

/-! ### Algorithms

The algorithms in the order of the protocol. Those that do not use the argument system are
generic in the monad `m` (they are also used, in the scheme's world, by the reductions and the
proof); `swSign₀`, `hwSign₁With` and the scheme itself use the argument system and live in the
world `romSpec core + aSpec`. -/

section algorithms

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
  [HasQuery (publicHashSpec core) m] [HasQuery (grindSpec core) m]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} (aSpec : OracleSpec κ) {Pf : Type}

/-- `HWBoot(sk)`: boot as in the hardware-only scheme; the boot message is the prepared list. -/
def hwBoot (sk : SecretKeyCore core) : m (HwState gp core × HwStateSW gp core) := do
  let prep ← boot core sk
  return (prep, ⟨prep, none⟩)

/-- `SWBoot(pk, bm)`: store the public key and the prepared list. -/
def swBoot (pk : PublicKeyCore core) (bm : HwState gp core) : m (SwState gp core) :=
  pure ⟨pk, bm⟩

/-- `HWSign₀(sk, hst, m)` with the grind seed produced by `seed`: refuse while a session is
pending; otherwise derive the seed, store the pending session and send the seed. -/
def hwSign₀With (seed : List Byte → m core.W) (_sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (msg : List Byte) : m (Option (core.W × HwStateSW gp core)) := do
  match hst.pending with
  | some _ => return none
  | none =>
      let W ← seed msg
      return some (W, ⟨hst.prep, some (msg, W)⟩)

/-- `HWSign₀(sk, hst, m)` with the scheme's seed derivation `W := PRF_msg(sk.prf, Opt, m)`. -/
def hwSign₀ (sk : SecretKeyCore core) (hst : HwStateSW gp core) (msg : List Byte) :
    m (Option (core.W × HwStateSW gp core)) :=
  hwSign₀With core (seedPrf core sk) sk hst msg

/-- `SWSign₀(sst, m, W)`: grind, and send the first hitting counter with a proof that it is the
first hit. The prover may query the argument's oracle. -/
def swSign₀ (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sst : SwState gp core) (msg : List Byte) (W : core.W) :
    OracleComp (romSpec core + aSpec) (Option ((ℕ × Pf) × Session gp core)) := do
  let hit ← embed core aSpec
    (grind (m := OracleComp (romSpec core)) core sst.pk (insts sst.prep) msg W)
  match hit with
  | none => return none
  | some (ctr, i, _, _) =>
      let π ← arg.prove ⟨W, msg, sst.pk, (insts sst.prep), ctr⟩
      return some ((ctr, π), ⟨sst, msg, W, i⟩)

/-- A located hit: the slot, the randomizer and the digest. -/
abbrev Hit (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  Fin gp.params.B × core.Y × Bytes gp.params.toParams.m

/-- Locate the hit of a statement at its submitted counter: two hash evaluations, `none` on a
miss. This is what the hardware does. -/
def locateAt (x : GrindStatement gp core) : m (Option (Hit gp core)) := do
  let (R, digest, slot?) ← grindStep core x.pk x.insts x.msg x.W x.ctr
  return slot?.map fun i => (i, R, digest)

/-- Locate the first hit of a statement by local grinding, ignoring the submitted counter. This
is what the hybrid of the soundness hop does. -/
def locateFirst (x : GrindStatement gp core) : m (Option (Hit gp core)) := do
  let hit ← grind core x.pk x.insts x.msg x.W
  return hit.map fun (_, i, R, digest) => (i, R, digest)

/-- The second hardware move once the gate (pending session, counter below `L`, accepted proof)
has been passed, for the statement `x` of the pending session `(msg, _)`: locate the hit (`⊥` if
none), sample the replacement instance, sign with FORS, refill the slot, close the session and
predict the signature. -/
def hwFinish (locate : GrindStatement gp core → m (Option (Hit gp core)))
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (msg : List Byte)
    (x : GrindStatement gp core) :
    m (Option (Msg₃ gp core × (List Byte × SignatureCore gp.params.toParams core) ×
      HwStateSW gp core)) := do
  match ← locate x with
  | none => return none
  | some (i, R, digest) =>
      let parts := splitDigest gp.params.toParams digest
      -- sample the replacement instance for the consumed slot
      let I' ← $ᵗ ForsInstance gp.params.toParams
      -- sign the digest with the selected FORS instance
      let forsSig ← forsSign core sk parts.forsInstance parts.md
      let σ : SignatureCore gp.params.toParams core := ⟨R, forsSig, hst.prep[i].htSig⟩
      -- refill the consumed slot and close the session
      let fresh ← prepare core sk I'
      return some (⟨R, forsSig, hst.prep[i].htSig, fresh⟩, (msg, σ),
        ⟨hst.prep.set i fresh, none⟩)

/-- `HWSign₁(sk, hst, (ctr, π))` with hit location `locate`: on a pending session and a counter
below `L`, run the verifier (which queries the argument's oracle); if it accepts, locate the hit
and finish as in `hwFinish` (`⊥` if no hit, else sign with FORS, refill the slot, close the
session and predict the signature). Every failure returns `⊥` and leaves the session pending. -/
def hwSign₁With
    (locate : GrindStatement gp core → OracleComp (romSpec core) (Option (Hit gp core)))
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    OracleComp (romSpec core + aSpec)
      (Option (Msg₃ gp core × (List Byte × SignatureCore gp.params.toParams core) ×
        HwStateSW gp core)) :=
  match hst.pending with
  | none => pure none
  | some (msg, W) =>
      if p₂.1 < gp.params.L then do
        let x : GrindStatement gp core :=
          ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, p₂.1⟩
        let ok ← liftComp (arg.verify x p₂.2) (romSpec core + aSpec)
        if ok then embed core aSpec (hwFinish core locate sk hst msg x)
        else pure none
      else pure none

/-- `HWSign₁` of the scheme: the verifier accepts, then the hit is recomputed at the submitted
counter. -/
def hwSign₁ (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    OracleComp (romSpec core + aSpec)
      (Option (Msg₃ gp core × (List Byte × SignatureCore gp.params.toParams core) ×
        HwStateSW gp core)) :=
  hwSign₁With core aSpec (locateAt core) arg sk hst p₂

/-- `HWSign₁` of the security proof's hybrid: the verifier accepts, then the hardware grinds
locally and signs the actual first hit, ignoring the submitted counter. It differs from
`hwSign₁` only when the verifier accepted a false statement. -/
def hwSign₁Hybrid (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    OracleComp (romSpec core + aSpec)
      (Option (Msg₃ gp core × (List Byte × SignatureCore gp.params.toParams core) ×
        HwStateSW gp core)) :=
  hwSign₁With core aSpec (locateFirst core) arg sk hst p₂

/-- `SWSign₁(st, spm₃)`: assemble the signature and replace the consumed slot. -/
def swSign₁ (sess : Session gp core) (p₃ : Msg₃ gp core) :
    m (Option (SignatureCore gp.params.toParams core × SwState gp core)) :=
  pure (some (⟨p₃.R, p₃.forsSig, p₃.htSig⟩, ⟨sess.sst.pk, sess.sst.prep.set sess.slot p₃.fresh⟩))

/-- **The SPHINCS-G software-assisted scheme**, for an argument system `arg` for the language of
first hits whose prover and verifier have access to their own random oracle `aSpec`. -/
def scheme (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) :
    WSSHS (OracleComp (romSpec core + aSpec)) (List Byte) (PublicKeyCore core)
      (SecretKeyCore core) (SignatureCore gp.params.toParams core) (HwStateSW gp core)
      (HwState gp core) (SwState gp core) (Session gp core) core.W (ℕ × Pf) (Msg₃ gp core) where
  keygen := embed core aSpec (keygen (m := OracleComp (romSpec core)) core)
  hwBoot sk := embed core aSpec (hwBoot (m := OracleComp (romSpec core)) core sk)
  swBoot pk bm := embed core aSpec (swBoot (m := OracleComp (romSpec core)) core pk bm)
  hwSign₀ sk hst msg :=
    embed core aSpec (hwSign₀ (m := OracleComp (romSpec core)) core sk hst msg)
  swSign₀ := swSign₀ core aSpec arg
  hwSign₁ := hwSign₁ core aSpec arg
  swSign₁ sess p₃ :=
    embed core aSpec (swSign₁ (m := OracleComp (romSpec core)) core sess p₃)
  verify pk msg σ :=
    embed core aSpec (verify (m := OracleComp (romSpec core)) core pk msg σ)

/-- The hardware oracle interface of the scheme in the forgery game (`Boot`, `Sig₀`, `Sig₁`). -/
abbrev hwSpecSW :=
  WSSHS.hwSpec (List Byte) (HwState gp core) core.W (ℕ × Pf) (Msg₃ gp core) (HwStateSW gp core)

end algorithms

end SphincsG.SW
