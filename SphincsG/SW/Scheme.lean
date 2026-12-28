import VCVio
import SphincsG.HW.Scheme
import SphincsG.Core.Grind
import SphincsG.SW.Model

/-!
# Non-interactive argument systems

The argument system of the software-assisted scheme (manuscript, Section "Non-Interactive
Arguments" and Subsection "Proof of Honest Grinding"): a non-interactive argument for the
language of "first hitting counters". The prover and the verifier have access to a random oracle
`aSpec` that is used **only inside the argument system** (think of the hash of a Fiat–Shamir or
BCS-compiled argument). It is a different oracle family from the scheme's hash functions (`T_ℓ`,
`H_msg`, `H^grind`), which define the language of first hits:

* the **verifier** is a computation over the argument's oracle alone, `OracleComp aSpec Bool`:
  it makes no oracle query to the scheme's hash functions and it has no random coins, so its
  verdict is a function of the statement, the proof and the oracle;
* the **prover** runs in the ambient world extended by the argument's oracle,
  `OracleComp (spec + aSpec)`: it evaluates the scheme's hash functions to find the witness and
  the argument's oracle to build the proof;
* a **language** is a program over the ambient world alone, `X → OracleComp spec Bool`
  (`Assumptions.lean`): by its type it does not depend on the argument's
  oracle.

Soundness is therefore the usual soundness in the random-oracle model *of the argument's oracle*,
for a language that is fixed once the scheme's hash functions are fixed (`Scheme.lean`).
The soundness game has challenger randomness (the oracle). The properties themselves (soundness,
completeness) are games in `Assumptions.lean`.

## What the types do and do not say

* "No oracle query to the scheme's hash functions" is a statement about the oracle interface.
  In the main theorem the scheme's hash functions are fixed functions `f`, and nothing prevents a
  verifier from evaluating `f` itself; the non-succinct verifier of `Proof/Sanity.lean` does. A
  succinct verifier does not, and this matters for the heuristic reading of the query budgets
  (`Proof/Main.lean`).
* That the argument's oracle is independent of the scheme's hash functions is a modelling
  assumption (`Scheme.lean`); in a deployment the two have to be domain-separated.
* There is no setup algorithm: an argument system with a common reference string is not covered.
-/

open OracleComp OracleSpec SphincsG.HW

namespace SphincsG.SW

/-- A non-interactive argument system in the random-oracle model, with statements `X` and proofs
`Pf`: `aSpec` is the argument's own random oracle, `spec` the ambient oracle world in which
statements are evaluated. The prover may query both; the verifier only the argument's oracle. -/
structure NIArg {ι κ : Type} (spec : OracleSpec ι) (aSpec : OracleSpec κ) (X Pf : Type) where
  /-- `Prove^{ρ}(x) → π`, with access to the ambient oracles and the argument's oracle `ρ`. -/
  prove (x : X) : OracleComp (spec + aSpec) Pf
  /-- `Ver^{ρ}(x, π) → b`, deterministic given the argument's oracle `ρ`. -/
  verify (x : X) (π : Pf) : OracleComp aSpec Bool

end SphincsG.SW


/-!
# Runtimes of the software-assisted analysis: programmed caches, fixed hash functions, and the
argument's random oracle

Two oracle worlds occur in the software-assisted development:

* the **scheme's world** `romSpec core`: uniform sampling and the scheme's hash oracles (`T_ℓ`,
  `H_msg`, `H^grind`). The games of PRF_msg, ITSR-GRCS and FORS-HT live here;
* the **world with the argument's oracle** `romSpec core + aSpec`, which adds the random oracle
  `aSpec` of the argument system (`Scheme.lean`). The scheme, the forgery game and the
  soundness game live here.

## The scheme's hash oracles: `romRuntime`, `fixedRuntime`

`romRuntime core c` answers the scheme's hash oracles by the lazy random-oracle handler started
from an *arbitrary* initial cache `c`. Two instances matter:

* `c = ∅`: the random-oracle model (`romRuntime_empty`), the runtime of the hardware-only
  development and of the random-oracle bound on ITSR-GRCS;
* `c = fullCache core f`, the *total* cache of a function `f` answering every hash oracle: every
  query is answered from the cache and nothing is ever sampled, so this is the standard model
  with the hash functions instantiated by `f` (`fixedRuntime core f`). The sanity theorem
  `fixedRuntime_evalDist` checks this claim: under `fixedRuntime core f` an experiment has the
  distribution of its simulation by the fixed functions `f` (`fixedImpl`), with no cache at all.

## The argument's oracle: `argRuntime`, `fixedArgRuntime`

`argRuntime core aSpec c` evaluates an experiment of the world `romSpec core + aSpec` by
answering the scheme's hash oracles as `romRuntime core c` does, and the argument's oracle by a
lazy random oracle with a table of its own, started from the **empty** table. So the argument's
oracle is a uniformly random function, independent of the scheme's hash functions, and the same
for all parties of an experiment (adversary, hardware, final checks).
`fixedArgRuntime core aSpec f := argRuntime core aSpec (fullCache core f)`: the scheme's hash
functions are the fixed functions `f`, the argument's oracle is a random oracle.

That the argument's oracle is independent of the scheme's hash functions is a modelling
assumption: in a deployment both are built from concrete hash functions and have to be
domain-separated.

## Which runtime is used where

The decomposition theorem (`Statement.lean`, `Proof/Main.lean`) is stated for fixed
hash functions `f`: its forgery and soundness terms are read under `fixedArgRuntime core aSpec f`,
its PRF, ITSR-GRCS and FORS-HT terms under `fixedRuntime core f` (the reductions simulate the
argument's oracle themselves). It is proved from an arbitrary initial cache `c`. The
random-oracle bound on ITSR-GRCS (`ITSR/ITSRGRCS/ClosedForm.lean`) is stated under `romRuntime core ∅`.
`Proof/Main.lean` explains why the scheme's hash functions are fixed in the first theorem and
random in the second, and why the two cannot be combined inside Lean.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

open SphincsG.HW

/-! ### Generic: the lazy random oracle on a total cache is a fixed function -/

section generic

variable {ι : Type} [DecidableEq ι] (hashSpec : OracleSpec ι)
  [∀ t : hashSpec.Domain, SampleableType (hashSpec.Range t)]

/-- The total cache of a function `f`: every point is programmed. -/
def fullCacheOf (f : (t : hashSpec.Domain) → hashSpec.Range t) : hashSpec.QueryCache :=
  QueryCache.ofFn fun t => some (f t)

omit [DecidableEq ι] [(t : hashSpec.Domain) → SampleableType (hashSpec.Range t)] in
@[simp] lemma fullCacheOf_apply (f : (t : hashSpec.Domain) → hashSpec.Range t)
    (t : hashSpec.Domain) : fullCacheOf hashSpec f t = some (f t) := rfl

/-- The fixed-function implementation of `unifSpec + hashSpec` in `ProbComp`: uniform sampling
passes through, a hash query `t` is answered by `f t`. -/
def fixedImplOf (f : (t : hashSpec.Domain) → hashSpec.Range t) :
    QueryImpl (unifSpec + hashSpec) ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp +
    (fun t => (pure (f t) : ProbComp (hashSpec.Range t)) : QueryImpl hashSpec ProbComp)

omit [DecidableEq ι] [(t : hashSpec.Domain) → SampleableType (hashSpec.Range t)] in
@[simp] lemma fixedImplOf_inl (f : (t : hashSpec.Domain) → hashSpec.Range t) (n : ℕ) :
    fixedImplOf hashSpec f (.inl n) = (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp [fixedImplOf]

omit [DecidableEq ι] [(t : hashSpec.Domain) → SampleableType (hashSpec.Range t)] in
@[simp] lemma fixedImplOf_inr (f : (t : hashSpec.Domain) → hashSpec.Range t)
    (t : hashSpec.Domain) : fixedImplOf hashSpec f (.inr t) = pure (f t) := by
  simp [fixedImplOf]

/-- **The lazy random oracle on a total cache is the fixed function.** Simulating `oa` with
`hashSpec.romImpl` from the total cache of `f` never samples a hash value and leaves the cache
unchanged: it is the simulation of `oa` by the fixed functions `f`. -/
theorem simulateQ_romImpl_run_fullCacheOf (f : (t : hashSpec.Domain) → hashSpec.Range t)
    {α : Type} (oa : OracleComp (unifSpec + hashSpec) α) :
    (simulateQ hashSpec.romImpl oa).run (fullCacheOf hashSpec f) =
      (·, fullCacheOf hashSpec f) <$> simulateQ (fixedImplOf hashSpec f) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      rcases t with n | t
      · rw [roSim.run_apply_inl, fixedImplOf_inl]
        simp only [bind_map_left]
        exact bind_congr fun u => ih u
      · rw [OracleSpec.romImpl_apply_inr, randomOracle.run_eq, fullCacheOf_apply, fixedImplOf_inr]
        simp only [pure_bind]
        exact ih (f t)

end generic

/-! ### The runtimes of SPHINCS-G -/

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The lazy random-oracle runtime for all SPHINCS-G hash oracles, started from the initial cache
`c` (the random oracle *programmed* at the points of `c`). -/
noncomputable abbrev romRuntime (c : (hashSpec core).QueryCache) :
    ProbCompRuntime (OracleComp (romSpec core)) :=
  ProbCompRuntime.rom (hashSpec core) c

/-- From the empty cache, `romRuntime` is the random-oracle runtime of the hardware-only
development. -/
lemma romRuntime_empty : romRuntime core ∅ = runtime core := rfl

/-- A fixed instantiation of all hash oracles of the scheme (`T_ℓ`, `H_msg`, `H^grind`): one
function per hash oracle. (`PRF`/`PRF_msg` are pure fields of `core`, not oracles.) -/
abbrev HashFns := (t : (hashSpec core).Domain) → (hashSpec core).Range t

/-- The total cache of the hash functions `f`. -/
def fullCache (f : HashFns core) : (hashSpec core).QueryCache := fullCacheOf (hashSpec core) f

/-- **The fixed-function runtime**: the hash oracles are answered by the fixed functions `f`.
It is the lazy random-oracle runtime on the total cache of `f`, so every statement proved for
`romRuntime core c` with an arbitrary `c` applies to it. -/
noncomputable abbrev fixedRuntime (f : HashFns core) : ProbCompRuntime (OracleComp
    (romSpec core)) :=
  romRuntime core (fullCache core f)

/-- The fixed-function implementation of the scheme's world: uniform sampling passes through,
hash queries are answered by `f`. -/
def fixedImpl (f : HashFns core) : QueryImpl (romSpec core) ProbComp :=
  fixedImplOf (hashSpec core) f

/-- **Sanity: the fixed-function runtime is function evaluation.** Under `fixedRuntime core f`
an experiment has the distribution of its simulation by the fixed functions `f`. -/
theorem fixedRuntime_evalDist (f : HashFns core) {α : Type} [MeasurableSpace α]
    (oa : OracleComp (romSpec core) α) :
    (fixedRuntime core f).evalDist oa = 𝒟[simulateQ (fixedImpl core f) oa] := by
  rw [fixedRuntime, romRuntime, ProbCompRuntime.rom_evalDist, StateT.run'_eq, fullCache,
    simulateQ_romImpl_run_fullCacheOf, Functor.map_map]
  simp [fixedImpl]

/-! ### The runtime of the world with the argument's oracle -/

section argRuntime

variable {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]

/-- The handler of the world with the argument's oracle: the scheme's world is handled by the
lazy random-oracle handler on the first cache, the argument's oracle by a lazy random oracle on
the second cache. -/
def argWorldImpl :
    QueryImpl (romSpec core + aSpec)
      (StateT ((hashSpec core).QueryCache × aSpec.QueryCache) ProbComp) :=
  (hashSpec core).romImpl.parallelStateT aSpec.randomOracle

/-- **The runtime of the world with the argument's oracle**: the scheme's hash oracles are the
lazy random oracle started from the initial cache `c`, the argument's oracle is a lazy random
oracle started from the empty cache. -/
noncomputable def argRuntime (c : (hashSpec core).QueryCache) :
    ProbCompRuntime (OracleComp (romSpec core + aSpec)) where
  toSemanticsVia :=
    { Sem := StateT ((hashSpec core).QueryCache × aSpec.QueryCache) ProbComp
      instMonadSem := inferInstance
      interpret := simulateQ' (argWorldImpl core aSpec)
      observe := fun mx => 𝒟[StateT.run' mx (c, ∅)]
      observe_apply_univ_le_one := fun mx => _root_.evalDist_apply_univ_le_one (StateT.run' mx (c,
      ∅)) }
  toProbCompLift := ProbCompLift.ofMonadLift _
  evalDist_map_eq f hf mx := by
    change 𝒟[StateT.run' (simulateQ (argWorldImpl core aSpec) (f <$> mx)) (c, ∅)] =
      (𝒟[StateT.run' (simulateQ (argWorldImpl core aSpec) mx) (c, ∅)]).map f
    simp only [simulateQ_map, StateT.run'_map', evalDist_map _ hf]

/-- The runtime observes the simulation by `argWorldImpl` from the caches `(c, ∅)`. -/
lemma argRuntime_evalDist (c : (hashSpec core).QueryCache) {α : Type} [MeasurableSpace α]
    (oa : OracleComp (romSpec core + aSpec) α) :
    (argRuntime core aSpec c).evalDist oa =
      𝒟[(simulateQ (argWorldImpl core aSpec) oa).run' (c, ∅)] :=
  rfl

/-- **The runtime with fixed hash functions and a random argument oracle**: the scheme's hash
oracles are answered by the fixed functions `f`, the argument's oracle is a random oracle. -/
noncomputable abbrev fixedArgRuntime (f : HashFns core) :
    ProbCompRuntime (OracleComp (romSpec core + aSpec)) :=
  argRuntime core aSpec (fullCache core f)

end argRuntime

end SphincsG.SW


/-!
# The SPHINCS-G software-assisted scheme

The software-assisted construction of the manuscript (Section "Solution with Software-Assisted
Grinding") as a `WSSHS`. It reuses the hardware-only building blocks of
`SphincsG.HW.Scheme` (`Prepared`, `HwState`, `boot`, `prepare`, `hgrind`, `seedPrf`,
`verify`) without modifying them; the hardware-only scheme stays as it is.

The scheme is parametrized by a non-interactive argument system `arg` for the language of first
hits, whose prover and verifier have access to a random oracle `aSpec` of their own (`NIArg`,
`Scheme.lean`). The scheme therefore lives in the oracle world `romSpec core + aSpec`:
uniform sampling, the scheme's hash functions, and the argument's oracle (`Scheme.lean`).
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

variable {core} in
/-- The instances of a prepared list, without the hypertree signatures. -/
def insts (hst : HwState gp core) : Instances gp := hst.map Prepared.inst

section grinding

variable {m : Type → Type} [Monad m]
  [HasQuery (publicHashSpec core) m] [HasQuery (grindSpec core) m]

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
