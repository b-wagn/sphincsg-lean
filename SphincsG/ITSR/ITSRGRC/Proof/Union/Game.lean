import SphincsG.ITSR.ITSRGRC.Proof.Rom.Game
import SphincsG.ITSR.ITSRGRC.Proof.Union.Injection

/-!
# The seedless hidden-key game `H₁`

The hop target of the tighter bound (see `README.md`). Compared with the real experiment
(`Rom/Game.lean`, handler `KR`):

* **seedless**: the challenger's grinding randomizers are fresh uniform samples and are not
  cached under `H^grind`; the adversary's own `H^grind` queries are ordinary random-oracle
  queries. The two seed coincidences of the real game (a target's seed already queried by the
  adversary or used by an earlier target; the adversary later querying a target's seed) are
  replaced by explicit coins that raise the *bad* flag. Once bad, every query is answered by a
  fresh uniform value and the state is frozen (garbage mode).
* **hidden keys**: every grinding attempt's digest is an *attempt point* `(M, y, key)`. A missed
  attempt's point keeps its randomizer forgotten (`key = none`, a *hidden point*); a hit records
  the target and the key becomes known. Whenever a pair `(R, M)` with uncached `R` is looked up,
  the game samples a uniform injection of the hidden points of `M` into the keys unused for `M`
  (`assignF`) and *exposes* the point assigned to `R`, if any (`lookupH`). An adversary query
  exposing a point reveals its digest and fixes its key; an attempt landing on a hidden point
  either hits (then the point is recorded with its key) or misses (then nothing changes and the
  key stays forgotten). This has exactly the law of the real game under the kernel that assigns
  the hidden keys (`Hop.lean`).

Points are never removed from the list `pts`, so a point's index is a stable name for it; the
potential of the tighter bound (`Pot*.lean`) uses these indices as entries.

Winning is pair freshness of the output plus covering by the recorded targets, read off the
transcript (`WinsH`); the final hash of the output is a visible query.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-- An attempt point: the attempt's message and digest, and its randomizer once known. -/
structure HPt (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] where
  /-- The message. -/
  M : HmsgInput core
  /-- The digest. -/
  y : Dig gp
  /-- The randomizer, `none` while hidden. -/
  key : Option core.Y

/-- The state of the seedless hidden-key game. -/
structure HState where
  /-- The prepared list. -/
  Prep : ITSRGRC.Prepared (Inst gp) gp.params.B
  /-- The transcript. -/
  Q : ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp)
  /-- The visible hash cache: the adversary's own hash queries (fresh at query time). -/
  cache : Cache core
  /-- The attempt points, in order of creation. -/
  pts : List (HPt gp core)
  /-- The seeds of the adversary's `H^grind` queries. -/
  gseeds : Finset core.W
  /-- The number of `Target` queries so far. -/
  tcount : ℕ
  /-- The bad flag. -/
  bad : Bool

variable {core}

/-- A point is hidden if its key is unknown. -/
def HPt.hidden (p : HPt gp core) : Prop := p.key = none

instance (p : HPt gp core) : Decidable p.hidden := by unfold HPt.hidden; infer_instance

/-- The digest visible at `(R, M)`: the cache entry, or the digest of a point with key `R`. -/
def visDig (d : HState core) (R : core.Y) (M : HmsgInput core) : Option (Dig gp) :=
  match d.cache (hIdx core R M) with
  | some y => some y
  | none => (d.pts.find? fun p => decide (p.key = some R ∧ p.M = M)).map HPt.y

/-- The keys used for message `M`: cached pairs and known keys of points. -/
def usedKeys (d : HState core) (M : HmsgInput core) : Finset core.Y :=
  Finset.univ.filter fun R => (visDig d R M).isSome

/-- The keys not used for message `M`. -/
def unusedKeys (d : HState core) (M : HmsgInput core) : Finset core.Y :=
  Finset.univ \ usedKeys d M

/-- The indices of the hidden points of message `M`, in order of creation. -/
def hiddenIdx (pts : List (HPt gp core)) (M : HmsgInput core) : List ℕ :=
  (List.range pts.length).filter fun i =>
    decide (∃ p, pts[i]? = some p ∧ p.M = M ∧ p.hidden)

/-- Fix the key of point `i`. -/
def setKey (pts : List (HPt gp core)) (i : ℕ) (R : core.Y) : List (HPt gp core) :=
  pts.modify i fun p => { p with key := some R }

variable (core)

/-- The outcome of a lookup of a pair: the digest, and whether it was visible, a hidden point
(given by its index) or fresh. The lookup itself does not change the state. -/
inductive Lookup (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  | visible (y : Dig gp)
  | hidden (i : ℕ) (y : Dig gp)
  | fresh (y : Dig gp)

/-- **The hidden-key lookup.** For a pair `(R, M)`: if visible, return the value; otherwise sample
a uniform injection of the hidden points of `M` into the unused keys of `M`; if some hidden point
lands on `R`, it is the answer; otherwise draw a fresh digest. -/
noncomputable def lookupH (R : core.Y) (M : HmsgInput core) :
    StateT (HState core) ProbComp (Lookup gp core) := do
  let d ← get
  match visDig d R M with
  | some y => pure (.visible y)
  | none => do
      let hs := hiddenIdx d.pts M
      let κ ← (assignF (unusedKeys d M) hs.length : ProbComp _)
      match (List.finRange hs.length).find? (fun j => decide (κ j = R)) with
      | some j =>
          match d.pts[hs.get j]? with
          | some p => pure (.hidden (hs.get j) p.y)
          | none => do -- unreachable: `hiddenIdx` only lists valid indices
              let y ← ($ᵗ Dig gp : ProbComp _)
              pure (.fresh y)
      | none => do
          let y ← ($ᵗ Dig gp : ProbComp _)
          pure (.fresh y)

/-- The digest of a lookup. -/
def Lookup.dig : Lookup gp core → Dig gp
  | .visible y => y
  | .hidden _ y => y
  | .fresh y => y

/-- The adversary's `H_msg` query: a hidden point is exposed (its key fixed), a fresh digest is
cached. -/
noncomputable def hmsgH (R : core.Y) (M : HmsgInput core) : StateT (HState core) ProbComp (Dig gp) := do
  let r ← lookupH core R M
  match r with
  | .visible y => pure y
  | .hidden i y => do
      modify fun d => { d with pts := setKey d.pts i R }
      pure y
  | .fresh y => do
      modify fun d => { d with cache := d.cache.cacheQuery (hIdx core R M) y }
      pure y

/-- A hash query other than `H_msg`: the lazily sampled oracle on the visible cache. -/
def otherH (t : (hashSpec core).Domain) : StateT (HState core) ProbComp ((hashSpec core).Range t) := do
  let d ← get
  match d.cache t with
  | some u => pure u
  | none => do
      let u ← ($ᵗ (hashSpec core).Range t : ProbComp _)
      set { d with cache := d.cache.cacheQuery t u }
      pure u

/-- The adversary's `H^grind` query: record the seed; with the probability that it is one of the
targets' (forgotten) seeds, go bad. -/
noncomputable def grindH (W : core.W) (ctr : ℕ) : StateT (HState core) ProbComp core.Y := do
  let d ← get
  if W ∈ d.gseeds then otherH core (gIdx core W ctr)
  else do
    let κ ← (assignF (Finset.univ \ d.gseeds) d.tcount : ProbComp (Fin d.tcount → core.W))
    if ∃ j, κ j = W then do
      set { d with gseeds := insert W d.gseeds, bad := true }
      StateT.lift ($ᵗ core.Y : ProbComp _)
    else do
      set { d with gseeds := insert W d.gseeds }
      otherH core (gIdx core W ctr)

/-- Record a hit: the target, the refilled slot, and the point's key. -/
noncomputable def recordH (M : HmsgInput core) (R : core.Y) (r : Lookup gp core) (i : Fin gp.params.B) :
    StateT (HState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)) := do
  let I' ← ($ᵗ Inst gp : ProbComp _)
  let y := r.dig
  modify fun d =>
    { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, y)],
             pts := match r with
               | .visible _ => d.pts
               | .hidden j _ => setKey d.pts j R
               | .fresh _ => d.pts ++ [(⟨M, y, some R⟩ : HPt gp core)] }
  return some (R, y, i, I')

/-- One attempt on message `M` with a fresh randomizer: look the pair up, test the digest; on a
hit record the target, on a miss keep a fresh digest as a new hidden point and forget the
randomizer. -/
noncomputable def attemptH (M : HmsgInput core)
    (cont : StateT (HState core) ProbComp
      (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B))) :
    StateT (HState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)) := do
  let R ← ($ᵗ core.Y : ProbComp _)
  let r ← lookupH core R M
  let d ← get
  match ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf r.dig) with
  | some i => recordH core M R r i
  | none => do
      match r with
      | .fresh y => set { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] }
      | _ => pure ()
      cont

/-- The grinding loop. -/
noncomputable def loopH (M : HmsgInput core) :
    ℕ → StateT (HState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B))
  | 0 => pure none
  | fuel + 1 => attemptH core M (loopH M fuel)

/-- The `Target` query: the seed-coincidence coin, then the grinding loop. The target's seed is
uniform; it is bad if it is a seed the adversary queried, or one of the `tcount` earlier targets'
seeds, which (never having been exposed) are a uniform injection into the seeds the adversary did
not query. -/
noncomputable def targetH (M : HmsgInput core) :
    StateT (HState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)) := do
  let d ← get
  let κ ← (assignF (Finset.univ \ d.gseeds) d.tcount : ProbComp (Fin d.tcount → core.W))
  let W ← ($ᵗ core.W : ProbComp _)
  if W ∈ d.gseeds ∨ ∃ j, κ j = W then do
    set { d with bad := true }
    pure none
  else do
    set { d with tcount := d.tcount + 1 }
    loopH core M gp.params.L

/-- The `Reset` query. -/
def resetH : StateT (HState core) ProbComp (ITSRGRC.Prepared (Inst gp) gp.params.B) := do
  let Prep ← ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B : ProbComp _)
  modify fun d => { d with Prep := Prep }
  return Prep

/-- Garbage mode (after the bad flag): a fresh answer, state unchanged. -/
noncomputable def garbage {σ : Type} : QueryImpl (advSpec core) (StateT σ ProbComp)
  | .inl (.inl n) => StateT.lift (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inl (.inr t) => StateT.lift ($ᵗ (hashSpec core).Range t : ProbComp _)
  | .inr (.inl ()) => StateT.lift ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B : ProbComp _)
  | .inr (.inr _) => pure none

/-- The handler of the seedless hidden-key game, before the bad check. -/
noncomputable def KH₀ : QueryImpl (advSpec core) (StateT (HState core) ProbComp)
  | .inl (.inl n) => StateT.lift (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inl (.inr (.inl (.hmsg R pk root m))) => hmsgH core R (pk, root, m)
  | .inl (.inr (.inr (W, ctr))) => grindH core W ctr
  | .inl (.inr (.inl (.thash pk a xs))) => otherH core (.inl (.thash pk a xs))
  | .inr (.inl ()) => resetH core
  | .inr (.inr M) => targetH core M

/-- **The handler of the seedless hidden-key game.** -/
noncomputable def KH : QueryImpl (advSpec core) (StateT (HState core) ProbComp) := fun t => do
  let d ← get
  if d.bad then garbage core t else KH₀ core t

/-- The initial state. -/
def initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) : HState core :=
  ⟨Prep₀, [], ∅, [], ∅, 0, false⟩

variable {core} in
/-- The winning event on the final output and state. -/
def WinsH (z : (core.Y × HmsgInput core × Dig gp) × HState core) : Prop :=
  ITSRGRC.Wins (hmsgProblem core) z.2.Q z.1.1 z.1.2.1 z.1.2.2

instance (z : (core.Y × HmsgInput core × Dig gp) × HState core) : Decidable (WinsH z) := by
  unfold WinsH; infer_instance

/-! ### Basic run lemmas -/

theorem KH_run_bad (t : (advSpec core).Domain) {d : HState core} (hd : d.bad = true) :
    (KH core t).run d = (garbage core t).run d := by
  simp [KH, StateT.run_bind, StateT.run_get, hd]

theorem KH_run_good (t : (advSpec core).Domain) {d : HState core} (hd : d.bad = false) :
    (KH core t).run d = (KH₀ core t).run d := by
  simp [KH, StateT.run_bind, StateT.run_get, hd]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [Fintype core.Y] [Fintype core.W] in
/-- Garbage mode never changes the state. -/
theorem garbage_support {σ : Type} (t : (advSpec core).Domain) (s : σ) (z)
    (hz : z ∈ support ((garbage core t).run s)) : z.2 = s := by
  rcases t with (n | t) | (⟨⟩ | M) <;>
    simp only [garbage, StateT.run_lift, StateT.run_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hz
  · obtain ⟨_, _, rfl⟩ := hz; rfl
  · obtain ⟨_, _, rfl⟩ := hz; rfl
  · obtain ⟨_, _, rfl⟩ := hz; rfl
  · subst hz; rfl

/-- The bad flag is absorbing. -/
theorem KH_bad_mono (t : (advSpec core).Domain) (d : HState core) (hd : d.bad = true) (z)
    (hz : z ∈ support ((KH core t).run d)) : z.2.bad = true := by
  rw [KH_run_bad core t hd] at hz
  rw [garbage_support core t d z hz]; exact hd

end SphincsG.ITSR.ITSRGRC.Proof.Union
