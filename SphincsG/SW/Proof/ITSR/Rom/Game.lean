import SphincsG.SW.Proof.ITSR.Rom.Eager
import SphincsG.HW.Proof.ITSR.RomBound

/-!
# The eager ITSR-GRCS game under the random oracle, with flags and ghosts

The eager experiment (`Eager.lean`) in the random-oracle runtime is one simulation of the
adversary by a handler over `ProbComp` whose state is the game state together with the hash
cache. As in the hardware proof (`HW/Proof/ITSR/Rom/Game.lean`) this file defines that handler
explicitly (`KG`), with the lazily sampled random oracle inlined (`gStep`), the hash-only
grinding loop (`gLoop`), the known-seed *flag* (a `Start` whose seed has a cached `H^grind`
value), and the list of **ghosts**: the first hits of sessions that were discarded by `Reset`.
Ghosts never influence the behaviour: `KG_proj` shows that dropping the flag and the ghosts
recovers the eager handler `eK`, and `advantage_eq` rewrites the ITSR-GRCS advantage as the
probability, under `KG`, that the adversary's output wins.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW.Proof.ITSR

open SphincsG SphincsG.SW SphincsG.SW.Proof SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- A recorded target. -/
abbrev Tgt (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  ITSRGRC.Target core.Y (HmsgInput core) (Dig gp)

/-- The flagged state with ghosts. -/
structure GState where
  /-- The prepared list. -/
  Prep : Prep gp
  /-- The real transcript. -/
  Q : Trans gp core
  /-- The hash cache. -/
  cache : Cache core
  /-- The known-seed flag. -/
  flag : Bool
  /-- The ghosts: first hits of discarded sessions. -/
  ghosts : List (Tgt gp core)
  /-- The open session with its stored first hit. -/
  sess : ESession gp core

variable {core} in
/-- The eager state and cache: drop the flag and the ghosts. -/
def GState.real (g : GState core) : EState gp core × Cache core := ((g.Prep, g.Q, g.sess), g.cache)

variable {core} in
/-- The pair of a target. -/
abbrev Tgt.pair (t : Tgt gp core) : core.Y × HmsgInput core := (t.1, t.2.1)

/-! ### The handler -/

/-- One lazily sampled random-oracle query. -/
def gStep (t : (hashSpec core).Domain) : StateT (GState core) ProbComp ((hashSpec core).Range t) := do
  let g ← get
  match g.cache t with
  | some u => pure u
  | none => do
      let u ← ($ᵗ (hashSpec core).Range t : ProbComp _)
      set { g with cache := g.cache.cacheQuery t u }
      pure u

/-- Raise the flag. -/
def gFlag : StateT (GState core) ProbComp Unit := modify fun g => { g with flag := true }

/-- One grinding attempt: hash the counter and the message, and test the digest's instance. -/
def gAttempt (M : HmsgInput core) (W : core.W) (ctr : ℕ) :
    StateT (GState core) ProbComp (core.Y × Dig gp × Option (Fin gp.params.B)) := do
  let R ← gStep core (gIdx core W ctr)
  let y ← gStep core (hIdx core R M)
  let g ← get
  return (R, y, Instances.findSlot g.Prep (instOf y))

/-- The hash-only grinding loop: the first counter whose digest selects a prepared instance. -/
def gLoop (M : HmsgInput core) (W : core.W) :
    ℕ → ℕ → StateT (GState core) ProbComp (Option (EHit gp core))
  | _, 0 => pure none
  | ctr, fuel + 1 => do
      let (R, y, slot?) ← gAttempt core M W ctr
      match slot? with
      | some i => return some (ctr, i, R, y)
      | none => gLoop M W (ctr + 1) fuel

/-- The ghost of a session: its stored first hit, as a target. -/
def sessGhost : ESession gp core → List (Tgt gp core)
  | some (M, _, some (_, _, R, y)) => [(R, M, y)]
  | _ => []

/-- `Reset`: the prepared list is redrawn; a pending hit becomes a ghost. -/
def gReset : StateT (GState core) ProbComp (Prep gp) := do
  let P ← ($ᵗ Prep gp : ProbComp _)
  modify fun g => { g with Prep := P, ghosts := g.ghosts ++ sessGhost core g.sess, sess := none }
  return P

/-- `Start`: sample the seed, flag it if known, grind and store the first hit. -/
def gStart (M : HmsgInput core) : StateT (GState core) ProbComp (Option core.W) := do
  let g ← get
  match g.sess with
  | some _ => return none
  | none => do
      let W ← ($ᵗ core.W : ProbComp _)
      if KnownSeed core g.cache W then gFlag core
      let hit? ← gLoop core M W 0 gp.params.L
      modify fun g => { g with sess := some (M, W, hit?) }
      return some W

/-- `Finish`: commit the stored hit. -/
def gFinish : StateT (GState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)) := do
  let g ← get
  match g.sess with
  | none => return none
  | some (M, _, hit?) =>
      match hit? with
      | none => do
          set { g with sess := none }
          return none
      | some (_, i, R, y) => do
          let I' ← ($ᵗ Inst gp : ProbComp _)
          set { g with Prep := g.Prep.set i I', Q := g.Q ++ [(R, M, y)], sess := none }
          return some (R, y, i, I')

/-- The flagged handler of the eager experiment. -/
def KG : QueryImpl (advSpec gp core) (StateT (GState core) ProbComp)
  | .inl (.inl n) => StateT.lift (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inl (.inr t) => gStep core t
  | .inr (.inl ()) => gReset core
  | .inr (.inr (.inl M)) => gStart core M
  | .inr (.inr (.inr ())) => gFinish core

/-! ### The experiment as one simulation -/

/-- The adversary followed by the hash of its output. -/
def extG (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L) (Prep₀ : Prep gp) :
    OracleComp (advSpec gp core) (core.Y × HmsgInput core × Dig gp) := do
  let (R, M) ← adv.main Prep₀
  let y ← liftM ((advSpec gp core).query (.inl (.inr (hIdx core R M))))
  return (R, M, y)

/-- The initial state. -/
def initG (Prep₀ : Prep gp) : GState core := ⟨Prep₀, [], ∅, false, [], none⟩

variable {core} in
/-- The winning event on the final output and state. -/
def WinsAtG (z : (core.Y × HmsgInput core × Dig gp) × GState core) : Prop :=
  ITSRGRC.Wins (hmsgProblem core) z.2.Q z.1.1 z.1.2.1 z.1.2.2

instance (z : (core.Y × HmsgInput core × Dig gp) × GState core) : Decidable (WinsAtG z) := by
  unfold WinsAtG; infer_instance

/-! ### Basic facts -/

theorem gStep_run (t : (hashSpec core).Domain) (g : GState core) :
    (gStep core t).run g = (match g.cache t with
      | some u => pure (u, g)
      | none => ($ᵗ (hashSpec core).Range t) >>= fun u =>
          pure (u, { g with cache := g.cache.cacheQuery t u })) := by
  unfold gStep
  rcases h : g.cache t with _ | u <;> simp [h, StateT.run_get, StateT.run_set]

end SphincsG.SW.Proof.ITSR
