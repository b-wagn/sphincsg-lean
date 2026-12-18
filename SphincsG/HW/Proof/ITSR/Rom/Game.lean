import SphincsG.HW.Proof.ITSR.Instantiation
import SphincsG.HW.Proof.ITSR.Rom.Potential
import SphincsG.HW.Proof.Infrastructure

/-!
# The ITSR-GRC game of SPHINCS-G under the random oracle, with flags

The ITSR-GRC experiment for `hmsgProblem core` in the random-oracle runtime is one simulation of
the adversary by a handler over `ProbComp` whose state is the game state (prepared list,
transcript) together with the hash cache. This file defines that handler *explicitly*
(`KF`), with the lazily sampled random oracle inlined, extended by a Boolean *flag* that records
the one low-probability event the potential argument charges separately:

* **known seed**: a `Target` query draws a grind seed `W` for which some `H^grind(W, ctr)`,
  `ctr < L`, is already cached (so the randomizers of its attempts are not fresh).

(A *landing* of an attempt's randomizer on a cached `H_msg` pair is not flagged: the potential
pays for it, see `Rom/State.lean`.) The flag never influences the behaviour; `KF_proj` shows that dropping it recovers the
composed handler `KR` of the real experiment, and `advantage_eq` rewrites the ITSR-GRC
advantage as the probability, under `KF`, that the adversary's output wins.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.Proof.ITSR

open SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Types -/

/-- FORS instances. -/
abbrev Inst (gp : ValidatedParams) := ForsInstance gp.params.toParams

/-- `H_msg` digests. -/
abbrev Dig (gp : ValidatedParams) := Bytes gp.params.toParams.m

/-- The game state: prepared list and transcript. -/
abbrev IState := ITSRGRC.State core.Y (HmsgInput core) (Dig gp) (Inst gp) gp.params.B

/-- The hash cache. -/
abbrev Cache := (hashSpec core).QueryCache

/-- The adversary's oracle specification. -/
abbrev advSpec :=
  romSpec core + ITSRGRC.oracleSpec core.Y (HmsgInput core) (Dig gp) (Inst gp) gp.params.B

/-- The cache index of `H_msg(R, M)`. -/
abbrev hIdx (R : core.Y) (M : HmsgInput core) : (hashSpec core).Domain :=
  .inl (.hmsg R M.1 M.2.1 M.2.2)

/-- The cache index of `H^grind(W, ctr)`. -/
abbrev gIdx (W : core.W) (ctr : ℕ) : (hashSpec core).Domain := .inr (W, ctr)

/-- The instance selected by a digest. -/
abbrev instOf (y : Dig gp) : Inst gp := (splitDigest gp.params.toParams y).forsInstance

/-- The flagged state. -/
structure FState where
  /-- The prepared list. -/
  Prep : ITSRGRC.Prepared (Inst gp) gp.params.B
  /-- The transcript. -/
  Q : ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp)
  /-- The hash cache. -/
  cache : Cache core
  /-- The flag. -/
  flag : Bool

variable {core} in
/-- The state of the real handler: drop the flag. -/
def FState.real (s : FState core) : IState core × Cache core := ((s.Prep, s.Q), s.cache)

/-! ### The flagged handler -/

/-- One lazily sampled random-oracle query. -/
def roStep (t : (hashSpec core).Domain) :
    StateT (FState core) ProbComp ((hashSpec core).Range t) := do
  let s ← get
  match s.cache t with
  | some u => pure u
  | none => do
      let u ← ($ᵗ (hashSpec core).Range t : ProbComp _)
      set { s with cache := s.cache.cacheQuery t u }
      pure u

/-- Raise the flag. -/
def setFlag : StateT (FState core) ProbComp Unit := modify fun s => { s with flag := true }

/-- A hit test on a fresh digest: on a hit, record the target and refill the slot; otherwise
continue with `cont`. -/
def fAfterY (M : HmsgInput core) (R : core.Y) (y : Dig gp)
    (cont : StateT (FState core) ProbComp
      (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B))) :
    StateT (FState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)) := do
  let s ← get
  match ITSRGRC.Prepared.findSlot gp.params.B s.Prep (instOf y) with
  | some i => do
      let I' ← ($ᵗ Inst gp : ProbComp _)
      set { s with Prep := s.Prep.set i I', Q := s.Q ++ [(R, M, y)] }
      return some (R, y, i, I')
  | none => cont

/-- One attempt with randomizer `R`: hash, test. -/
def fAfterR (M : HmsgInput core) (R : core.Y)
    (cont : StateT (FState core) ProbComp
      (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B))) :
    StateT (FState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)) := do
  let y ← roStep core (hIdx core R M)
  fAfterY core M R y cont

/-- The grinding loop. -/
def fLoop (M : HmsgInput core) (W : core.W) :
    ℕ → ℕ → StateT (FState core) ProbComp
      (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B))
  | _, 0 => pure none
  | ctr, fuel + 1 => do
      let R ← roStep core (gIdx core W ctr)
      fAfterR core M R (fLoop M W (ctr + 1) fuel)

/-- The `Target` oracle with the known-seed flag. -/
def fTarget (M : HmsgInput core) :
    StateT (FState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)) := do
  let W ← ($ᵗ core.W : ProbComp _)
  let s ← get
  if ∃ ctr < gp.params.L, (s.cache (gIdx core W ctr)).isSome then setFlag core
  fLoop core M W 0 gp.params.L

/-- The `Reset` oracle. -/
def fReset : StateT (FState core) ProbComp (ITSRGRC.Prepared (Inst gp) gp.params.B) := do
  let Prep ← ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B : ProbComp _)
  modify fun s => { s with Prep := Prep }
  return Prep

/-- The flagged handler of the whole ITSR-GRC experiment. -/
def KF : QueryImpl (advSpec core) (StateT (FState core) ProbComp)
  | .inl (.inl n) => StateT.lift (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inl (.inr t) => roStep core t
  | .inr (.inl ()) => fReset core
  | .inr (.inr M) => fTarget core M

/-! ### The real handler -/

/-- The game oracles of the real experiment (`ITSRGRC.oracles` for `hmsgProblem`), with the
ambient oracles passed through. -/
noncomputable abbrev innerR :
    QueryImpl (advSpec core) (StateT (IState core) (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + ITSRGRC.oracles (hmsgProblem core) gp.params.B gp.params.L

/-- The real experiment's handler: the game oracles composed with the lazily sampled random
oracle, on the game state paired with the cache. -/
noncomputable abbrev KR : QueryImpl (advSpec core) (StateT (IState core × Cache core) ProbComp) :=
  QueryImpl.flattenStateT (composeStateT (innerR core) (hashSpec core).romImpl)

theorem KR_run (t : (advSpec core).Domain) (s : IState core) (c : Cache core) :
    (KR core t).run (s, c) =
      (fun p : (_ × IState core) × Cache core => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (hashSpec core).romImpl ((innerR core t).run s)).run c := rfl

end SphincsG.Proof.ITSR

namespace SphincsG.Proof.ITSR

open SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Dropping the flag recovers the real handler -/

/-- `KF`'s projected run, in the shape of `KR_run`. -/
abbrev projRun {α : Type} (x : ProbComp (α × FState core)) :
    ProbComp (α × (IState core × Cache core)) :=
  Prod.map id FState.real <$> x

theorem KF_proj_unif (n : ℕ) (s : FState core) :
    Prod.map id FState.real <$> (KF core (.inl (.inl n))).run s =
      (KR core (.inl (.inl n))).run s.real := by
  obtain ⟨Prep, Q, c, flag⟩ := s
  simp only [KF, KR_run, FState.real, innerR, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT', StateT.run_lift,
    simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure, liftM_self]
  have h := unifFwdImpl.simulateQ_run (hashSpec := hashSpec core)
    (unifSpec.query n : ProbComp (Fin (n + 1))) c
  rw [simulateQ_spec_query] at h
  rw [h]
  simp [FState.real, Functor.map_map]

theorem KF_proj_hash (t : (hashSpec core).Domain) (s : FState core) :
    Prod.map id FState.real <$> (KF core (.inl (.inr t))).run s =
      (KR core (.inl (.inr t))).run s.real := by
  obtain ⟨Prep, Q, c, flag⟩ := s
  simp only [KF, KR_run, FState.real, innerR, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT',simulateQ_bind, simulateQ_pure,StateT.run_bind, StateT.run_pure,roStep, StateT.run_get]
  rcases h : c t with _ | u
  · simp [h, FState.real, Functor.map_map]
  · simp [h, FState.real]

theorem KF_proj_reset (s : FState core) :
    Prod.map id FState.real <$> (KF core (.inr (.inl ()))).run s =
      (KR core (.inr (.inl ()))).run s.real := by
  obtain ⟨Prep, Q, c, flag⟩ := s
  simp only [KF, KR_run, FState.real, innerR, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    ITSRGRC.oracles, ITSRGRC.samplePrepared, fReset, liftM_run_StateT',StateT.run_bind, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind,
    simulateQ_pure, map_bind, map_pure, liftM_self]
  rw [simulateQ_romImpl_liftM_run]
  simp [FState.real, Functor.map_map]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H^grind` as a primitive query of the ambient specification. -/
theorem hgrind_eq' (W : core.W) (ctr : ℕ) :
    (hgrind core W ctr : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (gIdx core W ctr))) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H_msg` as a primitive query of the ambient specification. -/
theorem hmsg_eq' (R : core.Y) (M : HmsgInput core) :
    (PublicHash.hmsg core R M.1 M.2.1 M.2.2 : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (hIdx core R M))) := rfl

/-- The projected run of one lazily sampled oracle step is the random oracle's step. -/
theorem roStep_run (t : (hashSpec core).Domain) (s : FState core) :
    (roStep core t).run s = (match s.cache t with
      | some u => pure (u, s)
      | none => ($ᵗ (hashSpec core).Range t) >>= fun u =>
          pure (u, { s with cache := s.cache.cacheQuery t u })) := by
  unfold roStep
  rcases h : s.cache t with _ | u <;> simp [h, StateT.run_get, StateT.run_set]

/-- The real experiment's handling of a digest, as a `StateT` program. -/
noncomputable def realAfterY (M : HmsgInput core) (R : core.Y) (y : Dig gp)
    (cont : StateT (IState core) (OracleComp (romSpec core))
      (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B))) :
    StateT (IState core) (OracleComp (romSpec core))
      (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)) := do
  let (Prep, Q) ← get
  match ITSRGRC.Prepared.findSlot gp.params.B Prep (instOf y) with
  | some i => do
      let I' ← ($ᵗ Inst gp : OracleComp (romSpec core) _)
      set (Prep.set i I', Q ++ [(R, M, y)])
      return some (R, y, i, I')
  | none => cont

/-- The real experiment's attempt with randomizer `R`. -/
noncomputable def realAfterR (M : HmsgInput core) (R : core.Y)
    (cont : StateT (IState core) (OracleComp (romSpec core))
      (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B))) :
    StateT (IState core) (OracleComp (romSpec core))
      (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)) := do
  let y ← (PublicHash.hmsg core R M.1 M.2.1 M.2.2 : OracleComp (romSpec core) _)
  realAfterY core M R y cont

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The real grinding loop, one attempt unfolded. -/
theorem grindLoop_succ (M : HmsgInput core) (W : core.W) (ctr fuel : ℕ) :
    ITSRGRC.grindLoop (hmsgProblem core) gp.params.B M W ctr (fuel + 1) = (do
      let R ← (hgrind core W ctr : OracleComp (romSpec core) _)
      realAfterR core M R (ITSRGRC.grindLoop (hmsgProblem core) gp.params.B M W (ctr + 1) fuel)) := by
  simp only [ITSRGRC.grindLoop, realAfterR, realAfterY, hmsgProblem_grind, hmsgProblem_hash,
    hmsgProblem_inst]
  refine bind_congr fun R => bind_congr fun y => bind_congr fun x => ?_
  split <;> rename_i heq <;> simp only [instOf, heq]

/-- The shape of a projected run of the real handler. -/
abbrev realRun {α : Type} (x : StateT (IState core) (OracleComp (romSpec core)) α)
    (s : FState core) : ProbComp (α × (IState core × Cache core)) :=
  (fun p : (α × IState core) × Cache core => (p.1.1, (p.1.2, p.2))) <$>
    (simulateQ (hashSpec core).romImpl (x.run s.real.1)).run s.real.2

theorem fAfterY_proj (M : HmsgInput core) (R : core.Y) (y : Dig gp)
    (cont : StateT (FState core) ProbComp _)
    (contR : StateT (IState core) (OracleComp (romSpec core)) _)
    (hcont : ∀ s, Prod.map id FState.real <$> cont.run s = realRun core contR s) (s : FState core) :
    Prod.map id FState.real <$> (fAfterY core M R y cont).run s =
      realRun core (realAfterY core M R y contR) s := by
  obtain ⟨Prep, Q, c, flag⟩ := s
  simp only [fAfterY, realAfterY, realRun, FState.real, StateT.run_bind, StateT.run_get,pure_bind]
  rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B Prep (instOf y) with _ | i
  · simpa [realRun, FState.real] using hcont ⟨Prep, Q, c, flag⟩
  · simp only [liftM_run_StateT',StateT.run_bind, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, liftM_self, map_bind, map_pure]
    rw [simulateQ_romImpl_liftM_run]
    simp [FState.real, Functor.map_map]

theorem fAfterR_proj (M : HmsgInput core) (R : core.Y)
    (cont : StateT (FState core) ProbComp _)
    (contR : StateT (IState core) (OracleComp (romSpec core)) _)
    (hcont : ∀ s, Prod.map id FState.real <$> cont.run s = realRun core contR s) (s : FState core) :
    Prod.map id FState.real <$> (fAfterR core M R cont).run s =
      realRun core (realAfterR core M R contR) s := by
  obtain ⟨Prep, Q, c, flag⟩ := s
  simp only [fAfterR, realAfterR, realRun, FState.real, hmsg_eq', liftM_run_StateT',
    StateT.run_bind,bind_assoc, pure_bind, simulateQ_bind,simulateQ_spec_query, romImpl_apply_inr, randomOracle.run_eq, map_bind,liftM_self, roStep_run]
  rcases hy : c (hIdx core R M) with _ | y
  · simp only [bind_assoc, pure_bind]
    refine bind_congr fun y => ?_
    simpa [realRun, FState.real] using
      fAfterY_proj core M R y cont contR hcont ⟨Prep, Q, c.cacheQuery (hIdx core R M) y, flag⟩
  · simp only [pure_bind]
    simpa [realRun, FState.real] using fAfterY_proj core M R y cont contR hcont ⟨Prep, Q, c, flag⟩

theorem fLoop_proj (M : HmsgInput core) (W : core.W) :
    ∀ (fuel ctr : ℕ) (s : FState core),
      Prod.map id FState.real <$> (fLoop core M W ctr fuel).run s =
        realRun core (ITSRGRC.grindLoop (hmsgProblem core) gp.params.B M W ctr fuel) s
  | 0, ctr, s => by simp [fLoop, ITSRGRC.grindLoop, realRun, FState.real]
  | fuel + 1, ctr, s => by
      obtain ⟨Prep, Q, c, flag⟩ := s
      rw [grindLoop_succ]
      simp only [fLoop, realRun, FState.real, hgrind_eq', liftM_run_StateT', StateT.run_bind,
        bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query, romImpl_apply_inr,
        randomOracle.run_eq, roStep_run, map_bind, liftM_self]
      rcases hR : c (gIdx core W ctr) with _ | R
      · simp only [bind_assoc, pure_bind]
        refine bind_congr fun R => ?_
        simpa [realRun, FState.real] using fAfterR_proj core M R _ _
          (fLoop_proj M W fuel (ctr + 1)) ⟨Prep, Q, c.cacheQuery (gIdx core W ctr) R, flag⟩
      · simp only [pure_bind]
        simpa [realRun, FState.real] using fAfterR_proj core M R _ _
          (fLoop_proj M W fuel (ctr + 1)) ⟨Prep, Q, c, flag⟩

theorem KF_proj_target (M : HmsgInput core) (s : FState core) :
    Prod.map id FState.real <$> (KF core (.inr (.inr M))).run s =
      (KR core (.inr (.inr M))).run s.real := by
  obtain ⟨Prep, Q, c, flag⟩ := s
  simp only [KF, KR_run, FState.real, innerR, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    ITSRGRC.oracles, hmsgProblem_sampleSeed, fTarget, liftM_run_StateT',StateT.run_bind, StateT.run_get,bind_assoc, pure_bind, simulateQ_bind,
    map_bind, liftM_self]
  rw [simulateQ_romImpl_liftM_run]
  simp only [bind_map_left]
  refine bind_congr fun W => ?_
  split_ifs with hW
  · simp only [setFlag, StateT.run_bind, StateT.run_modify, pure_bind]
    simpa [realRun, FState.real] using fLoop_proj core M W gp.params.L 0 ⟨Prep, Q, c, true⟩
  · simpa [realRun, FState.real] using fLoop_proj core M W gp.params.L 0 ⟨Prep, Q, c, flag⟩

/-- **Dropping the flag recovers the real handler.** -/
theorem KF_proj (t : (advSpec core).Domain) (s : FState core) :
    Prod.map id FState.real <$> (KF core t).run s = (KR core t).run s.real := by
  rcases t with (n | t) | (⟨⟩ | M)
  · exact KF_proj_unif core n s
  · exact KF_proj_hash core t s
  · exact KF_proj_reset core s
  · exact KF_proj_target core M s

/-! ### The experiment as one simulation -/

/-- The adversary followed by the hash of its output: the program whose final state and output
decide the ITSR-GRC win. -/
def ext (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    OracleComp (advSpec core) (core.Y × HmsgInput core × Dig gp) := do
  let (R, M) ← adv.main Prep₀
  let y ← liftM ((advSpec core).query (.inl (.inr (hIdx core R M))))
  return (R, M, y)

/-- The initial flagged state. -/
def init (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) : FState core :=
  ⟨Prep₀, [], ∅, false⟩

variable {core} in
/-- The winning event on the final output and state. -/
def WinsAt (z : (core.Y × HmsgInput core × Dig gp) × FState core) : Prop :=
  ITSRGRC.Wins (hmsgProblem core) z.2.Q z.1.1 z.1.2.1 z.1.2.2

instance (z : (core.Y × HmsgInput core × Dig gp) × FState core) : Decidable (WinsAt z) := by
  unfold WinsAt; infer_instance

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- The ITSR-GRC experiment, with the final hash folded into the simulated program. -/
theorem experiment_eq (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L) :
    ITSRGRC.experiment adv = (do
      let Prep₀ ← (liftM ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B) : OracleComp (romSpec core) _)
      let r ← (simulateQ (innerR core) (ext core adv Prep₀)).run (Prep₀, [])
      return decide (ITSRGRC.Wins (hmsgProblem core) r.2.2 r.1.1 r.1.2.1 r.1.2.2)) := by
  unfold ITSRGRC.experiment ext
  simp only [ITSRGRC.samplePrepared, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, bind_assoc, pure_bind, simulateQ_spec_query, innerR,
    QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
    QueryImpl.id'_apply, liftM_run_StateT', hmsgProblem_hash, hmsg_eq']
  refine bind_congr fun Prep₀ => bind_congr fun r => ?_
  rcases r with ⟨⟨R, M⟩, ⟨Prep, Q⟩⟩
  simp

open MeasureTheory in
/-- **The advantage as a probability under the flagged handler**, averaged over the initial
prepared list. -/
theorem advantage_eq (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L) :
    ITSRGRC.advantage (runtime core) adv =
      ∑' Prep₀, Pr[= Prep₀ | $ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B] *
        Pr[WinsAt | (simulateQ (KF core) (ext core adv Prep₀)).run (init core Prep₀)] := by
  unfold ITSRGRC.advantage runtime
  rw [ProbCompRuntime.rom_evalDist, evalDist_apply _ MeasurableSet.of_discrete, experiment_eq]
  rw [simulateQ_bind, roSim.run'_liftM_bind, probEvent_bind_eq_tsum]
  refine tsum_congr fun Prep₀ => ?_
  congr 1
  rw [simulateQ_bind, StateT.run'_eq, simulateQ_run_simulateQ, StateT.run_bind,
    run_run_eq_map_flattenStateT]
  have hproj : Prod.map id FState.real <$> (simulateQ (KF core) (ext core adv Prep₀)).run
      (init core Prep₀) = (simulateQ (KR core) (ext core adv Prep₀)).run ((Prep₀, []), ∅) :=
    map_run_simulateQ_eq_of_query_map_eq (KF core) (KR core) FState.real (KF_proj core)
      (ext core adv Prep₀) (init core Prep₀)
  rw [← hproj]
  simp only [simulateQ_pure, StateT.run_pure,bind_pure_comp, Functor.map_map,
    probEvent_map]
  congr 1
  funext z
  simp only [WinsAt, Set.mem_singleton_iff, Function.comp_apply]
  exact propext ⟨of_decide_eq_true, decide_eq_true⟩

end SphincsG.Proof.ITSR
