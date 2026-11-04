import SphincsG.HW.Proof.ITSR.Union.Game

/-!
# The real game with seed bookkeeping

The real experiment's handler `KR` (`Rom/Game.lean`) extended by a *book*: the seeds of the
adversary's `H^grind` queries (`gseeds`), the seeds of the targets (`tseeds`), and a bad flag
raised exactly at the seed coincidences of the hidden-key game: a target seed that was already
queried by the adversary or used by an earlier target, or an adversary `H^grind` query on a
target's seed. The book never influences the behaviour; `KB_proj` shows that dropping it
recovers `KR`, and `advantage_eq_KB` rewrites the ITSR-GRC advantage as the probability, under
`KB`, that the adversary's output wins.

The state is `FState core × Book core`; the `flag` of the `FState` component is unused (kept
`false`) so that the lemmas of `Rom/Game.lean` about `roStep`, `fLoop`, `fReset` apply.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.Proof.ITSR.Union

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-- The seed book. -/
structure Book (core : CorePrimitives gp.params.toParams) [GrindSeed core] where
  /-- The seeds of the adversary's `H^grind` queries. -/
  gseeds : Finset core.W
  /-- The seeds of the targets. -/
  tseeds : Finset core.W
  /-- The bad flag. -/
  bad : Bool

/-- The booked state. -/
abbrev BState := FState core × Book core

variable {core}

/-- Run a computation on the `FState` component. -/
def liftL {α : Type} (x : StateT (FState core) ProbComp α) : StateT (BState core) ProbComp α :=
  fun s => (fun p : α × FState core => (p.1, (p.2, s.2))) <$> x.run s.1

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem liftL_run {α : Type} (x : StateT (FState core) ProbComp α) (s : BState core) :
    (liftL x).run s = (fun p : α × FState core => (p.1, (p.2, s.2))) <$> x.run s.1 := rfl

/-- The projection to the real state. -/
def BState.real (s : BState core) : IState core × Cache core := s.1.real

variable (core)

/-- **The real handler with seed bookkeeping.** -/
noncomputable def KB : QueryImpl (advSpec core) (StateT (BState core) ProbComp)
  | .inl (.inl n) => StateT.lift (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inl (.inr (.inl (.hmsg R pk root m))) => liftL (roStep core (hIdx core R (pk, root, m)))
  | .inl (.inr (.inl (.thash pk a xs))) => liftL (roStep core (.inl (.thash pk a xs)))
  | .inl (.inr (.inr (W, ctr))) => do
      let s ← get
      set (s.1, { s.2 with gseeds := insert W s.2.gseeds,
                           bad := s.2.bad || decide (W ∈ s.2.tseeds) })
      liftL (roStep core (gIdx core W ctr))
  | .inr (.inl ()) => liftL (fReset core)
  | .inr (.inr M) => do
      let W ← ($ᵗ core.W : ProbComp _)
      let s ← get
      set (s.1, { s.2 with tseeds := insert W s.2.tseeds,
                           bad := s.2.bad || decide (W ∈ s.2.gseeds ∨ W ∈ s.2.tseeds) })
      liftL (fLoop core M W 0 gp.params.L)

/-- The initial booked state. -/
def initB (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) : BState core :=
  (init core Prep₀, ⟨∅, ∅, false⟩)

variable {core} in
/-- The winning event on the final output and state. -/
def WinsB (z : (core.Y × HmsgInput core × Dig gp) × BState core) : Prop :=
  ITSRGRC.Wins (hmsgProblem core) z.2.1.Q z.1.1 z.1.2.1 z.1.2.2

instance (z : (core.Y × HmsgInput core × Dig gp) × BState core) : Decidable (WinsB z) := by
  unfold WinsB; infer_instance

/-! ### Dropping the book recovers the real handler -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem map_liftL_run {α : Type} (x : StateT (FState core) ProbComp α) (s : BState core) :
    Prod.map id BState.real <$> (liftL x).run s = Prod.map id FState.real <$> x.run s.1 := by
  rw [liftL_run, Functor.map_map]
  rfl

omit [Fintype core.Y] [Fintype core.W] in
theorem KB_proj_hash (t : (hashSpec core).Domain) (s : BState core) :
    Prod.map id BState.real <$> (KB core (.inl (.inr t))).run s =
      (KR core (.inl (.inr t))).run s.real := by
  have h := KF_proj_hash core t s.1
  simp only [KF] at h
  rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
  · rw [show KB core (.inl (.inr (.inl (.thash pk a xs)))) =
      liftL (roStep core (.inl (.thash pk a xs))) from rfl, map_liftL_run]
    exact h
  · rw [show KB core (.inl (.inr (.inl (.hmsg R pk r m)))) =
      liftL (roStep core (hIdx core R (pk, r, m))) from rfl, map_liftL_run]
    exact h
  · simp only [KB, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind, map_liftL_run]
    exact h

omit [Fintype core.Y] [Fintype core.W] in
theorem KB_proj (t : (advSpec core).Domain) (s : BState core) :
    Prod.map id BState.real <$> (KB core t).run s = (KR core t).run s.real := by
  rcases t with (n | t) | (⟨⟩ | M)
  · have h := KF_proj_unif core n s.1
    simp only [KF] at h
    simp only [KB, StateT.run_lift,map_bind, map_pure] at h ⊢
    exact h
  · exact KB_proj_hash core t s
  · have h := KF_proj_reset core s.1
    simp only [KF] at h
    rw [show KB core (.inr (.inl ())) = liftL (fReset core) from rfl, map_liftL_run]
    exact h
  · obtain ⟨⟨Prep, Q, c, flag⟩, bk⟩ := s
    simp only [KB, KR_run, BState.real, FState.real, innerR, QueryImpl.passthrough_add,
      QueryImpl.add_apply_inr, ITSRGRC.oracles, hmsgProblem_sampleSeed, liftM_run_StateT',StateT.run_bind, StateT.run_get, StateT.run_set,bind_assoc, pure_bind, simulateQ_bind, map_bind, liftM_self]
    rw [simulateQ_romImpl_liftM_run]
    simp only [bind_map_left]
    refine bind_congr fun W => ?_
    rw [map_liftL_run]
    simpa [realRun, FState.real] using fLoop_proj core M W gp.params.L 0 ⟨Prep, Q, c, flag⟩

open MeasureTheory in
omit [Fintype core.Y] [Fintype core.W] in
/-- **The advantage as a probability under the booked handler**, averaged over the initial
prepared list. -/
theorem advantage_eq_KB (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L) :
    ITSRGRC.advantage (runtime core) adv =
      ∑' Prep₀, Pr[= Prep₀ | $ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B] *
        Pr[WinsB | (simulateQ (KB core) (ext core adv Prep₀)).run (initB core Prep₀)] := by
  unfold ITSRGRC.advantage runtime
  rw [ProbCompRuntime.rom_evalDist, evalDist_apply _ MeasurableSet.of_discrete, experiment_eq]
  rw [simulateQ_bind, roSim.run'_liftM_bind, probEvent_bind_eq_tsum]
  refine tsum_congr fun Prep₀ => ?_
  congr 1
  rw [simulateQ_bind, StateT.run'_eq, simulateQ_run_simulateQ, StateT.run_bind,
    run_run_eq_map_flattenStateT]
  have hproj : Prod.map id BState.real <$> (simulateQ (KB core) (ext core adv Prep₀)).run
      (initB core Prep₀) = (simulateQ (KR core) (ext core adv Prep₀)).run ((Prep₀, []), ∅) :=
    map_run_simulateQ_eq_of_query_map_eq (KB core) (KR core) BState.real (KB_proj core)
      (ext core adv Prep₀) (initB core Prep₀)
  rw [← hproj]
  simp only [simulateQ_pure, StateT.run_pure,bind_pure_comp, Functor.map_map,
    probEvent_map]
  congr 1
  funext z
  simp only [WinsB, Set.mem_singleton_iff, Function.comp_apply]
  exact propext ⟨of_decide_eq_true, decide_eq_true⟩

end SphincsG.Proof.ITSR.Union
