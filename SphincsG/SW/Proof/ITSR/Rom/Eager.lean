import SphincsG.SW.Statements.Assumptions.ItsrGrcsHmsg
import SphincsG.HW.Proof.ITSR.Rom.Game
import SphincsG.SW.Proof.Pure.Replay
import SphincsG.SW.Proof.Pure.Faithful.Dead
import SphincsG.SW.Proof.Pure.Faithful.Itsr

/-!
# The eager ITSR-GRCS game

In ITSR-GRCS the seed `W` is revealed by `Start` and the grinding happens at `Finish`. Under the
lazy random oracle the grind at `Finish` is a *replay* of whatever the adversary already queried
on `W`, so the game has the same output distribution as the **eager** game `eagerExperiment` in
which `Start` grinds (hash-only, `SW.grind`) right away and stores the first hit in the session,
and `Finish` only samples the replacement instance, refills the slot and records the hit.

The proof goes through the intermediate game `deadOracles` = ITSR-GRCS with a *dead* hash-only
grind inserted into `Start`: the dead grind is invisible under the lazy random oracle
(`evalDist_run'_dead_prefix`, lifted per step by `evalDist_simulateQ_run'_eq_of_step`), and
storing its result and replaying it at `Finish` is a program-level projection with the replay
invariant `EInv` (`evalDist_simulateQ_run_eq_of_step_inv`, as for the dead-marker joint game).
-/

open OracleComp OracleSpec SLHDSA ENNReal MeasureTheory

namespace SphincsG.SW.Proof.ITSR

open SphincsG SphincsG.SW SphincsG.SW.Proof SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Types -/

/-- The prepared list (`Inst`, `Dig` are the hardware proof's). -/
abbrev Prep (gp : ValidatedParams) := ITSRGRC.Prepared (Inst gp) gp.params.B

/-- The transcript. -/
abbrev Trans (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp)

/-- A first hit found by the hash-only grind: counter, slot, randomizer, digest. -/
abbrev EHit (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  ℕ × Fin gp.params.B × core.Y × Dig gp

/-- The open session of the eager game: message, seed, and the stored first hit. -/
abbrev ESession (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] := Option (HmsgInput core × core.W × Option (EHit gp core))

/-- The state of the eager game. -/
abbrev EState (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  Prep gp × Trans gp core × ESession gp core

/-- The state of the ITSR-GRCS game. -/
abbrev LState (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  ITSRGRCS.State core.W core.Y (HmsgInput core) (Dig gp) (Inst gp) gp.params.B

/-- The game oracles' specification. -/
abbrev gameSpec (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] :=
  ITSRGRCS.oracleSpec core.W core.Y (HmsgInput core) (Dig gp) (Inst gp) gp.params.B

/-- The adversary's oracle specification. -/
abbrev advSpec (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] := romSpec core + gameSpec gp core

/-- The public key of a hash input. -/
def pkOf (M : HmsgInput core) : PublicKeyCore core := ⟨M.1, M.2.1⟩

/-- The hash-only grind of a session: the scheme's `grind`. -/
noncomputable def eagerGrind (P : Prep gp) (M : HmsgInput core) (W : core.W) :
    OracleComp (romSpec core) (Option (EHit gp core)) :=
  grind core (pkOf core M) P M.2.2 W

/-! ### The three handlers -/

/-- The ITSR-GRCS oracles. -/
noncomputable abbrev lazyOracles :
    QueryImpl (gameSpec gp core) (StateT (LState gp core) (OracleComp (romSpec core))) :=
  ITSRGRCS.oracles (hmsgProblem core) gp.params.B gp.params.L

/-- ITSR-GRCS with a dead hash-only grind in `Start`. -/
noncomputable def deadOracles :
    QueryImpl (gameSpec gp core) (StateT (LState gp core) (OracleComp (romSpec core)))
  | .inl () => lazyOracles core (.inl ())
  | .inr (.inl M) => do
      let (Prep, _, open?) ← get
      match open? with
      | some _ => return none
      | none => do
          let w ← ($ᵗ core.W : OracleComp (romSpec core) _)
          let _ ← eagerGrind core Prep M w
          modify fun s => (s.1, s.2.1, some (M, w))
          return some w
  | .inr (.inr ()) => lazyOracles core (.inr (.inr ()))

/-- The eager oracles: `Start` grinds and stores the first hit, `Finish` commits it. -/
noncomputable def eagerOracles :
    QueryImpl (gameSpec gp core) (StateT (EState gp core) (OracleComp (romSpec core)))
  | .inl () => do
      let Prep ← ITSRGRC.samplePrepared (spec := romSpec core) (Inst := Inst gp) gp.params.B
      modify fun s => (Prep, s.2.1, (none : ESession gp core))
      return Prep
  | .inr (.inl M) => do
      let (Prep, _, open?) ← get
      match open? with
      | some _ => return none
      | none => do
          let w ← ($ᵗ core.W : OracleComp (romSpec core) _)
          let hit? ← eagerGrind core Prep M w
          modify fun s => (s.1, s.2.1, some (M, w, hit?))
          return some w
  | .inr (.inr ()) => do
      let (Prep, Q, open?) ← get
      match open? with
      | none => return none
      | some (M, _, hit?) =>
          match hit? with
          | none => do
              set (Prep, Q, (none : ESession gp core))
              return none
          | some (_, i, R, y) => do
              let I' ← ($ᵗ Inst gp : OracleComp (romSpec core) _)
              set (Prep.set i I', Q ++ [(R, M, y)], (none : ESession gp core))
              return some (R, y, i, I')

/-- The eager experiment. -/
noncomputable def eagerExperiment
    (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L) :
    OracleComp (romSpec core) Bool := do
  let Prep₀ ← ITSRGRC.samplePrepared (spec := romSpec core) (Inst := Inst gp) gp.params.B
  let ((R, M), (_, Q, _)) ←
    (simulateQ ((romSpec core).passthrough + eagerOracles core) (adv.main Prep₀)).run
      (Prep₀, [], (none : ESession gp core))
  let y ← (hmsgProblem core).hash R M
  return decide (ITSRGRC.Wins (hmsgProblem core) Q R M y)

/-! ### The dead grind is invisible -/

/-- One step of the lazy and the dead handlers agree in distribution, for every continuation. -/
theorem dead_step (t : (advSpec gp core).Domain) (s : LState gp core) {β : Type}
    [MeasurableSpace β] (cont : (advSpec gp core).Range t → LState gp core → OracleComp (romSpec core) β)
    (c : (hashSpec core).QueryCache) :
    𝒟[(simulateQ (Hrom core)
        ((((romSpec core).passthrough + deadOracles core) t).run s >>= fun p => cont p.1 p.2)).run' c] =
      𝒟[(simulateQ (Hrom core)
        ((((romSpec core).passthrough + lazyOracles core) t).run s >>= fun p => cont p.1 p.2)).run' c] := by
  rcases t with t | ⟨⟩ | M | ⟨⟩
  · rfl
  · rfl
  · obtain ⟨P, Q, open?⟩ := s
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, deadOracles, lazyOracles,
      ITSRGRCS.oracles, hmsgProblem_sampleSeed, StateT.run_bind, StateT.run_get, pure_bind]
    rcases open? with _ | ⟨M', w⟩
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, liftM_run_StateT',
        liftM_self, bind_assoc, pure_bind]
      refine evalDist_run'_bind_congr (Hrom core) _ _ _ (fun w c => ?_) c
      exact evalDist_run'_dead_prefix (hashSpec := hashSpec core) _ _ c
    · rfl
  · rfl

/-- The lazy and the dead games agree. -/
theorem dead_sim {α : Type} (oa : OracleComp (advSpec gp core) α) (s : LState gp core) {β : Type}
    [MeasurableSpace β] (k : α → LState gp core → OracleComp (romSpec core) β)
    (c : (hashSpec core).QueryCache) :
    𝒟[(simulateQ (Hrom core)
        ((simulateQ ((romSpec core).passthrough + deadOracles core) oa).run s >>= fun p => k p.1 p.2)).run' c] =
      𝒟[(simulateQ (Hrom core)
        ((simulateQ ((romSpec core).passthrough + lazyOracles core) oa).run s >>= fun p => k p.1 p.2)).run' c] :=
  evalDist_simulateQ_run'_eq_of_step (hashSpec := hashSpec core) _ _ id
    (fun t s cont c => dead_step core t s cont c) oa s k c

/-! ### Storing the dead grind's result -/

/-- The dead handler under the random oracle. -/
noncomputable abbrev dK :
    QueryImpl (advSpec gp core) (StateT (LState gp core × (hashSpec core).QueryCache) ProbComp) :=
  QueryImpl.flattenStateT
    (composeStateT ((romSpec core).passthrough + deadOracles core) (Hrom core))

/-- The eager handler under the random oracle. -/
noncomputable abbrev eK :
    QueryImpl (advSpec gp core) (StateT (EState gp core × (hashSpec core).QueryCache) ProbComp) :=
  QueryImpl.flattenStateT
    (composeStateT ((romSpec core).passthrough + eagerOracles core) (Hrom core))

theorem dK_run (t : (advSpec gp core).Domain) (s : LState gp core) (c : (hashSpec core).QueryCache) :
    (dK core t).run (s, c) =
      (fun p : (_ × LState gp core) × (hashSpec core).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (Hrom core) ((((romSpec core).passthrough + deadOracles core) t).run s)).run c :=
  rfl

theorem eK_run (t : (advSpec gp core).Domain) (e : EState gp core) (c : (hashSpec core).QueryCache) :
    (eK core t).run (e, c) =
      (fun p : (_ × EState gp core) × (hashSpec core).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (Hrom core) ((((romSpec core).passthrough + eagerOracles core) t).run e)).run c :=
  rfl

/-- Forget the stored hit. -/
def eProj (e : EState gp core × (hashSpec core).QueryCache) :
    LState gp core × (hashSpec core).QueryCache :=
  ((e.1.1, e.1.2.1, e.1.2.2.map fun x => (x.1, x.2.1)), e.2)

/-- **The replay invariant**: the stored hit of the open session is what the hash-only grind
returns from every cache extending the current one, without changing it. -/
def EInv (e : EState gp core × (hashSpec core).QueryCache) : Prop :=
  ∀ M w hit?, e.1.2.2 = some (M, w, hit?) → ∀ c', e.2 ≤ c' →
    (simulateQ (Hrom core) (eagerGrind core e.1.1 M w)).run c' = pure (hit?, c')

theorem EInv.mono {e : EState gp core} {c c' : (hashSpec core).QueryCache}
    (h : EInv core (e, c)) (hc : c ≤ c') : EInv core (e, c') :=
  fun M w hit? hs c'' hc'' => h M w hit? hs c'' (hc.trans hc'')

/-- Ambient queries. -/
theorem e_step_amb (t : (romSpec core).Domain) (e : EState gp core) (c : (hashSpec core).QueryCache) :
    (dK core (.inl t)).run (eProj core (e, c)) =
      (fun z => (z.1, eProj core z.2)) <$> (eK core (.inl t)).run (e, c) := by
  rw [dK_run, eK_run]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
    QueryImpl.id'_apply, liftM_run_StateT', simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, map_bind, map_pure, eProj]

/-- `Reset`. -/
theorem e_step_reset (e : EState gp core) (c : (hashSpec core).QueryCache) :
    (dK core (.inr (.inl ()))).run (eProj core (e, c)) =
      (fun z => (z.1, eProj core z.2)) <$> (eK core (.inr (.inl ()))).run (e, c) := by
  obtain ⟨P, Q, open?⟩ := e
  rw [dK_run, eK_run]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, deadOracles, lazyOracles,
    ITSRGRCS.oracles, eagerOracles, ITSRGRC.samplePrepared, StateT.run_bind, StateT.run_modify,
    StateT.run_pure, liftM_run_StateT', liftM_self, bind_assoc, pure_bind, simulateQ_bind,
    simulateQ_pure, map_bind, map_pure, eProj]
  rfl

/-- `Start`. -/
theorem e_step_start (M : HmsgInput core) (e : EState gp core) (c : (hashSpec core).QueryCache) :
    (dK core (.inr (.inr (.inl M)))).run (eProj core (e, c)) =
      (fun z => (z.1, eProj core z.2)) <$> (eK core (.inr (.inr (.inl M)))).run (e, c) := by
  obtain ⟨P, Q, open?⟩ := e
  rw [dK_run, eK_run]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, deadOracles, eagerOracles,
    StateT.run_bind, StateT.run_get, pure_bind, eProj]
  rcases open? with _ | ⟨M', w, hit?⟩
  · simp only [Option.map_none, StateT.run_bind, StateT.run_modify, StateT.run_pure,
      liftM_run_StateT', liftM_self, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure,
      map_bind, map_pure, Option.map_some]
  · simp only [Option.map_some, StateT.run_pure, simulateQ_pure, map_pure]

/-- `Finish`: the lazy grind replays the stored hit. -/
theorem e_step_finish (e : EState gp core) (c : (hashSpec core).QueryCache) (he : EInv core (e, c)) :
    (dK core (.inr (.inr (.inr ())))).run (eProj core (e, c)) =
      (fun z => (z.1, eProj core z.2)) <$> (eK core (.inr (.inr (.inr ())))).run (e, c) := by
  obtain ⟨P, Q, open?⟩ := e
  rw [dK_run, eK_run]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, deadOracles, lazyOracles,
    ITSRGRCS.oracles, eagerOracles, StateT.run_bind, StateT.run_get, pure_bind, eProj]
  rcases open? with _ | ⟨M, w, hit?⟩
  · simp only [Option.map_none, StateT.run_pure, simulateQ_pure, map_pure]
  · simp only [Option.map_some]
    have hr := he M w hit? rfl c le_rfl
    simp only [eagerGrind, grind] at hr
    obtain ⟨pks, root, msg⟩ := M
    have hM := fi_grindLoop_run_eq core (pkOf core (pks, root, msg)) P msg w Q 0 gp.params.L
    simp only [pkOf] at hM hr
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, liftM_run_StateT', liftM_self,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
    rw [hM]
    simp only [StateT.run_bind, bind_assoc,
      simulateQ_bind]
    rw [hr, pure_bind]
    rcases hit? with _ | ⟨ctr, i, R, y⟩
    · simp
    · simp only [liftM_run_StateT', liftM_self, bind_assoc, pure_bind, simulateQ_bind,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
      rw [OracleSpec.simulateQ_romImpl_liftM_run]
      simp

/-- Every step commutes with forgetting the stored hit, on states satisfying the invariant. -/
theorem e_step (t : (advSpec gp core).Domain) (d : EState gp core × (hashSpec core).QueryCache)
    (hd : EInv core d) :
    (dK core t).run (eProj core d) = (fun z => (z.1, eProj core z.2)) <$> (eK core t).run d := by
  obtain ⟨e, c⟩ := d
  rcases t with t | ⟨⟩ | M | ⟨⟩
  · exact e_step_amb core t e c
  · exact e_step_reset core e c
  · exact e_step_start core M e c
  · exact e_step_finish core e c hd

/-- The invariant is preserved by every step of the eager handler. -/
theorem eK_preservesInv (t : (advSpec gp core).Domain)
    (d : EState gp core × (hashSpec core).QueryCache) (hd : EInv core d) :
    ∀ z ∈ support ((eK core t).run d), EInv core z.2 := by
  obtain ⟨⟨P, Q, open?⟩, c⟩ := d
  intro z hz
  rw [eK_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hle : c ≤ w.2 := cache_le_of_mem core hw
  rcases t with t | ⟨⟩ | M | ⟨⟩
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure] at hw
    obtain ⟨⟨u, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    simp only [mem_support_pure_iff] at hw
    subst hw
    exact EInv.mono core hd hle
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, eagerOracles,
      ITSRGRC.samplePrepared, StateT.run_bind, StateT.run_modify, StateT.run_pure,
      liftM_run_StateT', liftM_self, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure] at hw
    obtain ⟨⟨P', c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    simp only [mem_support_pure_iff] at hw
    subst hw
    intro M w' hit? h
    simp at h
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, eagerOracles, StateT.run_bind,
      StateT.run_get, pure_bind] at hw
    rcases open? with _ | ⟨M', w', hit?⟩
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, liftM_run_StateT',
        liftM_self, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure] at hw
      obtain ⟨⟨W, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
      obtain ⟨⟨hit, c₂⟩, hgr, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
      simp only [mem_support_pure_iff] at hw
      subst hw
      intro M₁ w₁ hit₁ h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      intro c' hc'
      simp only [eagerGrind, grind]
      exact grind_replay hgr hc'
    · simp only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at hw
      subst hw
      exact hd
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, eagerOracles, StateT.run_bind,
      StateT.run_get, pure_bind] at hw
    rcases open? with _ | ⟨M', w', hit?⟩
    · simp only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at hw
      subst hw
      exact hd
    · rcases hit? with _ | ⟨ctr, i, R, y⟩
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure,
          mem_support_pure_iff] at hw
        subst hw
        intro M w hit? h; simp at h
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, liftM_run_StateT', liftM_self,
          bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure] at hw
        obtain ⟨⟨I', c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
        simp only [mem_support_pure_iff] at hw
        subst hw
        intro M w hit? h; simp at h

/-! ### The eager game has the ITSR-GRCS distribution -/

/-- The common tail: hash the output and decide the win. -/
noncomputable def tailE (out : core.Y × HmsgInput core)
    (p : LState gp core × (hashSpec core).QueryCache) : ProbComp Bool :=
  (simulateQ (Hrom core) (do
    let y ← (hmsgProblem core).hash out.1 out.2
    return decide (ITSRGRC.Wins (hmsgProblem core) p.1.2.1 out.1 out.2 y))).run' p.2

/-- **The eager game is the ITSR-GRCS game.** -/
theorem experiment_eq_eager (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L) :
    (runtime core).evalDist (ITSRGRCS.experiment adv) =
      (runtime core).evalDist (eagerExperiment core adv) := by
  unfold runtime
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  unfold ITSRGRCS.experiment eagerExperiment
  simp only [ITSRGRC.samplePrepared, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  refine evalDist_bind_congr _ _ _ fun Prep₀ => ?_
  -- the lazy game is the dead game
  have hdead := dead_sim core (adv.main Prep₀) (Prep₀, [], (none : ITSRGRCS.Session core.W (HmsgInput core)))
    (fun out s => (do
      let y ← (hmsgProblem core).hash out.1 out.2
      return decide (ITSRGRC.Wins (hmsgProblem core) s.2.1 out.1 out.2 y) :
        OracleComp (romSpec core) Bool)) ∅
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind] at hdead
  refine Eq.trans ?_ (Eq.trans hdead.symm ?_)
  · rfl
  -- the dead game is the eager game
  simp only [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, bind_map_left]
  have h := evalDist_simulateQ_run_eq_of_step_inv (dK core) (eK core) (eProj core) (EInv core)
    (e_step core) (eK_preservesInv core) (adv.main Prep₀) (tailE core)
    ((Prep₀, [], (none : ESession gp core)), ∅) (fun M w hit? h => by simp at h)
  simp only [tailE, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, eProj] at h
  exact h

end SphincsG.SW.Proof.ITSR
