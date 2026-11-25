import SphincsG.SW.Proof.Pure.Faithful.DeadGame
import SphincsG.SW.Proof.Pure.Replay

/-!
# The dead-session marker is invisible

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

`jointExperimentDSW` (fresh-seed joint game with the dead marker) and `jointExperimentWSW` have
the same output distribution under the lazy random-oracle runtime from any initial cache
(`jointD_eq_jointW`).

The two handlers agree step by step after projecting the marker away, except on a second move
of a dead session: the marked game answers `⊥` at once, the unmarked game grinds the pending
seed again. The invariant `DInv` says that on a dead session the pending seed's grind *replays*
to a miss from the current cache (it was ground to a miss once, and the cache only grows), so the
second grind returns `⊥` without changing the cache either. The invariant is established at the
miss by `grind_replay` and is monotone in the cache.

The lifting from steps to simulations is `evalDist_simulateQ_run_eq_of_step_inv`, a
distribution-level kernel lemma with a deterministic (projection) kernel and an invariant on the
richer game's states.
-/

open OracleComp OracleSpec SLHDSA ENNReal MeasureTheory

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof SphincsG.Proof.ITSR

/-! ### A deterministic kernel with an invariant, at the distribution level -/

/-- If two handlers agree per query, as programs, after projecting the second handler's state on
states satisfying an invariant preserved by the second handler, then so do their simulations
followed by any continuation. -/
theorem evalDist_simulateQ_run_eq_of_step_inv {κ : Type} {spec : OracleSpec κ} {σ₁ σ₂ : Type}
    (K₁ : QueryImpl spec (StateT σ₁ ProbComp)) (K₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (proj : σ₂ → σ₁) (Inv : σ₂ → Prop)
    (hstep : ∀ (t : spec.Domain) (d : σ₂), Inv d →
      (K₁ t).run (proj d) = (fun z => (z.1, proj z.2)) <$> (K₂ t).run d)
    (hinv : ∀ (t : spec.Domain) (d : σ₂), Inv d → ∀ z ∈ support ((K₂ t).run d), Inv z.2)
    {α β : Type} [MeasurableSpace β] (oa : OracleComp spec α) (k : α → σ₁ → ProbComp β) :
    ∀ (d : σ₂), Inv d →
      𝒟[(simulateQ K₁ oa).run (proj d) >>= fun p => k p.1 p.2] =
        𝒟[(simulateQ K₂ oa).run d >>= fun p => k p.1 (proj p.2)] := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro d _; simp
  | query_bind t oa ih =>
      intro d hd
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, bind_assoc]
      rw [hstep t d hd, bind_map_left]
      exact evalDist_bind_congr_of_support _ _ _ fun z hz => ih z.1 z.2 (hinv t d hd z hz)

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-! ### The two handlers under the random oracle -/

/-- The unmarked fresh-seed handler under the random-oracle handler. -/
noncomputable abbrev dKW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateSW gp core × (hashSpec core).QueryCache) ProbComp) :=
  QueryImpl.flattenStateT
    (composeStateT ((romSpec core).passthrough + jImplWSW core arg pk sk) (Hrom core))

/-- The marked fresh-seed handler under the random-oracle handler. -/
noncomputable abbrev dKD (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateDSW gp core × (hashSpec core).QueryCache) ProbComp) :=
  QueryImpl.flattenStateT
    (composeStateT ((romSpec core).passthrough + jImplDSW core arg pk sk) (Hrom core))

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem dKW_run (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : JStateSW gp core)
    (c : (hashSpec core).QueryCache) :
    (dKW core arg pk sk t).run (s, c) =
      (fun p : (_ × JStateSW gp core) × (hashSpec core).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (Hrom core)
          ((((romSpec core).passthrough + jImplWSW core arg pk sk) t).run s)).run c := rfl

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem dKD_run (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (d : JStateDSW gp core)
    (c : (hashSpec core).QueryCache) :
    (dKD core arg pk sk t).run (d, c) =
      (fun p : (_ × JStateDSW gp core) × (hashSpec core).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (Hrom core)
          ((((romSpec core).passthrough + jImplDSW core arg pk sk) t).run d)).run c := rfl

/-- Forget the marker. -/
def dProj (d : JStateDSW gp core × (hashSpec core).QueryCache) :
    JStateSW gp core × (hashSpec core).QueryCache := (d.1.1, d.2)

/-- **The invariant**: on a dead session the pending seed's grind replays to a miss from every
cache extending the current one. -/
def DInv (pk : PublicKeyCore core) (d : JStateDSW gp core × (hashSpec core).QueryCache) : Prop :=
  d.1.2 = true → ∃ msg W, d.1.1.hst.pending = some (msg, W) ∧
    ∀ c', d.2 ≤ c' →
      (simulateQ (Hrom core) (grind core pk (insts d.1.1.hst.prep) msg W)).run c' = pure (none, c')

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The invariant is monotone in the cache. -/
theorem DInv.mono {pk : PublicKeyCore core} {j : JStateDSW gp core}
    {c c' : (hashSpec core).QueryCache} (h : DInv core pk (j, c)) (hc : c ≤ c') :
    DInv core pk (j, c') := fun hd =>
  let ⟨msg, W, hp, hr⟩ := h hd
  ⟨msg, W, hp, fun c'' hc'' => hr c'' (hc.trans hc'')⟩

/-! ### Steps, as programs, where the marker is not read -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The pre-signing fold of `jImplDSW`'s `Boot` projects onto that of `jImplWSW`. -/
theorem dBootFold_run (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) (s : JStateSW gp core) (b : Bool) :
    Prod.map id Prod.fst <$>
      (Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => ({ s.1 with ht := s.1.ht ++ [(Is[i], σ)] }, s.2)
        pure σ : StateT (JStateDSW gp core) (OracleComp (romSpec core)) _)).run (s, b) =
      (Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ : StateT (JStateSW gp core) (OracleComp (romSpec core)) _)).run s :=
  Vector.ofFnM_run_map_eq_of_map_eq Prod.fst _ _ (fun i s => by
    simp [StateT.run_bind, StateT.run_lift, StateT.run_modify]) (s, b)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- Ambient queries. -/
theorem d_step_amb (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (t : (romSpec core).Domain)
    (s : JStateSW gp core) (b : Bool) :
    (((romSpec core).passthrough + jImplWSW core arg pk sk) (.inl t)).run s =
      (fun z => (z.1, z.2.1)) <$>
        (((romSpec core).passthrough + jImplDSW core arg pk sk) (.inl t)).run (s, b) := by
  simp [QueryImpl.passthrough_add]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- `Boot`. -/
theorem d_step_boot (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (s : JStateSW gp core) (b : Bool) :
    (((romSpec core).passthrough + jImplWSW core arg pk sk) (.inr (.inl ()))).run s =
      (fun z => (z.1, z.2.1)) <$>
        (((romSpec core).passthrough + jImplDSW core arg pk sk) (.inr (.inl ()))).run (s, b) := by
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplWSW, jImplWithSW, jImplDSW, StateT.run_bind,
    StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind, map_bind,
    map_pure]
  refine bind_congr fun Is => ?_
  rw [← dBootFold_run core sk Is s b, bind_map_left]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- `Sig₀`. -/
theorem d_step_sig0 (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte) (s : JStateSW gp core)
    (b : Bool) :
    (((romSpec core).passthrough + jImplWSW core arg pk sk) (.inr (.inr (.inl msg)))).run s =
      (fun z => (z.1, z.2.1)) <$>
        (((romSpec core).passthrough + jImplDSW core arg pk sk)
          (.inr (.inr (.inl msg)))).run (s, b) := by
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplWSW, jImplWithSW, jImplDSW, jSeedWSW, StateT.run_bind,
    StateT.run_get,
    pure_bind]
  rcases s.hst.pending with _ | ⟨m, W⟩
  · simp
  · simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- `Sig₁` on a live session. -/
theorem d_step_sig1_live (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (p₂ : ℕ × Pf) (s : JStateSW gp core) :
    (((romSpec core).passthrough + jImplWSW core arg pk sk) (.inr (.inr (.inr p₂)))).run s =
      (fun z => (z.1, z.2.1)) <$>
        (((romSpec core).passthrough + jImplDSW core arg pk sk)
          (.inr (.inr (.inr p₂)))).run (s, false) := by
  obtain ⟨ctr, π⟩ := p₂
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplWSW, jImplWithSW, jImplDSW,
    StateT.run_bind, StateT.run_get, pure_bind]
  rcases s.hst.pending with _ | ⟨msg, W⟩
  · simp
  · simp only
    split_ifs
    · exact False.elim ‹False›
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
      refine bind_congr fun hit => ?_
      rcases hit with _ | ⟨_, i, R, digest⟩
      · simp
      · simp
    · simp
    · simp

/-! ### The step on a dead session, under the random oracle -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- `Sig₁` on a dead session: the unmarked game replays the miss. -/
theorem d_step_sig1_dead (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (p₂ : ℕ × Pf) (s : JStateSW gp core)
    (c : (hashSpec core).QueryCache) (hd : DInv core pk ((s, true), c)) :
    (dKW core arg pk sk (.inr (.inr (.inr p₂)))).run (s, c) =
      (fun z => (z.1, dProj core z.2)) <$> (dKD core arg pk sk (.inr (.inr (.inr p₂)))).run ((s, true), c) := by
  obtain ⟨msg, W, hp, hr⟩ := hd rfl
  obtain ⟨ctr, π⟩ := p₂
  rw [dKW_run, dKD_run]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplWSW, jImplWithSW, jImplDSW, StateT.run_bind,
    StateT.run_get, pure_bind]
  simp only at hp hr
  rw [hp]
  simp only [↓reduceIte]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
      simulateQ_bind, simulateQ_pure]
    rw [hr c le_rfl]
    simp [dProj]
  · simp [dProj]
  · simp [dProj]

/-! ### The kernel step and the invariant -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Every step commutes with forgetting the marker, on states satisfying the invariant. -/
theorem d_step (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (d : JStateDSW gp core × (hashSpec core).QueryCache) (hd : DInv core pk d) :
    (dKW core arg pk sk t).run (dProj core d) =
      (fun z => (z.1, dProj core z.2)) <$> (dKD core arg pk sk t).run d := by
  obtain ⟨⟨s, b⟩, c⟩ := d
  have hoc : ∀ (h : (((romSpec core).passthrough + jImplWSW core arg pk sk) t).run s =
      (fun z => (z.1, z.2.1)) <$>
        (((romSpec core).passthrough + jImplDSW core arg pk sk) t).run (s, b)),
      (dKW core arg pk sk t).run (dProj core ((s, b), c)) =
        (fun z => (z.1, dProj core z.2)) <$> (dKD core arg pk sk t).run ((s, b), c) := by
    intro h
    simp only [dProj, dKW_run, dKD_run, h, simulateQ_map, StateT.run_map, Functor.map_map]
  rcases t with t | ⟨⟩ | msg | p₂
  · exact hoc (d_step_amb core arg pk sk t s b)
  · exact hoc (d_step_boot core arg pk sk s b)
  · exact hoc (d_step_sig0 core arg pk sk msg s b)
  · rcases b with _ | _
    · exact hoc (d_step_sig1_live core arg pk sk p₂ s)
    · exact d_step_sig1_dead core arg pk sk p₂ s c hd

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The invariant is preserved by every step of the marked handler. -/
theorem dKD_preservesInv (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (d : JStateDSW gp core × (hashSpec core).QueryCache) (hd : DInv core pk d) :
    ∀ z ∈ support ((dKD core arg pk sk t).run d), DInv core pk z.2 := by
  obtain ⟨⟨s, b⟩, c⟩ := d
  intro z hz
  rw [dKD_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hle : c ≤ w.2 := cache_le_of_mem core hw
  rcases t with t | ⟨⟩ | msg | p₂
  · -- ambient: the joint state is untouched
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure] at hw
    obtain ⟨⟨u, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    simp only [mem_support_pure_iff] at hw
    subst hw
    exact DInv.mono core hd hle
  · -- boot: the marker is cleared
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplDSW] at hw
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
      pure_bind, simulateQ_bind, simulateQ_pure] at hw
    obtain ⟨⟨Is, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    obtain ⟨⟨⟨σs, s₂⟩, c₂⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    simp only [mem_support_pure_iff] at hw
    subst hw
    intro h; simp at h
  · -- first move
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplDSW] at hw
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
    rcases hp : s.hst.pending with _ | ⟨m, W⟩
    · -- no pending session: the marker was already clear
      have hb : b = false := by
        rcases b with _ | _
        · rfl
        · obtain ⟨_, _, hp', -⟩ := hd rfl
          simp only at hp'
          rw [hp] at hp'
          simp at hp'
      subst hb
      simp only [hp, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_get,
        StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure] at hw
      obtain ⟨⟨Opt, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
      obtain ⟨⟨W, c₂⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
      simp only [mem_support_pure_iff] at hw
      subst hw
      intro h; simp at h
    · simp only [hp, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at hw
      subst hw
      exact hd
  · -- second move
    obtain ⟨ctr, π⟩ := p₂
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplDSW] at hw
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
    rcases hp : s.hst.pending with _ | ⟨msg, W⟩
    · simp only [hp, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at hw
      subst hw
      exact hd
    · by_cases hL : ctr < gp.params.L
      · by_cases hV : arg.verify ⟨W, msg, pk, insts s.hst.prep, ctr⟩ π
        · rcases b with _ | _
          · -- live: grind
            simp only [hp, hL, hV, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_lift, bind_assoc, pure_bind, simulateQ_bind] at hw
            obtain ⟨⟨hit, c₁⟩, hgr, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
            rcases hit with _ | ⟨_, i, R, digest⟩
            · -- a miss: the session becomes dead, the grind replays
              simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                simulateQ_pure, mem_support_pure_iff] at hw
              subst hw
              intro _
              exact ⟨msg, W, hp, fun c'' hc'' => grind_replay hgr hc''⟩
            · -- a hit: the marker is cleared
              simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
                bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure] at hw
              obtain ⟨⟨I', c₂⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
              obtain ⟨⟨σF, c₃⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
              obtain ⟨⟨σHT, c₄⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
              simp only [mem_support_pure_iff] at hw
              subst hw
              intro h; simp at h
          · -- dead: nothing happens
            simp only [hp, hL, hV, ↓reduceIte, StateT.run_pure, simulateQ_pure,
              mem_support_pure_iff] at hw
            subst hw
            exact hd
        · simp only [hp, hL, hV, ite_true, ite_false, Bool.false_eq_true, StateT.run_pure,
            simulateQ_pure, mem_support_pure_iff] at hw
          subst hw
          exact hd
      · simp only [hp, hL, ite_false, StateT.run_pure, simulateQ_pure,
          mem_support_pure_iff] at hw
        subst hw
        exact hd

/-! ### The two joint games agree -/

/-- **The dead marker is invisible**: the marked and the unmarked fresh-seed joint games have
the same output distribution under the lazy random-oracle runtime from any initial cache
`cini`. -/
theorem jointD_eq_jointW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (cini : (hashSpec core).QueryCache) :
    (romRuntime core cini).evalDist (jointExperimentDSW core arg adv) =
      (romRuntime core cini).evalDist (jointExperimentWSW core arg adv) := by
  unfold romRuntime
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  unfold jointExperimentDSW jointExperimentWSW jointExperimentWithSW
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine evalDist_bind_congr _ _ _ fun pc => ?_
  obtain ⟨⟨pk, sk⟩, c⟩ := pc
  simp only [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, bind_map_left]
  have h := evalDist_simulateQ_run_eq_of_step_inv (dKW core arg pk sk) (dKD core arg pk sk)
    (dProj core) (DInv core pk) (d_step core arg pk sk) (dKD_preservesInv core arg pk sk)
    (withBootPure core arg adv pk)
    (fun out sc => (simulateQ (Hrom core) (do
        let digest ← PublicHash.hmsg core out.2.randomness pk.pkSeed pk.pkRoot out.1
        let parts := splitDigest gp.params.toParams digest
        let v ← forsHtVerify core pk parts.forsInstance parts.md out.2.fors out.2.hypertree
        return winBitsSW core pk sc.1 out.1 out.2 digest v)).run' sc.2)
    ((jInitSW core, false), c) (fun h => absurd h Bool.false_ne_true)
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, dProj] at h
  exact h.symm

end SphincsG.SW.Proof
