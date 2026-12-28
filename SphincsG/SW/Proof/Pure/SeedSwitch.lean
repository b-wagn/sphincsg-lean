import SphincsG.HW.Proof.SeedSwitch
import SphincsG.SW.Proof.Pure.Common
import SphincsG.SW.Proof.Pure.QueryBounds.Reductions

/-!
# The seed switch (software-assisted): random function versus fresh seeds

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

Port of the hardware-only `SphincsG.HW.Proof.SeedSwitch` to the three-oracle protocol. After the
PRF hop the grind seed is `W := f(Opt, m)` for a lazily sampled random function `f`
(`jointExperimentSW`); the reductions use a fresh uniform seed per first move
(`jointExperimentWSW`). The seed is drawn at the **first move** `Sig₀` and only there: `Boot` and
`Sig₁` never touch the table. The two worlds coincide unless a `Sig₀` query samples an `Opt` whose
pair `(Opt, m)` is already in the table, so with `q_S` first moves the switch costs at most
`C(q_S, 2) / |𝒪|`.

The proof is VCVio's ε-perturbed identical-until-bad bound for `simulateQ`
(`measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad`) with no bad flag
and a state-dependent per-step slack `|table| / |𝒪|`, folded by
`expectedQuerySlack_expected_resource_le` (the table grows by at most one key per `Sig₀`). The
generic facts (`flag`, `evalDistEq_of_eq`,
`randomOracle_run_support_f`, `encard_cacheQuery_le`, `collProb`) are reused from the hardware-only
file; everything mentioning the joint state is re-proved for `JStateSW`.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.HW
open OracleComp.ProgramLogic.Relational

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-! ### The two handlers under the random-oracle handler -/

/-- The table-world joint handler under the random-oracle handler, flattened onto the joint
state paired with the hash cache. -/
noncomputable abbrev ssKF (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateSW gp core × (hashSpec core).QueryCache) ProbComp) :=
  QueryImpl.flattenStateT
    (composeStateT ((romSpec core).passthrough + jImplSW core arg pk sk) (Hrom core))

/-- The fresh-seed joint handler under the random-oracle handler, flattened. -/
noncomputable abbrev ssK (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateSW gp core × (hashSpec core).QueryCache) ProbComp) :=
  QueryImpl.flattenStateT
    (composeStateT ((romSpec core).passthrough + jImplWSW core arg pk sk) (Hrom core))

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem ssKF_run (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : JStateSW gp core)
    (c : (hashSpec core).QueryCache) :
    (ssKF core arg pk sk t).run (s, c) =
      (fun p : (_ × JStateSW gp core) × (hashSpec core).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (Hrom core)
          ((((romSpec core).passthrough + jImplSW core arg pk sk) t).run s)).run c := rfl

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem ssK_run (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : JStateSW gp core)
    (c : (hashSpec core).QueryCache) :
    (ssK core arg pk sk t).run (s, c) =
      (fun p : (_ × JStateSW gp core) × (hashSpec core).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (Hrom core)
          ((((romSpec core).passthrough + jImplWSW core arg pk sk) t).run s)).run c := rfl

/-- The number of used keys of the seed table, as a resource. -/
noncomputable def ssTableSize (s : JStateSW gp core × (hashSpec core).QueryCache) : ℝ≥0∞ :=
  ((Set.encard {k | s.1.f k ≠ none} : ℕ∞) : ℝ≥0∞)

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Queries other than `Sig₀` are handled identically in both worlds. -/
theorem ssKF_eq_ssK_of_not_sig0
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (ht : ¬ IsSig0QSW core (Pf := Pf) t)
    (s : JStateSW gp core × (hashSpec core).QueryCache) :
    (ssKF core arg pk sk t).run s = (ssK core arg pk sk t).run s := by
  rcases t with t | ⟨⟩ | msg | p₂
  · rfl
  · rfl
  · exact absurd rfl ht
  · rfl

/-! ### The seed step -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The table of the fresh-seed world grows by at most one key per first move. -/
theorem ssSeedUpd_encard_le (s : JStateSW gp core) (Opt : core.Opt) (msg : List Byte)
    (W : core.W) :
    Set.encard {k | (seedUpdSW core s Opt msg W).f k ≠ none} ≤
      Set.encard {k | s.f k ≠ none} + 1 := by
  unfold seedUpdSW
  split
  · exact le_self_add
  · exact encard_cacheQuery_le core s.f _ W

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The first move of the table world: the table is unchanged or extended at `(Opt, m)`. -/
theorem ssJImpl_sig0_f (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JStateSW gp core) (c : (hashSpec core).QueryCache)
    (z : Option (core.W × HwStateSW gp core) × JStateSW gp core)
    (c' : (hashSpec core).QueryCache)
    (hz : (z, c') ∈ support ((simulateQ (Hrom core)
      ((jImplSW core arg pk sk (.inr (.inl msg))).run s)).run c)) :
    z.2.f = s.f ∨ ∃ Opt W, z.2.f = s.f.cacheQuery (Opt, msg) W := by
  simp only [jImplSW, jImplWithSW, StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hp : s.hst.pending with _ | ⟨m, W₀⟩
  · simp only [hp, jSeedSW, StateT.run_lift, StateT.run_mk, StateT.run_modify, StateT.run_get,
      StateT.run_pure, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure,
      OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left] at hz
    obtain ⟨Opt, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    obtain ⟨⟨W, f'⟩, hf, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    have hf' := randomOracle_run_support_f core hf
    simp only [mem_support_pure_iff, Prod.mk.injEq] at hz
    obtain ⟨rfl, -⟩ := hz
    rcases hf' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨Opt, W, h⟩
  · simp only [hp, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hz
    obtain ⟨rfl, -⟩ := hz
    exact Or.inl rfl

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The pre-signing fold of `Boot` never touches the table. -/
theorem ssBootFold_f (sk : SecretKeyCore core) :
    ∀ {n : ℕ} (Isf : Fin n → ForsInstance gp.params.toParams) (s : JStateSW gp core)
      (c : (hashSpec core).QueryCache)
      (z : (Vector (GeneralHypertree.Signature gp.slh core) n × JStateSW gp core) ×
        (hashSpec core).QueryCache),
      z ∈ support ((simulateQ (Hrom core) ((Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk (Isf i))
        modify fun s => { s with ht := s.ht ++ [(Isf i, σ)] }
        pure σ : StateT (JStateSW gp core) (OracleComp (romSpec core)) _)).run s)).run c) →
      z.1.2.f = s.f
  | 0, Isf, s, c, z, hz => by
      simp only [Vector.ofFnM_zero, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at hz
      subst hz
      rfl
  | n + 1, Isf, s, c, z, hz => by
      rw [Vector.ofFnM_succ'] at hz
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
        pure_bind, simulateQ_bind, simulateQ_pure] at hz
      obtain ⟨⟨σ, c₁⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      obtain ⟨⟨⟨σs, s₂⟩, c₂⟩, hrec, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have h₁ := ssBootFold_f sk (fun i => Isf i.succ) _ c₁ _ hrec
      simp only [mem_support_pure_iff] at hz
      subst hz
      exact h₁

/-! ### Resource bookkeeping -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The first move grows the table by at most one key. -/
theorem ssTableSize_sig0_le (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JStateSW gp core × (hashSpec core).QueryCache)
    (z : Option (core.W × HwStateSW gp core) × JStateSW gp core × (hashSpec core).QueryCache)
    (hz : z ∈ support ((ssKF core arg pk sk (.inr (.inr (.inl msg)))).run s)) :
    ssTableSize core z.2 ≤ ssTableSize core s + 1 := by
  obtain ⟨s, c⟩ := s
  rw [ssKF_run, support_map] at hz
  obtain ⟨⟨w, c'⟩, hw, rfl⟩ := hz
  have hf := ssJImpl_sig0_f core arg pk sk msg s c w c' (by
    simpa only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr] using hw)
  unfold ssTableSize
  simp only
  rw [← ENat.toENNReal_one, ← ENat.toENNReal_add]
  refine ENat.toENNReal_le.mpr ?_
  rcases hf with h | ⟨Opt, W, h⟩
  · rw [h]; exact le_self_add
  · rw [h]; exact encard_cacheQuery_le core s.f _ W

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Queries other than `Sig₀` leave the table unchanged. -/
theorem ssTableSize_free_eq (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (ht : ¬ IsSig0QSW core (Pf := Pf) t)
    (s : JStateSW gp core × (hashSpec core).QueryCache)
    (z : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Range t × JStateSW gp core ×
      (hashSpec core).QueryCache)
    (hz : z ∈ support ((ssKF core arg pk sk t).run s)) : ssTableSize core z.2 = ssTableSize core s := by
  obtain ⟨s, c⟩ := s
  rw [ssKF_run, support_map] at hz
  obtain ⟨⟨w, c'⟩, hw, rfl⟩ := hz
  rcases t with t | ⟨⟩ | msg | p₂
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT', liftM_self, simulateQ_bind,
      simulateQ_pure, StateT.run_bind, StateT.run_pure] at hw
    obtain ⟨⟨x, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    simp only [mem_support_pure_iff, Prod.mk.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    rfl
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplSW, jImplWithSW] at hw
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
      pure_bind, simulateQ_bind, simulateQ_pure] at hw
    obtain ⟨⟨Is, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    obtain ⟨⟨⟨σs, s₂⟩, c₂⟩, hfold, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    have h₁ : s₂.f = s.f := ssBootFold_f core sk (fun i => Is[i]) s c₁ _ hfold
    simp only [mem_support_pure_iff, Prod.mk.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    simp [ssTableSize, h₁]
  · exact absurd rfl ht
  · obtain ⟨ctr, π⟩ := p₂
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplSW, jImplWithSW] at hw
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
    rcases hp : s.hst.pending with _ | ⟨m, W⟩
    · simp only [hp, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hw
      obtain ⟨rfl, -⟩ := hw
      rfl
    · by_cases hc : ctr < gp.params.L
      · by_cases hv : arg.verify ⟨W, m, pk, insts s.hst.prep, ctr⟩ π
        · simp only [hp, hc, hv, ite_true, StateT.run_bind, StateT.run_lift, bind_assoc,
            pure_bind, simulateQ_bind] at hw
          obtain ⟨⟨hit, c₃⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
          rcases hit with _ | ⟨_, i, R, digest⟩
          · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hw
            obtain ⟨rfl, -⟩ := hw
            rfl
          · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
              bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure] at hw
            obtain ⟨⟨I', c₄⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
            obtain ⟨⟨forsSig, c₅⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
            obtain ⟨⟨σHT', c₆⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
            simp only [mem_support_pure_iff, Prod.mk.injEq] at hw
            obtain ⟨rfl, -⟩ := hw
            rfl
        · simp only [hp, hc, hv, ite_true] at hw
          obtain ⟨rfl, -⟩ := hw
          rfl
      · simp only [hp, hc, ite_false, simulateQ_pure, StateT.run_pure,
          mem_support_pure_iff, Prod.mk.injEq] at hw
        obtain ⟨rfl, -⟩ := hw
        rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The table is empty initially. -/
theorem ssTableSize_init (c : (hashSpec core).QueryCache) :
    ssTableSize core (jInitSW core, c) = 0 := by
  simp [ssTableSize, jInitSW, QueryCache.empty_apply]

/-! ### The per-step TV bound -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- One first move of the two worlds is within `|table| / |𝒪|` in TV distance: the worlds
coincide unless the sampled `Opt` hits a used key. -/
theorem ssSig0_step_tv (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JStateSW gp core × (hashSpec core).QueryCache) :
    letI : MeasurableSpace ((romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Range
      (.inr (.inr (.inl msg))) × (JStateSW gp core × (hashSpec core).QueryCache)) := ⊤
    measureETVDist ((ssKF core arg pk sk (.inr (.inr (.inl msg)))).run s)
      ((ssK core arg pk sk (.inr (.inr (.inl msg)))).run s) ≤
        ssTableSize core s * collProb core := by
  obtain ⟨s, c⟩ := s
  rw [ssKF_run, ssK_run]
  let : MeasurableSpace (((romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Range
    (.inr (.inr (.inl msg))) × JStateSW gp core) × (hashSpec core).QueryCache) := ⊤
  let : MeasurableSpace ((romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Range
    (.inr (.inr (.inl msg))) × (JStateSW gp core × (hashSpec core).QueryCache)) := ⊤
  refine (measureETVDist_map_le _ _ _ measurable_from_top).trans ?_
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplSW, jImplWSW,
    jImplWithSW, StateT.run_bind, StateT.run_get, pure_bind]
  rcases hp : s.hst.pending with _ | ⟨m, W₀⟩
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_get,
      StateT.run_pure, simulateQ_bind, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left,
      bind_assoc, pure_bind]
    refine (measureETVDist_bind_left_le_prEvent_of_evalDistEq _ _ _
      (fun Opt => s.f (Opt, msg) ≠ none) ?_).trans ?_
    · intro Opt hOpt
      rw [not_not] at hOpt
      refine evalDistEq_of_eq ?_
      simp only [jSeedSW, jSeedWSW, StateT.run_mk, simulateQ_bind, StateT.run_bind,
        OracleSpec.simulateQ_romImpl_liftM_run, randomOracle.run_eq, hOpt, bind_map_left,
        bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure, seedUpdSW]
    · classical
      let : Fintype core.Opt := Fintype.ofFinite core.Opt
      rw [SampleableType.prEvent_uniformSample, div_eq_mul_inv, collProb, Nat.card_eq_fintype_card]
      gcongr
      unfold ssTableSize
      simp only
      rw [← ENat.toENNReal_coe]
      refine ENat.toENNReal_le.mpr ?_
      rw [← Set.encard_coe_eq_coe_finsetCard]
      calc Set.encard (↑(Finset.univ.filter fun Opt => s.f (Opt, msg) ≠ none) : Set core.Opt)
          = Set.encard ((fun o => (o, msg)) ''
              (↑(Finset.univ.filter fun Opt => s.f (Opt, msg) ≠ none) : Set core.Opt)) :=
            (Set.InjOn.encard_image fun x _ y _ h => (Prod.mk.inj h).1).symm
        _ ≤ Set.encard {k | s.f k ≠ none} := by
            refine Set.encard_le_encard ?_
            rintro _ ⟨o, ho, rfl⟩
            simpa using ho
  · simp only [measureETVDist_self, zero_le]

/-! ### The fold and the switch -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The initial `Boot` is not a first move. -/
theorem ssWithBoot_sig0_bound (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (pk : PublicKeyCore core) (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    IsQueryBoundP (withBootPure core arg adv pk) (IsSig0QSW core (Pf := Pf)) q.sig0 := by
  unfold withBootPure
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp), fun ⟨bm, hst⟩ => by simpa using adv_sig0_boundSW core arg adv q hq pk bm hst⟩

/-- The accumulated slack of a run with at most `q_S` first moves: `C(q_S, 2) / |𝒪|`. -/
theorem ssSlackLe (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (pk : PublicKeyCore core)
    (sk : SecretKeyCore core) (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q)
    (c : (hashSpec core).QueryCache) :
    expectedQuerySlack (flag (ssKF core arg pk sk)) (IsSig0QSW core (Pf := Pf))
      (fun s => ssTableSize core s * collProb core) (withBootPure core arg adv pk) q.sig0
        ((jInitSW core, c), false) ≤ (q.sig0.choose 2 : ℝ≥0∞) * collProb core := by
  have hfun : (fun s : JStateSW gp core × (hashSpec core).QueryCache =>
      ssTableSize core s * collProb core) = fun s => 0 + ssTableSize core s * collProb core := by
    funext s; simp
  rw [hfun]
  refine (expectedQuerySlack_expected_resource_le (flag (ssKF core arg pk sk))
    (IsSig0QSW core (Pf := Pf)) (fun _ => False) (ssTableSize core) 0 (collProb core) 1 ?_ ?_ ?_
    (withBootPure core arg adv pk) (ssWithBoot_sig0_bound core arg adv pk q hq)
    (isQueryBoundP_zero_of_forall_not (fun _ h => h) _) (jInitSW core, c)).trans ?_
  · intro t p _ ht
    obtain ⟨s, b⟩ := p
    rcases t with t | ⟨⟩ | msg | p₂
    · exact absurd ht (fun h => nomatch h)
    · exact absurd ht (fun h => nomatch h)
    · rw [flag_run, ProgramLogic.wp_map]
      exact ProgramLogic.wp_le_const_of_support _ fun z hz =>
        ssTableSize_sig0_le core arg pk sk msg s z hz
    · exact absurd ht (fun h => nomatch h)
  · intro _ _ _ _ h
    exact h.elim
  · intro t p _ ht _ z hz
    obtain ⟨s, b⟩ := p
    rw [flag_run, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact le_of_eq (ssTableSize_free_eq core arg pk sk t ht s w hw)
  · rw [ssTableSize_init]
    simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The flag of `flag impl` is never set. -/
theorem ssFlag_run_eq
    (impl : QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateSW gp core × (hashSpec core).QueryCache) ProbComp))
    (oa : OracleComp (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (List Byte × SignatureCore gp.params.toParams core))
    (s : JStateSW gp core × (hashSpec core).QueryCache) :
    (simulateQ impl oa).run s =
      (fun z : _ × (_ × Bool) => (z.1, z.2.1)) <$> (simulateQ (flag impl) oa).run (s, false) := by
  rw [flag, simulateQ_extendState_const_run, Functor.map_map]
  exact (id_map' _).symm

/-- **TV distance of the two worlds' adversary runs** from the initial state. -/
theorem ssTvDist_run_le (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (pk : PublicKeyCore core)
    (sk : SecretKeyCore core) (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q)
    (c : (hashSpec core).QueryCache) :
    letI : MeasurableSpace ((List Byte × SignatureCore gp.params.toParams core) ×
      (JStateSW gp core × (hashSpec core).QueryCache)) := ⊤
    measureETVDist
      ((simulateQ (ssKF core arg pk sk) (withBootPure core arg adv pk)).run (jInitSW core, c))
      ((simulateQ (ssK core arg pk sk) (withBootPure core arg adv pk)).run (jInitSW core, c)) ≤
        (q.sig0.choose 2 : ℝ≥0∞) * collProb core := by
  rw [ssFlag_run_eq core (ssKF core arg pk sk), ssFlag_run_eq core (ssK core arg pk sk)]
  let : MeasurableSpace ((List Byte × SignatureCore gp.params.toParams core) ×
    ((JStateSW gp core × (hashSpec core).QueryCache) × Bool)) := ⊤
  let : MeasurableSpace ((List Byte × SignatureCore gp.params.toParams core) ×
    (JStateSW gp core × (hashSpec core).QueryCache)) := ⊤
  refine (measureETVDist_map_le _ _ _ measurable_from_top).trans ?_
  refine (measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad
    (flag (ssKF core arg pk sk)) (flag (ssK core arg pk sk)) (IsSig0QSW core (Pf := Pf))
    (fun s => ssTableSize core s * collProb core) ?_ ?_ ?_ (withBootPure core arg adv pk)
    (ssWithBoot_sig0_bound core arg adv pk q hq) ((jInitSW core, c), false)).trans ?_
  · intro t ht s
    rcases t with t | ⟨⟩ | msg | p₂
    · exact absurd ht (fun h => nomatch h)
    · exact absurd ht (fun h => nomatch h)
    · rw [flag_run, flag_run]
      let : MeasurableSpace ((romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Range
        (.inr (.inr (.inl msg))) × (JStateSW gp core × (hashSpec core).QueryCache)) := ⊤
      let : MeasurableSpace ((romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Range
        (.inr (.inr (.inl msg))) × ((JStateSW gp core × (hashSpec core).QueryCache) × Bool)) := ⊤
      exact (measureETVDist_map_le _ _ _ measurable_from_top).trans
        (ssSig0_step_tv core arg pk sk msg s)
    · exact absurd ht (fun h => nomatch h)
  · intro t ht s
    rw [flag_run, flag_run, ssKF_eq_ssK_of_not_sig0 core arg pk sk t ht]
  · intro t p hp z hz
    obtain ⟨s, b⟩ := p
    rw [flag_run, support_map] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hp
  · have hbad : Pr{let z ← ((simulateQ (flag (ssKF core arg pk sk)) (withBootPure core arg adv pk)).run
          ((jInitSW core, c), false))}[z.2.2 = true] = 0 := by
      rw [flag, simulateQ_extendState_const_run, prEvent_map]
      simp
    rw [hbad, add_zero]
    exact ssSlackLe core arg adv pk sk q hq c

open MeasureTheory in
/-- **The seed switch.** The forge bit of the table world is at most that of the fresh-seed world
plus the probability of an `Opt` collision among the first moves, `C(q_S, 2) / |𝒪|`. -/
theorem seedSwitch (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (c₀ : (hashSpec core).QueryCache)
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    (romRuntime core c₀).evalDist (jointExperimentSW core arg adv) {b | b.1 = true} ≤
      (romRuntime core c₀).evalDist (jointExperimentWSW core arg adv) {b | b.1 = true} +
        (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) := by
  unfold romRuntime
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist,
    ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete, div_eq_mul_inv]
  refine (prEvent_le_prEvent_add_measureETVDist _ _ _ .of_discrete).trans
    (add_le_add le_rfl ?_)
  unfold jointExperimentSW jointExperimentWSW jointExperimentWithSW
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
  refine measureETVDist_bind_left_le_of_forall_le _ _ _ fun pc => ?_
  obtain ⟨⟨pk, sk⟩, c⟩ := pc
  dsimp only
  simp only [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, bind_map_left]
  let : MeasurableSpace ((List Byte × SignatureCore gp.params.toParams core) ×
    (JStateSW gp core × (hashSpec core).QueryCache)) := ⊤
  refine (measureETVDist_bind_right_le _ _ _).trans ?_
  exact ssTvDist_run_le core arg adv pk sk q hq c

end SphincsG.SW.Proof
