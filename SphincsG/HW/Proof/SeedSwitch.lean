import SphincsG.HW.Proof.UnionBound
import SphincsG.HW.Proof.QueryBounds.Reductions

/-!
# The seed switch: random function versus fresh seeds

After the PRF hop the grind seed is `W := f(Opt, m)` for a lazily sampled random function `f`
(`jointExperiment`). The ITSR-GRC game and the reductions use a fresh uniform seed per signing
query (`jointExperimentW`). The two worlds coincide unless a signing query samples an `Opt` whose
pair `(Opt, m)` is already in the table. With `q_S` signing queries this happens with probability
at most `C(q_S, 2) / |Y|`: the `i`-th query collides with at most `i - 1` earlier pairs.

The proof is VCVio's ε-perturbed identical-until-bad bound for `simulateQ`
(`ofReal_tvDist_simulateQ_run_le_expectedQuerySlack_plus_probEvent_output_bad`) with no bad flag
and a state-dependent per-step slack `|table| / |Y|`, folded by
`expectedQuerySlack_expected_resource_le` (the table grows by at most one per signing query).
-/

open OracleComp OracleSpec SLHDSA ENNReal
open OracleComp.ProgramLogic.Relational

namespace SphincsG.Proof

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Generic facts -/

/-- A `Bool` output probability is at most the other world's plus their TV distance. -/
theorem probOutput_true_le_add_ofReal_tvDist (g₁ g₂ : ProbComp Bool) :
    Pr[= true | g₁] ≤ Pr[= true | g₂] + ENNReal.ofReal (tvDist g₁ g₂) := by
  have h := abs_probOutput_toReal_sub_le_tvDist g₁ g₂
  have h1 : Pr[= true | g₁].toReal ≤ Pr[= true | g₂].toReal + tvDist g₁ g₂ := by
    linarith [le_abs_self (Pr[= true | g₁].toReal - Pr[= true | g₂].toReal)]
  calc Pr[= true | g₁] = ENNReal.ofReal (Pr[= true | g₁].toReal) :=
        (ENNReal.ofReal_toReal probOutput_ne_top).symm
    _ ≤ ENNReal.ofReal (Pr[= true | g₂].toReal + tvDist g₁ g₂) := ENNReal.ofReal_le_ofReal h1
    _ = _ := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (tvDist_nonneg _ _),
          ENNReal.ofReal_toReal probOutput_ne_top]

/-- A handler extended by a constant flag. -/
def flag {ι : Type} {spec : OracleSpec ι} {σ : Type} {m : Type → Type} [Monad m]
    (impl : QueryImpl spec (StateT σ m)) : QueryImpl spec (StateT (σ × Bool) m) :=
  QueryImpl.extendState impl fun _ _ _ _ b => b

theorem flag_run {ι : Type} {spec : OracleSpec ι} {σ : Type} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec (StateT σ m)) (t : spec.Domain) (s : σ) (b : Bool) :
    (flag impl t).run (s, b) = (fun z => (z.1, (z.2, b))) <$> (impl t).run s := by
  simp [flag, QueryImpl.extendState, map_eq_bind_pure_comp]

/-! ### The two handlers under the random-oracle handler -/

/-- The table-world handler under the random-oracle handler (compare `K`). -/
noncomputable abbrev KF (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpec' core)
      (StateT (JState gp core × (hashSpec core).QueryCache) ProbComp) :=
  QueryImpl.flattenStateT (composeStateT (jHandler core pk sk) (Hrom core))

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem KF_run (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpec' core).Domain) (s : JState gp core)
    (c : (hashSpec core).QueryCache) :
    (KF core pk sk t).run (s, c) =
      (fun p : (_ × JState gp core) × (hashSpec core).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (Hrom core) ((jHandler core pk sk t).run s)).run c := rfl

/-- The number of used keys of the seed table, as a resource. -/
noncomputable def tableSize (s : JState gp core × (hashSpec core).QueryCache) : ℝ≥0∞ :=
  ((Set.encard {k | s.1.f k ≠ none} : ℕ∞) : ℝ≥0∞)

/-- The per-collision probability `1 / |Y|`. -/
noncomputable def collProb : ℝ≥0∞ := (Nat.card core.Opt : ℝ≥0∞)⁻¹

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Queries other than `SigUpd` are handled identically in both worlds. -/
theorem KF_eq_K_of_not_sig (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpec' core).Domain) (ht : ¬ IsSigQ core t)
    (s : JState gp core × (hashSpec core).QueryCache) :
    (KF core pk sk t).run s = (K core pk sk t).run s := by
  rcases t with t | ⟨⟩ | msg
  · rfl
  · rfl
  · exact absurd rfl ht


/-! ### The seed step -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
/-- The table after one random-oracle query: unchanged, or extended at the queried key. -/
theorem randomOracle_run_support_f {k : (core.Opt × List Byte)} {f : SeedTable core}
    {z : core.W × SeedTable core}
    (hz : z ∈ support ((((core.Opt × List Byte) →ₒ core.W).randomOracle k).run f)) :
    z.2 = f ∨ z.2 = f.cacheQuery k z.1 := by
  rw [randomOracle.run_eq] at hz
  split at hz
  · rw [mem_support_pure_iff] at hz
    subst hz
    exact Or.inl rfl
  · obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz
    subst hz
    exact Or.inr rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
/-- A table extended at one key has at most one more used key. -/
theorem encard_cacheQuery_le (f : SeedTable core) (k : core.Opt × List Byte) (W : core.W) :
    Set.encard {k' | (f.cacheQuery k W) k' ≠ none} ≤ Set.encard {k' | f k' ≠ none} + 1 := by
  refine (Set.encard_le_encard (t := insert k {k' | f k' ≠ none}) ?_).trans
    (Set.encard_insert_le _ _)
  intro k' hk'
  by_cases hkk : k' = k
  · exact Or.inl hkk
  · right
    simpa [Set.mem_setOf_eq, QueryCache.cacheQuery_of_ne f W hkk] using hk'

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
/-- The table of the fresh-seed world grows by at most one key per signing query. -/
theorem seedUpd_encard_le (s : JState gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    Set.encard {k | (seedUpd core s Opt msg W).f k ≠ none} ≤ Set.encard {k | s.f k ≠ none} + 1 := by
  unfold seedUpd
  split
  · exact le_self_add
  · exact encard_cacheQuery_le core s.f _ W

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The signing step of the table world: the table is unchanged or extended at `(Opt, m)`. -/
theorem jImpl_sig_f (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JState gp core) (c : (hashSpec core).QueryCache)
    (z : (Option (SignatureCore gp.params.toParams core) × HwState gp core) × JState gp core)
    (c' : (hashSpec core).QueryCache)
    (hz : (z, c') ∈ support ((simulateQ (Hrom core) ((jImpl core pk sk (.inr msg)).run s)).run c)) :
    z.2.f = s.f ∨ ∃ Opt W, z.2.f = s.f.cacheQuery (Opt, msg) W := by
  simp only [jImpl, jImplWith, jSeed, StateT.run_bind, StateT.run_lift, StateT.run_mk,
    StateT.run_get,bind_assoc, pure_bind, simulateQ_bind,OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left] at hz
  obtain ⟨Opt, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨⟨W, f'⟩, hf, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  have hf' := randomOracle_run_support_f core hf
  obtain ⟨⟨hit, c₃⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  have hfin : z.2.f = f' := by
    rcases hit with _ | ⟨i, R, digest⟩
    · simp only at hz
      obtain ⟨rfl, -⟩ := hz
      rfl
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
        pure_bind, simulateQ_bind, simulateQ_pure] at hz
      obtain ⟨⟨I', c₄⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      obtain ⟨⟨forsSig, c₅⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      obtain ⟨⟨σHT', c₆⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      simp only [mem_support_pure_iff, Prod.mk.injEq] at hz
      obtain ⟨rfl, -⟩ := hz
      rfl
  rw [hfin]
  rcases hf' with h | h
  · exact Or.inl h
  · exact Or.inr ⟨Opt, W, h⟩


/-! ### Resource bookkeeping -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The signing step grows the table by at most one key. -/
theorem tableSize_sig_le (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JState gp core × (hashSpec core).QueryCache)
    (z : (Option (SignatureCore gp.params.toParams core) × HwState gp core) ×
      JState gp core × (hashSpec core).QueryCache)
    (hz : z ∈ support ((KF core pk sk (.inr (.inr msg))).run s)) :
    tableSize core z.2 ≤ tableSize core s + 1 := by
  obtain ⟨s, c⟩ := s
  rw [KF_run, support_map] at hz
  obtain ⟨⟨w, c'⟩, hw, rfl⟩ := hz
  have hf := jImpl_sig_f core pk sk msg s c w c' (by
    simpa only [jHandler, QueryImpl.passthrough_add, QueryImpl.add_apply_inr] using hw)
  unfold tableSize
  simp only
  rw [← ENat.toENNReal_one, ← ENat.toENNReal_add]
  refine ENat.toENNReal_le.mpr ?_
  rcases hf with h | ⟨Opt, W, h⟩
  · rw [h]; exact le_self_add
  · rw [h]; exact encard_cacheQuery_le core s.f _ W

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Queries other than `SigUpd` leave the table unchanged. -/
theorem tableSize_free_eq (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpec' core).Domain) (ht : ¬ IsSigQ core t)
    (s : JState gp core × (hashSpec core).QueryCache)
    (z : (romSpec core + hwSpec' core).Range t × JState gp core × (hashSpec core).QueryCache)
    (hz : z ∈ support ((KF core pk sk t).run s)) : tableSize core z.2 = tableSize core s := by
  obtain ⟨s, c⟩ := s
  rw [KF_run, support_map] at hz
  obtain ⟨⟨w, c'⟩, hw, rfl⟩ := hz
  rcases t with t | ⟨⟩ | msg
  · simp only [jHandler, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT', liftM_self, simulateQ_bind,
      simulateQ_pure, StateT.run_bind, StateT.run_pure] at hw
    obtain ⟨⟨x, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    simp only [mem_support_pure_iff, Prod.mk.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    rfl
  · simp only [jHandler, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImpl, jImplWith] at hw
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
      pure_bind, simulateQ_bind, simulateQ_pure] at hw
    obtain ⟨⟨Is, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    obtain ⟨⟨⟨σs, s₂⟩, c₂⟩, hfold, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    obtain ⟨h₁, -, -⟩ := jBootFold_support core sk (fun i => Is[i]) s c₁ _ hfold
    simp only [mem_support_pure_iff, Prod.mk.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    simp only [projHt, Prod.mk.injEq] at h₁
    obtain ⟨-, -, hf, -, -⟩ := h₁
    simp [tableSize, hf]
  · exact absurd rfl ht

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] in
/-- The table is empty initially. -/
theorem tableSize_init (c : (hashSpec core).QueryCache) : tableSize core (jInit core, c) = 0 := by
  simp [tableSize, jInit, QueryCache.empty_apply]

/-- A pointwise bound on the support bounds the expectation. -/
theorem tsum_probOutput_mul_le_of_support {α : Type} (mx : ProbComp α) (R : α → ℝ≥0∞)
    (b : ℝ≥0∞) (h : ∀ z ∈ support mx, R z ≤ b) : ∑' z, Pr[= z | mx] * R z ≤ b := by
  calc ∑' z, Pr[= z | mx] * R z ≤ ∑' z, Pr[= z | mx] * b := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        by_cases hz : z ∈ support mx
        · gcongr
          exact h z hz
        · simp [probOutput_eq_zero_of_not_mem_support hz]
    _ = (∑' z, Pr[= z | mx]) * b := ENNReal.tsum_mul_right
    _ ≤ 1 * b := by gcongr; exact tsum_probOutput_le_one
    _ = b := one_mul _

/-! ### The per-step TV bound -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- One signing step of the two worlds is within `|table| / |Y|` in TV distance: the worlds
coincide unless the sampled `Opt` hits a used key. -/
theorem sig_step_tv (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JState gp core × (hashSpec core).QueryCache) :
    ENNReal.ofReal (tvDist ((KF core pk sk (.inr (.inr msg))).run s)
      ((K core pk sk (.inr (.inr msg))).run s)) ≤ tableSize core s * collProb core := by
  obtain ⟨s, c⟩ := s
  rw [KF_run, K_run]
  refine (ENNReal.ofReal_le_ofReal (tvDist_map_le _ _ _)).trans ?_
  simp only [jHandler, jHandlerW, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImpl, jImplW,
    jImplWith, StateT.run_bind, StateT.run_lift, simulateQ_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, bind_assoc]
  refine (ofReal_tvDist_bind_left_event_le _ _ _ (fun Opt => s.f (Opt, msg) ≠ none) ?_).trans ?_
  · intro Opt hOpt
    rw [not_not] at hOpt
    congr 1
    simp only [jSeed, jSeedW, StateT.run_mk, simulateQ_bind, StateT.run_bind,
      OracleSpec.simulateQ_romImpl_liftM_run, randomOracle.run_eq, hOpt, bind_map_left,bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure, seedUpd]
  · classical
    let : Fintype core.Opt := Fintype.ofFinite core.Opt
    rw [probEvent_uniformSample, div_eq_mul_inv, collProb, Nat.card_eq_fintype_card]
    gcongr
    unfold tableSize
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


/-! ### The fold and the switch -/

/-- The accumulated slack of a run with at most `q_S` signing queries: `C(q_S, 2) / |Y|`. -/
theorem slack_le (adv : WSHS.UnforgeableAdversary (romScheme core)) (pk : PublicKeyCore core)
    (sk : SecretKeyCore core) (q : QueryBudget) (hq : adv.WithinBudget q)
    (c : (hashSpec core).QueryCache) :
    expectedQuerySlack (flag (KF core pk sk)) (IsSigQ core)
      (fun s => tableSize core s * collProb core) (withBoot core adv pk) q.sigUpd
        ((jInit core, c), false) ≤ (q.sigUpd.choose 2 : ℝ≥0∞) * collProb core := by
  have hfun : (fun s : JState gp core × (hashSpec core).QueryCache =>
      tableSize core s * collProb core) = fun s => 0 + tableSize core s * collProb core := by
    funext s; simp
  rw [hfun]
  refine (expectedQuerySlack_expected_resource_le (flag (KF core pk sk)) (IsSigQ core)
    (fun _ => False) (tableSize core) 0 (collProb core) 1 ?_ ?_ ?_ (withBoot core adv pk)
    (withBoot_sig_bound core adv pk q hq) (isQueryBoundP_zero_of_forall_not (fun _ h => h) _)
    (jInit core, c)).trans ?_
  · intro t p _ ht
    obtain ⟨s, b⟩ := p
    rcases t with t | ⟨⟩ | msg
    · exact absurd ht (fun h => nomatch h)
    · exact absurd ht (fun h => nomatch h)
    · rw [flag_run]
      refine tsum_probOutput_mul_le_of_support _ _ _ fun z hz => ?_
      rw [support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact tableSize_sig_le core pk sk msg s w hw
  · intro _ _ _ _ h
    exact h.elim
  · intro t p _ ht _ z hz
    obtain ⟨s, b⟩ := p
    rw [flag_run, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact le_of_eq (tableSize_free_eq core pk sk t ht s w hw)
  · rw [tableSize_init]
    simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The flag of `flag impl` is never set. -/
theorem flag_run_eq (_pk : PublicKeyCore core) (_sk : SecretKeyCore core)
    (impl : QueryImpl (romSpec core + hwSpec' core)
      (StateT (JState gp core × (hashSpec core).QueryCache) ProbComp))
    (oa : OracleComp (romSpec core + hwSpec' core) (List Byte × SignatureCore gp.params.toParams core))
    (s : JState gp core × (hashSpec core).QueryCache) :
    (simulateQ impl oa).run s =
      (fun z : _ × (_ × Bool) => (z.1, z.2.1)) <$> (simulateQ (flag impl) oa).run (s, false) := by
  rw [flag, simulateQ_extendState_const_run, Functor.map_map]
  exact (id_map' _).symm

/-- **TV distance of the two worlds' adversary runs** from the initial state. -/
theorem tvDist_run_le (adv : WSHS.UnforgeableAdversary (romScheme core)) (pk : PublicKeyCore core)
    (sk : SecretKeyCore core) (q : QueryBudget) (hq : adv.WithinBudget q)
    (c : (hashSpec core).QueryCache) :
    ENNReal.ofReal (tvDist ((simulateQ (KF core pk sk) (withBoot core adv pk)).run (jInit core, c))
      ((simulateQ (K core pk sk) (withBoot core adv pk)).run (jInit core, c))) ≤
        (q.sigUpd.choose 2 : ℝ≥0∞) * collProb core := by
  rw [flag_run_eq core pk sk (KF core pk sk), flag_run_eq core pk sk (K core pk sk)]
  refine (ENNReal.ofReal_le_ofReal (tvDist_map_le _ _ _)).trans ?_
  refine (ofReal_tvDist_simulateQ_run_le_expectedQuerySlack_plus_probEvent_output_bad
    (flag (KF core pk sk)) (flag (K core pk sk)) (IsSigQ core)
    (fun s => tableSize core s * collProb core) ?_ ?_ ?_ (withBoot core adv pk)
    (withBoot_sig_bound core adv pk q hq) ((jInit core, c), false)).trans ?_
  · intro t ht s
    rcases t with t | ⟨⟩ | msg
    · exact absurd ht (fun h => nomatch h)
    · exact absurd ht (fun h => nomatch h)
    · rw [flag_run, flag_run]
      exact (ENNReal.ofReal_le_ofReal (tvDist_map_le _ _ _)).trans (sig_step_tv core pk sk msg s)
  · intro t ht p
    obtain ⟨s, b⟩ := p
    rw [flag_run, flag_run, KF_eq_K_of_not_sig core pk sk t ht]
  · intro t p hp z hz
    obtain ⟨s, b⟩ := p
    rw [flag_run, support_map] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hp
  · have hbad : Pr[fun z : _ × (_ × Bool) => z.2.2 = true |
        (simulateQ (flag (KF core pk sk)) (withBoot core adv pk)).run ((jInit core, c), false)] =
          0 := by
      rw [flag, simulateQ_extendState_const_run, probEvent_map]
      simp [Function.comp_def]
    rw [hbad, add_zero]
    exact slack_le core adv pk sk q hq c

open MeasureTheory in
/-- **The seed switch.** The forge bit of the table world is at most that of the fresh-seed world
plus the probability of an `Opt` collision, `C(q_S, 2) / |Y|`. -/
theorem seedSwitch (adv : WSHS.UnforgeableAdversary (romScheme core)) (q : QueryBudget)
    (hq : adv.WithinBudget q) :
    (runtime core).evalDist (jointExperiment core adv) {b | b.1 = true} ≤
      (runtime core).evalDist (jointExperimentW core adv) {b | b.1 = true} +
        (q.sigUpd.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) := by
  unfold runtime
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  have hset : ({b | b.1 = true} : Set (Bool × Bool × Bool)) =
      (fun b : Bool × Bool × Bool => b.1) ⁻¹' {true} := rfl
  have hmap₁ := evalDist_map_apply_of_discrete (m := ProbComp)
    ((simulateQ (hashSpec core).romImpl (jointExperiment core adv)).run' ∅)
    (fun b : Bool × Bool × Bool => b.1) (s := {true}) MeasurableSet.of_discrete
  have hmap₂ := evalDist_map_apply_of_discrete (m := ProbComp)
    ((simulateQ (hashSpec core).romImpl (jointExperimentW core adv)).run' ∅)
    (fun b : Bool × Bool × Bool => b.1) (s := {true}) MeasurableSet.of_discrete
  rw [hset, ← hmap₁, ← hmap₂, evalDist_apply_singleton, evalDist_apply_singleton, div_eq_mul_inv]
  refine (probOutput_true_le_add_ofReal_tvDist _ _).trans (add_le_add le_rfl ?_)
  unfold jointExperiment jointExperimentW jointExperimentWith
  simp only [StateT.run'_eq, Functor.map_map, simulateQ_bind, StateT.run_bind, map_bind]
  refine ofReal_tvDist_bind_left_le_const' _ _ _ _ fun pc => ?_
  obtain ⟨⟨pk, sk⟩, c⟩ := pc
  dsimp only
  simp only [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, bind_map_left]
  refine (ENNReal.ofReal_le_ofReal (tvDist_bind_right_le _ _ _)).trans ?_
  exact tvDist_run_le core adv pk sk q hq c

end SphincsG.Proof
