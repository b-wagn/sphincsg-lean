import SphincsG.HW.Proof.Correctness.Resources

/-!
# Correctness bound, step 4: running the table world one query at a time

The table-world experiment is simulated by `Hideal` on the pair of a hash cache and a seed
table. This file provides the run lemmas for its pieces (embedded scheme programs run under the
ROM handler `Hrom` with the table untouched, `Hideal_embed_run`; a table query is the lazily
sampled seed table, `Hideal_inr`), the bridge from events to `expect`, and the fact that a
program making no `H_msg` and no `H^grind` query (key generation, `HTSign`, `FORSSign`,
`prepare`, `Boot` after its sampling) leaves the resources `hmCount`, `seeds` and `seedsW`
unchanged (`Unchanged`).
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR SphincsG.ITSR.ITSRGRC.Proof

namespace SphincsG.HW.Proof.Corr

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### Events as expectations -/

omit [GrindSeed core] in
theorem prEvent_eq_expect {α : Type} (x : ProbComp α) (p : α → Prop) [DecidablePred p] :
    Pr{let z ← x}[p z] = expect x fun z => if p z then 1 else 0 := by
  rw [prEvent_eq_tsum_ite]
  unfold expect
  exact tsum_congr fun z => by by_cases h : p z <;> simp [h]

omit [GrindSeed core] in
theorem expect_ite_le_one {α : Type} (x : ProbComp α) (p : α → Prop) [DecidablePred p] :
    expect x (fun z => if p z then (1 : ℝ≥0∞) else 0) ≤ 1 :=
  expect_le_of_le fun _ _ => by split_ifs <;> simp

section handler

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Running embedded programs under `Hideal` -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem embed_query_bind {κ : Type} (X : OracleSpec κ) {α : Type} (t : (romSpec core).Domain)
    (oa : (romSpec core).Range t → OracleComp (romSpec core) α) :
    embed core X (liftM ((romSpec core).query t) >>= oa) =
      liftM ((romSpec core + X).query (.inl t)) >>= fun u => embed core X (oa u) := by
  simp only [embed, simulateQ_bind, simulateQ_spec_query]
  rfl

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- An embedded scheme program runs under the ROM handler, the seed table untouched. -/
theorem Hideal_embed_run {α : Type} (x : OracleComp (romSpec core) α) (c : Cache core)
    (f : SeedTable core) :
    (simulateQ (Hideal core) (embed core (prfSpec core) x)).run (c, f) =
      (fun p : α × Cache core => (p.1, (p.2, f))) <$> (simulateQ (Hrom core) x).run c := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure a => simp [embed]
  | query_bind t oa ih =>
      rw [embed_query_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [Hideal_inl]
      simp only [bind_map_left]
      exact bind_congr fun p => ih p.1 p.2

/-! ### Programs without `H_msg` and `H^grind` queries -/

/-- `H_msg` or `H^grind` queries of the scheme's world. -/
abbrev IsHG : (romSpec core).Domain → Prop :=
  fun t => (t matches .inr (.inl (.hmsg _ _ _ _))) ∨ (t matches .inr (.inr _))

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem isHG_hIdx (R : core.Y) (M : HmsgInput core) : IsHG core (.inr (hIdx core R M)) := by
  simp [IsHG]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem isHG_gIdx (W : core.W) (ctr : ℕ) : IsHG core (.inr (gIdx core W ctr)) := by
  simp [IsHG]

/-- Two caches with the same `H_msg` and `H^grind` entries. -/
def Unchanged (c c' : Cache core) : Prop :=
  (∀ R M, c' (hIdx core R M) = c (hIdx core R M)) ∧
    ∀ W ctr, c' (gIdx core W ctr) = c (gIdx core W ctr)

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem Unchanged.refl (c : Cache core) : Unchanged core c c := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem Unchanged.trans {c c' c'' : Cache core} (h : Unchanged core c c')
    (h' : Unchanged core c' c'') : Unchanged core c c'' :=
  ⟨fun R M => (h'.1 R M).trans (h.1 R M), fun W ctr => (h'.2 W ctr).trans (h.2 W ctr)⟩

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem Unchanged.hmCount_eq {c c' : Cache core} (h : Unchanged core c c') :
    hmCount core c' = hmCount core c := by
  unfold hmCount
  simp_rw [h.1]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem Unchanged.knownSeed_iff {c c' : Cache core} (h : Unchanged core c c') (W : core.W) :
    KnownSeed core c' W ↔ KnownSeed core c W := by
  unfold KnownSeed
  simp_rw [h.2]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem Unchanged.seeds_eq {c c' : Cache core} (h : Unchanged core c c') :
    seeds core c' = seeds core c := by
  unfold seeds
  simp_rw [h.knownSeed_iff]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem Unchanged.seedsW_eq {c c' : Cache core} (h : Unchanged core c c') (W : core.W) :
    seedsW core c' W = seedsW core c W := by
  unfold seedsW
  simp_rw [h.knownSeed_iff]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- A program making no `H_msg` and no `H^grind` query leaves those entries of the cache
unchanged. -/
theorem unchanged_of_isQueryBoundP_zero {α : Type} {x : OracleComp (romSpec core) α}
    (hx : IsQueryBoundP x (IsHG core) 0) (c : Cache core) {z : α × Cache core}
    (hz : z ∈ support ((simulateQ (Hrom core) x).run c)) : Unchanged core c z.2 := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Unchanged.refl core c
  | query_bind t oa ih =>
      rw [isQueryBoundP_query_bind_iff] at hx
      obtain ⟨hnt, hoa⟩ := hx
      have hnt' : ¬ IsHG core t := hnt.resolve_right (lt_irrefl 0)
      simp only [ite_eq_right hnt'] at hoa
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
      obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      refine Unchanged.trans core ?_ (ih p.1 (hoa p.1) p.2 hz)
      rcases t with n | t
      · rw [unifFwdImpl.snd_eq_of_mem_support_run n c hp]
        exact Unchanged.refl core c
      · change p ∈ support (((hashSpec core).randomOracle t).run c) at hp
        rw [randomOracle.run_eq] at hp
        split at hp
        · rw [mem_support_pure_iff] at hp
          subst hp
          exact Unchanged.refl core c
        · obtain ⟨u, -, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
          rw [mem_support_pure_iff] at hp
          subst hp
          refine ⟨fun R M => QueryCache.cacheQuery_of_ne _ _ fun h => hnt' ?_,
            fun W ctr => QueryCache.cacheQuery_of_ne _ _ fun h => hnt' ?_⟩
          · rw [← h]; exact isHG_hIdx core R M
          · rw [← h]; exact isHG_gIdx core W ctr

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem isHG_not_thash (pk : core.PkSeed) (k : core.AdrsKey) (ys : List core.Y) :
    ¬ IsHG core (.inr (.inl (.thash pk k ys))) := by
  simp [IsHG]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem isHG_not_unif (n : ℕ) : ¬ IsHG core (.inl n) := by
  simp [IsHG]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- `FORSSign` leaves the resources unchanged. -/
theorem unchanged_forsSign (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams)
    (md : Digest gp) (c : Cache core) {z : _ × Cache core}
    (hz : z ∈ support ((simulateQ (Hrom core) (forsSign core sk I md)).run c)) :
    Unchanged core c z.2 :=
  unchanged_of_isQueryBoundP_zero core (forsSign_zero core (IsHG core) (isHG_not_thash core) sk I md)
    c hz

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- `prepare` leaves the resources unchanged and returns the requested instance. -/
theorem prepare_support (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams)
    (c : Cache core) {z : Prepared gp core × Cache core}
    (hz : z ∈ support ((simulateQ (Hrom core) (prepare core sk I)).run c)) :
    z.1.inst = I ∧ Unchanged core c z.2 := by
  refine ⟨?_, unchanged_of_isQueryBoundP_zero core
    (prepare_zero core (IsHG core) (isHG_not_thash core) sk I) c hz⟩
  simp only [prepare, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure] at hz
  obtain ⟨p, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rw [mem_support_pure_iff] at hz
  subst hz
  rfl

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- `prepareAll` leaves the resources unchanged and holds the given instances. -/
theorem prepareAll_support (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) (c : Cache core)
    {z : HwState gp core × Cache core}
    (hz : z ∈ support ((simulateQ (Hrom core) (prepareAll core sk Is)).run c)) :
    (∀ i : Fin gp.params.B, z.1[i].inst = Is[i]) ∧ Unchanged core c z.2 := by
  refine ⟨?_, unchanged_of_isQueryBoundP_zero core
    (prepareAll_zero core (IsHG core) (isHG_not_thash core) sk Is) c hz⟩
  simp only [prepareAll, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure] at hz
  obtain ⟨p, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rw [mem_support_pure_iff] at hz
  subst hz
  intro i
  simp

/-- Key generation leaves the resources unchanged. -/
theorem unchanged_keygen (c : Cache core) {z : _ × Cache core}
    (hz : z ∈ support ((simulateQ (Hrom core) (keygen core)).run c)) :
    Unchanged core c z.2 :=
  unchanged_of_isQueryBoundP_zero core
    (keygen_zero core (IsHG core) (isHG_not_thash core) (isHG_not_unif core)) c hz

end handler

end SphincsG.HW.Proof.Corr
