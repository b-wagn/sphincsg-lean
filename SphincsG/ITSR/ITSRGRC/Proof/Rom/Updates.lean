import SphincsG.ITSR.ITSRGRC.Proof.Rom.Digest

/-!
# Expectations, update lemmas, flag persistence

* `expect x g = E[g X]` for `X ← x` in `ProbComp`, with the bind/pure/uniform rules.
* How the bookkeeping quantities change when the cache is extended at an `H_msg`, `H^grind` or
  other index, when a target is recorded, and when the prepared list is refilled: the entry set
  (`hmsgSet`, its `toFinset`), the selected leaves (`leavesOf`, `selT`), the candidates (`Cand`,
  `cind`) and the terms (`candT`, `instA`).
* The flag is never cleared, and the potential of a flagged state is `1`.
* Monotonicity of the potential in the budget, and the winning lower bound `Φ 0 s ≥ 1`.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof



/-! ### Expectations -/

section expect

variable {α β : Type}

/-- The expectation of `g` under the output distribution of `x`. -/
noncomputable def expect (x : ProbComp α) (g : α → ℝ≥0∞) : ℝ≥0∞ := ∑' z, Pr{let y ← x}[y = z] * g z

theorem expect_bind (x : ProbComp α) (f : α → ProbComp β) (g : β → ℝ≥0∞) :
    expect (x >>= f) g = expect x fun a => expect (f a) g := by
  unfold expect
  calc ∑' z, Pr{let y ← x >>= f}[y = z] * g z
      = ∑' z, (∑' a, Pr{let y ← x}[y = a] * Pr{let x ← f a}[x = z]) * g z :=
        tsum_congr fun z => by rw [OracleComp.prEvent_bind_eq_tsum]
    _ = ∑' a, Pr{let y ← x}[y = a] * ∑' z, Pr{let x ← f a}[x = z] * g z := by
        simp_rw [← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        refine tsum_congr fun a => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun z => by ring

@[simp] theorem expect_pure (a : α) (g : α → ℝ≥0∞) : expect (pure a) g = g a := by
  unfold expect
  rw [tsum_eq_single a (fun z hz => by
    let : Decidable (a = z) := Classical.dec _
    simp [Ne.symm hz])]
  let : Decidable (a = a) := Classical.dec _
  simp

theorem expect_mono {x : ProbComp α} {g g' : α → ℝ≥0∞} (h : ∀ a ∈ support x, g a ≤ g' a) :
    expect x g ≤ expect x g' := by
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support x
  · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
  · rw [prEvent_eq_zero_of_not_mem_support _ ha]
    simp

theorem expect_const_le (x : ProbComp α) (c : ℝ≥0∞) : expect x (fun _ => c) ≤ c := by
  unfold expect
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

theorem expect_le_of_le {x : ProbComp α} {g : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a ∈ support x, g a ≤ c) : expect x g ≤ c :=
  (expect_mono h).trans (expect_const_le x c)

theorem expect_uniform [Fintype α] [SampleableType α] (g : α → ℝ≥0∞) :
    expect ($ᵗ α) g = ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * g a := by
  unfold expect
  rw [tsum_fintype]
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]

theorem expect_map (x : ProbComp α) (f : α → β) (g : β → ℝ≥0∞) :
    expect (f <$> x) g = expect x (g ∘ f) := by
  rw [map_eq_bind_pure_comp, expect_bind]
  simp [Function.comp_def]

end expect

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Indices -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hIdx_inj {R R' : core.Y} {M M' : HmsgInput core} :
    hIdx core R M = hIdx core R' M' ↔ (R, M) = (R', M') := by
  constructor
  · intro h
    simp only [hIdx, Sum.inl.injEq, PublicHashQuery.hmsg.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  · rintro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gIdx_ne_hIdx (W : core.W) (ctr : ℕ) (R : core.Y) (M : HmsgInput core) :
    gIdx core W ctr ≠ hIdx core R M := by simp [gIdx, hIdx]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gIdx_inj {W W' : core.W} {ctr ctr' : ℕ} :
    gIdx core W ctr = gIdx core W' ctr' ↔ W = W' ∧ ctr = ctr' := by
  simp [gIdx]

/-- Not an `H_msg` index. -/
def NotHmsg (t : (hashSpec core).Domain) : Prop := ∀ R M, t ≠ hIdx core R M

/-- Not an `H^grind` index. -/
def NotGrind (t : (hashSpec core).Domain) : Prop := ∀ W ctr, t ≠ gIdx core W ctr

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem notHmsg_gIdx (W : core.W) (ctr : ℕ) : NotHmsg core (gIdx core W ctr) :=
  fun R M => gIdx_ne_hIdx core W ctr R M

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem notGrind_hIdx (R : core.Y) (M : HmsgInput core) : NotGrind core (hIdx core R M) :=
  fun W ctr => (gIdx_ne_hIdx core W ctr R M).symm

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cache_isSome_cacheQuery (c : Cache core) (t t' : (hashSpec core).Domain)
    (u : (hashSpec core).Range t) (h : (c t').isSome) : ((c.cacheQuery t u) t').isSome := by
  by_cases ht : t' = t
  · subst ht; rw [QueryCache.cacheQuery_self]; rfl
  · rwa [QueryCache.cacheQuery_of_ne _ _ ht]

/-! ### Seeds -/

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem knownSeed_cacheQuery_of_notGrind (c : Cache core) {t : (hashSpec core).Domain}
    (u : (hashSpec core).Range t) (ht : NotGrind core t) (W : core.W) :
    KnownSeed core (c.cacheQuery t u) W ↔ KnownSeed core c W := by
  unfold KnownSeed
  simp_rw [QueryCache.cacheQuery_of_ne _ _ (ht _ _).symm]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem seeds_cacheQuery_of_notGrind (c : Cache core) {t : (hashSpec core).Domain}
    (u : (hashSpec core).Range t) (ht : NotGrind core t) :
    seeds core (c.cacheQuery t u) = seeds core c := by
  unfold seeds
  simp_rw [knownSeed_cacheQuery_of_notGrind core c u ht]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem seedsW_cacheQuery_of_notGrind (c : Cache core) {t : (hashSpec core).Domain}
    (u : (hashSpec core).Range t) (ht : NotGrind core t) (W₀ : core.W) :
    seedsW core (c.cacheQuery t u) W₀ = seedsW core c W₀ := by
  unfold seedsW
  simp_rw [knownSeed_cacheQuery_of_notGrind core c u ht]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem knownSeed_mono (c : Cache core) (t : (hashSpec core).Domain) (u : (hashSpec core).Range t)
    (W : core.W) (h : KnownSeed core c W) : KnownSeed core (c.cacheQuery t u) W := by
  obtain ⟨ctr, hlt, hs⟩ := h
  exact ⟨ctr, hlt, cache_isSome_cacheQuery core c t _ u hs⟩

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem knownSeed_cacheQuery_grind (c : Cache core) (W₀ : core.W) (ctr : ℕ) (R : core.Y)
    (W : core.W) (h : KnownSeed core (c.cacheQuery (gIdx core W₀ ctr) R) W) :
    W = W₀ ∨ KnownSeed core c W := by
  obtain ⟨ctr', hlt, hs⟩ := h
  by_cases hW : W = W₀
  · exact Or.inl hW
  · right
    refine ⟨ctr', hlt, ?_⟩
    rwa [QueryCache.cacheQuery_of_ne _ _ fun h' => hW ((gIdx_inj core).1 h').1] at hs

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem seedsW_cacheQuery_grind (c : Cache core) (W : core.W) (ctr : ℕ) (R : core.Y) :
    seedsW core (c.cacheQuery (gIdx core W ctr) R) W = seedsW core c W := by
  unfold seedsW
  refine tsum_congr fun W' => ?_
  congr 1
  apply propext
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact knownSeed_cacheQuery_grind core c W ctr R W' h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (knownSeed_mono core c _ _ W' h)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem seeds_le_seedsW (c : Cache core) (W : core.W) : seeds core c ≤ seedsW core c W :=
  tsum_le_tsum fun W' => by
    split_ifs with h1 h2 <;> simp_all

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem seedsW_le (c : Cache core) (W : core.W) : seedsW core c W ≤ seeds core c + 1 := by
  unfold seedsW seeds
  calc ∑' W', (if W' = W ∨ KnownSeed core c W' then (1 : ℝ≥0∞) else 0)
      ≤ ∑' W', ((if KnownSeed core c W' then (1 : ℝ≥0∞) else 0) + if W' = W then 1 else 0) :=
        tsum_le_tsum fun W' => by split_ifs <;> simp_all
    _ = _ := by rw [tsum_add, tsum_eq_single W (fun W' hW' => ite_eq_right hW'), ite_eq_left rfl]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem seeds_cacheQuery_grind_le (c : Cache core) (W : core.W) (ctr : ℕ) (R : core.Y) :
    seeds core (c.cacheQuery (gIdx core W ctr) R) ≤ seeds core c + 1 :=
  (seeds_le_seedsW core _ W).trans ((seedsW_cacheQuery_grind core c W ctr R).le.trans
    (seedsW_le core c W))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The number of known seeds is the probability mass of known seeds times `|𝒲|`. -/
theorem sum_knownSeed (c : Cache core) [Fintype core.W] :
    ∑ W : core.W, (Fintype.card core.W : ℝ≥0∞)⁻¹ * (if KnownSeed core c W then (1 : ℝ≥0∞) else 0) =
      seeds core c / cardW core := by
  unfold seeds
  rw [tsum_fintype, ← Finset.mul_sum, div_eq_mul_inv, mul_comm, cardW, Nat.card_eq_fintype_card]

/-! ### Entries -/

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hmsgSet_cacheQuery_of_notHmsg (c : Cache core) {t : (hashSpec core).Domain}
    (u : (hashSpec core).Range t) (ht : NotHmsg core t) :
    hmsgSet core (c.cacheQuery t u) = hmsgSet core c := by
  ext RM
  simp only [mem_hmsgSet]
  rw [QueryCache.cacheQuery_of_ne _ _ (ht _ _).symm]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hmsgSet_cacheQuery_hmsg (c : Cache core) (R : core.Y) (M : HmsgInput core) (y : Dig gp) :
    hmsgSet core (c.cacheQuery (hIdx core R M) y) = insert (R, M) (hmsgSet core c) := by
  ext RM
  simp only [mem_hmsgSet, Set.mem_insert_iff]
  by_cases hRM : RM = (R, M)
  · subst hRM; simp [QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ fun h => hRM ((hIdx_inj core).1 h)]
    simp [hRM]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem notMem_hmsgSet_of_none (c : Cache core) (R : core.Y) (M : HmsgInput core)
    (h : c (hIdx core R M) = none) : (R, M) ∉ hmsgSet core c := by
  simp [mem_hmsgSet, h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem mem_toFinset_hmsgSet {c : Cache core} (h : (hmsgSet core c).Finite)
    (RM : core.Y × HmsgInput core) : RM ∈ h.toFinset ↔ (c (hIdx core RM.1 RM.2)).isSome := by
  rw [Set.Finite.mem_toFinset, mem_hmsgSet]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The entry finset after a cache extension at a non-`H_msg` index. -/
theorem toFinset_cacheQuery_of_notHmsg {c : Cache core} {t : (hashSpec core).Domain}
    {u : (hashSpec core).Range t} (ht : NotHmsg core t) (h : (hmsgSet core c).Finite)
    (h' : (hmsgSet core (c.cacheQuery t u)).Finite) : h'.toFinset = h.toFinset := by
  ext RM
  simp only [Set.Finite.mem_toFinset]
  rw [hmsgSet_cacheQuery_of_notHmsg core c u ht]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The entry finset after caching a fresh `H_msg` digest. -/
theorem toFinset_cacheQuery_hmsg {c : Cache core} {R : core.Y} {M : HmsgInput core} {y : Dig gp}
    (h : (hmsgSet core c).Finite) (h' : (hmsgSet core (c.cacheQuery (hIdx core R M) y)).Finite) :
    h'.toFinset = insert (R, M) h.toFinset := by
  ext RM
  simp only [Set.Finite.mem_toFinset, Finset.mem_insert]
  rw [hmsgSet_cacheQuery_hmsg]
  rfl

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem finite_cacheQuery_of_notHmsg {c : Cache core} {t : (hashSpec core).Domain}
    (u : (hashSpec core).Range t) (ht : NotHmsg core t) :
    (hmsgSet core (c.cacheQuery t u)).Finite ↔ (hmsgSet core c).Finite := by
  rw [hmsgSet_cacheQuery_of_notHmsg core c u ht]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem finite_cacheQuery_hmsg {c : Cache core} (R : core.Y) (M : HmsgInput core) (y : Dig gp) :
    (hmsgSet core (c.cacheQuery (hIdx core R M) y)).Finite ↔ (hmsgSet core c).Finite := by
  rw [hmsgSet_cacheQuery_hmsg, Set.finite_insert]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem toFinset_empty (h : (hmsgSet core (∅ : Cache core)).Finite) : h.toFinset = ∅ := by
  ext RM
  simp [Set.Finite.mem_toFinset, mem_hmsgSet, QueryCache.empty_apply]

/-! ### Selected leaves -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem leavesOf_congr {c c' : Cache core} (S : Finset (core.Y × HmsgInput core))
    (h : ∀ RM ∈ S, c' (hIdx core RM.1 RM.2) = c (hIdx core RM.1 RM.2)) (j : Fin gp.params.toParams.k) :
    leavesOf core c' S j = leavesOf core c S j := by
  unfold leavesOf
  exact Finset.biUnion_congr rfl fun RM hRM => by rw [h RM hRM]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem leavesOf_cacheQuery_of_notHmsg (c : Cache core) {t : (hashSpec core).Domain}
    (u : (hashSpec core).Range t) (ht : NotHmsg core t) (S : Finset (core.Y × HmsgInput core))
    (j : Fin gp.params.toParams.k) : leavesOf core (c.cacheQuery t u) S j = leavesOf core c S j :=
  leavesOf_congr core S (fun _RM _ => QueryCache.cacheQuery_of_ne _ _ (ht _ _).symm) j

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem leavesOf_cacheQuery_hmsg_of_notMem (c : Cache core) (R : core.Y) (M : HmsgInput core)
    (y : Dig gp) {S : Finset (core.Y × HmsgInput core)} (hS : (R, M) ∉ S)
    (j : Fin gp.params.toParams.k) :
    leavesOf core (c.cacheQuery (hIdx core R M) y) S j = leavesOf core c S j :=
  leavesOf_congr core S (fun _RM hRM => QueryCache.cacheQuery_of_ne _ _ fun h =>
    hS (((hIdx_inj core).1 h) ▸ hRM)) j

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem leavesOf_insert (c : Cache core) {RM : core.Y × HmsgInput core} {y : Dig gp}
    (hc : c (hIdx core RM.1 RM.2) = some y) (S : Finset (core.Y × HmsgInput core))
    (j : Fin gp.params.toParams.k) :
    leavesOf core c (insert RM S) j = insert (leafAt y j) (leavesOf core c S j) := by
  unfold leavesOf
  rw [Finset.biUnion_insert, hc, Option.map_some, Option.toFinset_some, Finset.insert_eq]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selT_congr {s s' : FState core} (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (hQ : s'.Q = s.Q) (hc : ∀ RM ∈ S, s'.cache (hIdx core RM.1 RM.2) = s.cache (hIdx core RM.1 RM.2))
    (j : Fin gp.params.toParams.k) : selT core s' I S j = selT core s I S j := by
  unfold selT
  rw [hQ, leavesOf_congr core S hc]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selT_insert (s : FState core) (I : Inst gp) {RM : core.Y × HmsgInput core} {y : Dig gp}
    (hc : s.cache (hIdx core RM.1 RM.2) = some y) (S : Finset (core.Y × HmsgInput core))
    (j : Fin gp.params.toParams.k) :
    selT core s I (insert RM S) j = insert (leafAt y j) (selT core s I S j) := by
  unfold selT
  rw [leavesOf_insert core s.cache hc, Finset.union_insert]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Recording a target with digest `y₀`: on its instance the selected sets gain its leaves. -/
theorem selT_append (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (R : core.Y)
    (M : HmsgInput core) (y₀ : Dig gp) (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (j : Fin gp.params.toParams.k) :
    selT core ⟨P, s.Q ++ [(R, M, y₀)], s.cache, s.flag⟩ I S j =
      if instOf y₀ = I then insert (leafAt y₀ j) (selT core s I S j) else selT core s I S j := by
  unfold selT
  simp only
  rw [revealed_append]
  split_ifs <;> simp [Finset.insert_union]

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A recorded triple's leaves are revealed. -/
theorem leafAt_mem_revealed_of_mem (Q : ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp))
    (R : core.Y) (M : HmsgInput core) (y : Dig gp) (h : (R, M, y) ∈ Q) (j : Fin gp.params.toParams.k) :
    leafAt y j ∈ revealed core Q (instOf y) j := by
  unfold revealed
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨(R, M, y), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Re-recording a recorded triple changes nothing in the selected sets. -/
theorem selT_append_of_mem (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (R : core.Y)
    (M : HmsgInput core) (y₀ : Dig gp) (h : (R, M, y₀) ∈ s.Q) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) (j : Fin gp.params.toParams.k) :
    selT core ⟨P, s.Q ++ [(R, M, y₀)], s.cache, s.flag⟩ I S j = selT core s I S j := by
  rw [selT_append]
  split_ifs with hI
  · subst hI
    exact Finset.insert_eq_of_mem (Finset.mem_union_left _
      (leafAt_mem_revealed_of_mem core s.Q R M y₀ h j))
  · rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The prepared list does not enter the selected sets or the candidates. -/
@[simp] theorem selT_prep (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) (j : Fin gp.params.toParams.k) :
    selT core { s with Prep := P } I S j = selT core s I S j := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem σS_prep (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B)
    (S : Finset (core.Y × HmsgInput core)) (y : Dig gp) :
    σS core { s with Prep := P } S y = σS core s S y := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem σIS_prep (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) :
    σIS core { s with Prep := P } I S = σIS core s I S := rfl

/-! ### Candidates -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cand_congr {s s' : FState core} (I : Inst gp) (RM : core.Y × HmsgInput core)
    (hQ : s'.Q = s.Q) (hc : s'.cache (hIdx core RM.1 RM.2) = s.cache (hIdx core RM.1 RM.2)) :
    Cand core s' I RM ↔ Cand core s I RM := by
  unfold Cand
  rw [hQ, hc]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem not_cand_of_none (s : FState core) (I : Inst gp) (RM : core.Y × HmsgInput core)
    (h : s.cache (hIdx core RM.1 RM.2) = none) : ¬ Cand core s I RM := by
  rintro ⟨y, hy, -⟩
  rw [h] at hy
  cases hy

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cand_cacheQuery_hmsg_ne (s : FState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp)
    (I : Inst gp) {RM : core.Y × HmsgInput core} (hne : RM ≠ (R, M)) :
    Cand core { s with cache := s.cache.cacheQuery (hIdx core R M) y } I RM ↔ Cand core s I RM :=
  cand_congr core I RM rfl (QueryCache.cacheQuery_of_ne _ _ fun h => hne ((hIdx_inj core).1 h))

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cand_cacheQuery_hmsg_self (s : FState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp)
    (I : Inst gp) :
    Cand core { s with cache := s.cache.cacheQuery (hIdx core R M) y } I (R, M) ↔
      Fresh3 core s.Q (R, M) y ∧ instOf y = I := by
  unfold Cand
  simp [QueryCache.cacheQuery_self]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Recording a target: the other pairs' candidacy is unchanged. -/
theorem cand_append_ne (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (R : core.Y)
    (M : HmsgInput core) (y₀ : Dig gp) (I : Inst gp) {RM : core.Y × HmsgInput core}
    (hne : RM ≠ (R, M)) :
    Cand core ⟨P, s.Q ++ [(R, M, y₀)], s.cache, s.flag⟩ I RM ↔ Cand core s I RM := by
  unfold Cand
  simp only
  refine exists_congr fun y => and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [fresh3_append]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro heq
  apply hne
  obtain ⟨R', M'⟩ := RM
  simp only [Prod.mk.injEq] at heq
  simp [heq.1, heq.2.1]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Recording a target: the recorded pair with the recorded digest is no candidate. -/
theorem not_cand_append_self (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B)
    (R : core.Y) (M : HmsgInput core) (y₀ : Dig gp) (hc : s.cache (hIdx core R M) = some y₀)
    (I : Inst gp) : ¬ Cand core ⟨P, s.Q ++ [(R, M, y₀)], s.cache, s.flag⟩ I (R, M) := by
  rintro ⟨y, hy, hfr, -⟩
  simp only at hy
  rw [hc] at hy
  obtain rfl := Option.some_injective _ hy
  exact ((fresh3_append core _ _ _ _).1 hfr).2 rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The refilled prepared list does not affect candidacy. -/
theorem cand_prep (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (I : Inst gp)
    (RM : core.Y × HmsgInput core) : Cand core { s with Prep := P } I RM ↔ Cand core s I RM :=
  Iff.rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cand_inst_unique (s : FState core) {I I' : Inst gp} {RM : core.Y × HmsgInput core}
    (h : Cand core s I RM) (h' : Cand core s I' RM) : I = I' := by
  obtain ⟨y, hy, -, rfl⟩ := h
  obtain ⟨y', hy', -, rfl⟩ := h'
  rw [hy] at hy'
  rw [Option.some_injective _ hy']

/-! ### The candidate indicator -/
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem cind_prep (s : FState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) : cind core { s with Prep := P } I S = cind core s I S := rfl



omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cind_le_one (s : FState core) (I : Inst gp) (S : Finset (core.Y × HmsgInput core)) :
    cind core s I S ≤ 1 := by
  unfold cind; split_ifs <;> simp

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem cind_empty (s : FState core) (I : Inst gp) : cind core s I ∅ = 1 := by
  simp [cind]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cind_congr {s s' : FState core} (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (h : ∀ c ∈ S, Cand core s' I c ↔ Cand core s I c) : cind core s' I S = cind core s I S := by
  unfold cind
  congr 1
  apply propext
  exact ⟨fun hS c hc => (h c hc).1 (hS c hc), fun hS c hc => (h c hc).2 (hS c hc)⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cind_insert (s : FState core) (I : Inst gp) (a : core.Y × HmsgInput core)
    (S : Finset (core.Y × HmsgInput core)) :
    cind core s I (insert a S) = (if Cand core s I a then 1 else 0) * cind core s I S := by
  unfold cind
  by_cases ha : Cand core s I a
  · simp only [ha, ite_true, one_mul]
    congr 1
    apply propext
    simp [ha]
  · simp [ha]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cind_eq_zero_of_mem (s : FState core) (I : Inst gp) {a : core.Y × HmsgInput core}
    {S : Finset (core.Y × HmsgInput core)} (ha : a ∈ S) (h : ¬ Cand core s I a) :
    cind core s I S = 0 := by
  unfold cind
  rw [ite_eq_right]
  exact fun hS => h (hS a ha)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cind_mono {s : FState core} {I : Inst gp} {S S' : Finset (core.Y × HmsgInput core)}
    (h : S ⊆ S') : cind core s I S' ≤ cind core s I S := by
  unfold cind
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun c hc => h1 c (h hc)) h2
  · exact zero_le
  · exact le_rfl

/-! ### The candidate and instance terms under state changes -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The subset weights depend on the state only through the cache at `H_msg` indices, the
transcript, and the prepared list. -/
theorem gC_congr {s s' : FState core} (hP : s'.Prep = s.Prep) (hQ : s'.Q = s.Q)
    (hc : ∀ R M, s'.cache (hIdx core R M) = s.cache (hIdx core R M)) (w : ℝ≥0∞) (n F : ℕ)
    (RM : core.Y × HmsgInput core) (S : Finset (core.Y × HmsgInput core)) :
    gC core s' w n F RM S = gC core s w n F RM S := by
  unfold gC
  rw [hc RM.1 RM.2, hQ, hP]
  split
  · split_ifs
    · rw [cind_congr core _ S fun c _ => cand_congr core _ c hQ (hc c.1 c.2)]
      congr 2
      funext j
      unfold σS
      rw [selT_congr core _ S hQ fun c _ => hc c.1 c.2]
    · rfl
  · rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gI_congr {s s' : FState core} (hP : s'.Prep = s.Prep) (hQ : s'.Q = s.Q)
    (hc : ∀ R M, s'.cache (hIdx core R M) = s.cache (hIdx core R M)) (w : ℝ≥0∞) (n F : ℕ)
    (I : Inst gp) (S : Finset (core.Y × HmsgInput core)) :
    gI core s' w n F I S = gI core s w n F I S := by
  unfold gI
  rw [hP, cind_congr core _ S fun c _ => cand_congr core _ c hQ (hc c.1 c.2)]
  congr 2
  funext j
  unfold σIS
  rw [selT_congr core _ S hQ fun c _ => hc c.1 c.2]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_congr {s s' : FState core} (hP : s'.Prep = s.Prep) (hQ : s'.Q = s.Q)
    (hc : ∀ R M, s'.cache (hIdx core R M) = s.cache (hIdx core R M))
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (RM : core.Y × HmsgInput core) :
    candT core s' E w n F RM = candT core s E w n F RM :=
  powSum_congr fun S _ => gC_congr core hP hQ hc w n F RM S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem instA_congr {s s' : FState core} (hP : s'.Prep = s.Prep) (hQ : s'.Q = s.Q)
    (hc : ∀ R M, s'.cache (hIdx core R M) = s.cache (hIdx core R M))
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    instA core s' E w n F I = instA core s E w n F I :=
  powSum_congr fun S _ => gI_congr core hP hQ hc w n F I S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem ΦE_congr {s s' : FState core} (hP : s'.Prep = s.Prep) (hQ : s'.Q = s.Q)
    (hc : ∀ R M, s'.cache (hIdx core R M) = s.cache (hIdx core R M))
    (hseeds : seeds core s'.cache = seeds core s.cache) (b : Budget)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) :
    ΦE core b s' E w n F = ΦE core b s E w n F := by
  unfold ΦE candSumT avgA
  rw [hseeds, Finset.sum_congr rfl fun RM _ => candT_congr core hP hQ hc E w n F RM,
    Finset.sum_congr rfl fun I _ => instA_congr core hP hQ hc E w n F I]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gC_of_none (s : FState core) (w : ℝ≥0∞) (n F : ℕ) (RM : core.Y × HmsgInput core)
    (h : s.cache (hIdx core RM.1 RM.2) = none) (S : Finset (core.Y × HmsgInput core)) :
    gC core s w n F RM S = 0 := by
  unfold gC; rw [h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gC_of_some (s : FState core) (w : ℝ≥0∞) (n F : ℕ) (RM : core.Y × HmsgInput core)
    {y : Dig gp} (h : s.cache (hIdx core RM.1 RM.2) = some y) (S : Finset (core.Y × HmsgInput core)) :
    gC core s w n F RM S =
      if Fresh3 core s.Q RM y then
        cind core s (instOf y) S *
          Fterm (pLeaf gp) (qInst gp) (σS core s S y) (uCount s.Prep (instOf y)) n (xw gp w) F
      else 0 := by
  unfold gC; rw [h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_of_none (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ)
    (RM : core.Y × HmsgInput core) (h : s.cache (hIdx core RM.1 RM.2) = none) :
    candT core s E w n F RM = 0 := by
  unfold candT
  rw [powSum_congr fun S _ => gC_of_none core s w n F RM h S, powSum_zero_fun]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The flag does not enter the terms. -/
@[simp] theorem gC_flag (s : FState core) (f : Bool) (w : ℝ≥0∞) (n F : ℕ)
    (RM : core.Y × HmsgInput core) (S : Finset (core.Y × HmsgInput core)) :
    gC core { s with flag := f } w n F RM S = gC core s w n F RM S := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem gI_flag (s : FState core) (f : Bool) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) :
    gI core { s with flag := f } w n F I S = gI core s w n F I S := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem candT_flag (s : FState core) (f : Bool) (E : Finset (core.Y × HmsgInput core))
    (w : ℝ≥0∞) (n F : ℕ) (RM : core.Y × HmsgInput core) :
    candT core { s with flag := f } E w n F RM = candT core s E w n F RM := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem instA_flag (s : FState core) (f : Bool) (E : Finset (core.Y × HmsgInput core))
    (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    instA core { s with flag := f } E w n F I = instA core s E w n F I := rfl

/-! ### Monotonicity -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gC_mono (s : FState core) {w w' : ℝ≥0∞} (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ}
    (hF : F ≤ F') (RM : core.Y × HmsgInput core) (S : Finset (core.Y × HmsgInput core)) :
    gC core s w n F RM S ≤ gC core s w' n' F' RM S := by
  unfold gC
  split
  · split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      exact ((Fterm_mono_n qInst_le_one _ _ hn _ _).trans (Fterm_mono_F _ _ _ _ hF)).trans
        (Fterm_mono_x _ _ _ (mul_le_mul_of_nonneg_left hw zero_le) _)
    · exact le_rfl
  · exact le_rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gI_mono (s : FState core) {w w' : ℝ≥0∞} (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ}
    (hF : F ≤ F') (I : Inst gp) (S : Finset (core.Y × HmsgInput core)) :
    gI core s w n F I S ≤ gI core s w' n' F' I S := by
  unfold gI
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact ((Fterm_mono_n qInst_le_one _ _ hn _ _).trans (Fterm_mono_F _ _ _ _ hF)).trans
    (Fterm_mono_x _ _ _ (mul_le_mul_of_nonneg_left hw zero_le) _)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_mono (s : FState core) (E : Finset (core.Y × HmsgInput core)) {w w' : ℝ≥0∞}
    (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') (RM : core.Y × HmsgInput core) :
    candT core s E w n F RM ≤ candT core s E w' n' F' RM :=
  (powSum_mono_g fun S _ => gC_mono core s hw hn hF RM S).trans (powSum_mono_w hw _ _)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candSumT_mono (s : FState core) (E : Finset (core.Y × HmsgInput core)) {w w' : ℝ≥0∞}
    (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') :
    candSumT core s E w n F ≤ candSumT core s E w' n' F' :=
  Finset.sum_le_sum fun RM _ => candT_mono core s E hw hn hF RM

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem instA_mono (s : FState core) (E : Finset (core.Y × HmsgInput core)) {w w' : ℝ≥0∞}
    (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') (I : Inst gp) :
    instA core s E w n F I ≤ instA core s E w' n' F' I :=
  (powSum_mono_g fun S _ => gI_mono core s hw hn hF I S).trans (powSum_mono_w hw _ _)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem avgA_mono (s : FState core) (E : Finset (core.Y × HmsgInput core)) {w w' : ℝ≥0∞}
    (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') :
    avgA core s E w n F ≤ avgA core s E w' n' F' := by
  unfold avgA
  gcongr with I
  exact instA_mono core s E hw hn hF I

/-! ### Monotonicity -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem ΦE_mono (s : FState core) (E : Finset (core.Y × HmsgInput core)) {b b' : Budget}
    (hb : b ≤ b') {w w' : ℝ≥0∞} (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') :
    ΦE core b s E w n F ≤ ΦE core b' s E w' n' F' := by
  unfold ΦE
  obtain ⟨-, h2, -, h4⟩ := hb
  have h2' : (b.grind : ℝ≥0∞) ≤ b'.grind := by exact_mod_cast h2
  have h4' : (b.target : ℝ≥0∞) ≤ b'.target := by exact_mod_cast h4
  have hF' : (F : ℝ≥0∞) ≤ F' := by exact_mod_cast hF
  gcongr
  · exact candSumT_mono core s E hw hn hF
  · exact avgA_mono core s E hw hn hF

omit [SampleableType (Bytes gp.params.m)] in
theorem nDraws_mono {b b' : Budget} (h : b ≤ b') : nDraws gp b ≤ nDraws gp b' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold nDraws Budget.reset Budget.target
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h3) h4

omit [SampleableType (Bytes gp.params.m)] in
theorem Fcnt_mono {b b' : Budget} (h : b ≤ b') : Fcnt gp b ≤ Fcnt gp b' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Fcnt Budget.hmsg Budget.target
  exact Nat.add_le_add h1 (Nat.mul_le_mul_left _ h4)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem wgt_mono {b b' : Budget} (h : b ≤ b') : wgt core b ≤ wgt core b' := by
  obtain ⟨-, -, -, h4⟩ := h
  unfold wgt
  have : (b.target : ℝ≥0∞) ≤ b'.target := by exact_mod_cast h4
  gcongr

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Φ_mono (b b' : Budget) (s : FState core) (h : b ≤ b') : Φ core b s ≤ Φ core b' s := by
  unfold Φ
  split_ifs with hf hfin
  · exact le_rfl
  · exact ΦE_mono core s _ h (wgt_mono core h) (nDraws_mono h) (Fcnt_mono h)
  · exact le_rfl

/-! ### Flags -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Φ_le_one_of_flag (b : Budget) {s : FState core} (h : s.flag = true) :
    Φ core b s ≤ 1 := (Φ_flag core b h).le

theorem roStep_flag (t : (hashSpec core).Domain) (s : FState core) (z)
    (hz : z ∈ support ((roStep core t).run s)) : z.2.flag = s.flag := by
  rw [roStep_run] at hz
  split at hz
  · rw [mem_support_pure_iff] at hz; subst hz; rfl
  · obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz; subst hz; rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem fAfterY_flag (M : HmsgInput core) (R : core.Y) (y : Dig gp) (cont) (s : FState core)
    (hcont : ∀ s' z, z ∈ support (cont.run s') → s'.flag = true → z.2.flag = true) (z)
    (hz : z ∈ support ((fAfterY core M R y cont).run s)) (hs : s.flag = true) : z.2.flag = true := by
  simp only [fAfterY, StateT.run_bind, StateT.run_get, pure_bind] at hz
  split at hz
  · simp only [StateT.run_bind, liftM_run_StateT', StateT.run_set, StateT.run_pure, bind_assoc,
      pure_bind] at hz
    obtain ⟨I', -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz; subst hz; exact hs
  · exact hcont s z hz hs

theorem fAfterR_flag (M : HmsgInput core) (R : core.Y) (cont) (s : FState core)
    (hcont : ∀ s' z, z ∈ support (cont.run s') → s'.flag = true → z.2.flag = true) (z)
    (hz : z ∈ support ((fAfterR core M R cont).run s)) (hs : s.flag = true) : z.2.flag = true := by
  simp only [fAfterR, StateT.run_bind] at hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  have hp' := roStep_flag core _ _ p hp
  exact fAfterY_flag core M R p.1 cont p.2 hcont z hz (hp'.trans hs)

theorem fLoop_flag (M : HmsgInput core) (W : core.W) :
    ∀ (fuel ctr : ℕ) (s : FState core) (z), z ∈ support ((fLoop core M W ctr fuel).run s) →
      s.flag = true → z.2.flag = true
  | 0, ctr, s, z, hz, hs => by
      simp only [fLoop, StateT.run_pure, mem_support_pure_iff] at hz; subst hz; exact hs
  | fuel + 1, ctr, s, z, hz, hs => by
      simp only [fLoop, StateT.run_bind] at hz
      obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have hp' := roStep_flag core _ _ p hp
      exact fAfterR_flag core M p.1 _ p.2 (fLoop_flag M W fuel (ctr + 1)) z hz (hp'.trans hs)

theorem fTarget_flag (M : HmsgInput core) (s : FState core) (z)
    (hz : z ∈ support ((fTarget core M).run s)) (hs : s.flag = true) : z.2.flag = true := by
  simp only [fTarget, StateT.run_bind,liftM_run_StateT', StateT.run_get,
    bind_assoc, pure_bind] at hz
  obtain ⟨W, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  split_ifs at hz
  · simp only [setFlag, StateT.run_bind, StateT.run_modify, pure_bind] at hz
    exact fLoop_flag core M W gp.params.L 0 _ z hz rfl
  · exact fLoop_flag core M W gp.params.L 0 s z hz hs

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem fReset_flag (s : FState core) (z) (hz : z ∈ support ((fReset core).run s))
    (hs : s.flag = true) : z.2.flag = true := by
  simp only [fReset, StateT.run_bind,liftM_run_StateT', StateT.run_modify,
    StateT.run_pure, bind_assoc, pure_bind] at hz
  obtain ⟨P, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rw [mem_support_pure_iff] at hz; subst hz; exact hs

theorem KF_flag (t : (advSpec core).Domain) (s : FState core) (z)
    (hz : z ∈ support ((KF core t).run s)) (hs : s.flag = true) : z.2.flag = true := by
  rcases t with (n | t) | (⟨⟩ | M)
  · simp only [KF, StateT.run_lift] at hz
    obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz; subst hz; exact hs
  · exact (roStep_flag core t s z hz).trans hs
  · exact fReset_flag core s z hz hs
  · exact fTarget_flag core M s z hz hs

/-- A flagged state has expected potential at most `1` after any query. -/
theorem expect_KF_flag (t : (advSpec core).Domain) (b : Budget) (s : FState core)
    (hs : s.flag = true) : expect ((KF core t).run s) (fun z => Φ core b z.2) ≤ 1 :=
  expect_le_of_le fun z hz => Φ_le_one_of_flag core b (KF_flag core t s z hz hs)

theorem expect_fLoop_flag (M : HmsgInput core) (W : core.W) (fuel ctr : ℕ) (b : Budget)
    (s : FState core) (hs : s.flag = true) :
    expect ((fLoop core M W ctr fuel).run s) (fun z => Φ core b z.2) ≤ 1 :=
  expect_le_of_le fun z hz => Φ_le_one_of_flag core b (fLoop_flag core M W fuel ctr s z hz hs)

/-! ### Winning states -/

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A fresh pair is a fresh triple. -/
theorem fresh3_of_fresh (Q : ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp)) (R : core.Y)
    (M : HmsgInput core) (y : Dig gp) (h : ∀ t ∈ Q, (t.1, t.2.1) ≠ (R, M)) : Fresh3 core Q (R, M) y :=
  fun hmem => h _ hmem rfl

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- A cached, pair-fresh, covered candidate has term at least `1`. -/
theorem one_le_candT (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ)
    (R : core.Y) (M : HmsgInput core) (y : Dig gp) (hc : s.cache (hIdx core R M) = some y)
    (hfresh : ∀ t ∈ s.Q, (t.1, t.2.1) ≠ (R, M)) (hcov : ITSRGRC.Covered (hmsgProblem core) s.Q y) :
    1 ≤ candT core s E w n F (R, M) := by
  unfold candT
  refine le_trans ?_ (le_powSum w _ _)
  rw [gC_of_some core s w n F (R, M) hc, ite_eq_left (fresh3_of_fresh core s.Q R M y hfresh), cind_empty,
    one_mul]
  refine le_trans (le_of_eq ?_) (term_le_Fterm _ _ _ _ _)
  exact (term_of_all_one qInst_le_one (σS_eq_one_of_covered core s ∅ y hcov) _ _).symm

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- A winning final state whose output pair is cached has potential at least `1`. -/
theorem one_le_Φ_of_wins (b : Budget) (z : (core.Y × HmsgInput core × Dig gp) × FState core)
    (hw : WinsAt z) (hc : z.2.cache (hIdx core z.1.1 z.1.2.1) = some z.1.2.2) :
    1 ≤ Φ core b z.2 := by
  unfold Φ
  split_ifs with hf hfin
  · exact le_rfl
  · obtain ⟨hfresh, hcov⟩ := hw
    unfold ΦE candSumT
    refine le_trans ?_ (le_add_right (le_add_right le_rfl))
    refine le_trans (one_le_candT core z.2 hfin.toFinset _ _ _ z.1.1 z.1.2.1 z.1.2.2 hc hfresh hcov)
      (Finset.single_le_sum (fun _ _ => zero_le) ?_)
    rw [mem_toFinset_hmsgSet, hc]
    rfl
  · exact le_rfl

end SphincsG.ITSR.ITSRGRC.Proof
