import SphincsG.ITSR.ITSRGRC.Proof.Union.PotInj

/-!
# Entries, weights and the invariant along the hidden-key game

Bookkeeping for the step inequalities of the potential (`PotSteps.lean`): how the entry set,
the hidden weights, the visible count and the invariant `PInv` change along each transition of
the hidden-key game, and the characterization of visibility under the invariant.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### Visibility under the invariant -/

/-- Known keys are distinct among the points of one message. -/
def KeyInj (d : HState core) : Prop :=
  ∀ (i j : ℕ) (p q : HPt gp core) (R : core.Y), d.pts[i]? = some p → d.pts[j]? = some q →
    p.key = some R → q.key = some R → p.M = q.M → i = j

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem PInv.keyInj {d : HState core} (hI : PInv d) : KeyInj d := hI.key_inj

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_eq_some_iff {d : HState core} (hinj : KeyInj d) (R : core.Y) (M : HmsgInput core)
    (y : Dig gp) :
    visDig d R M = some y ↔ d.cache (hIdx core R M) = some y ∨
      (d.cache (hIdx core R M) = none ∧ ∃ p ∈ d.pts, p.key = some R ∧ p.M = M ∧ p.y = y) := by
  unfold visDig
  rcases hc : d.cache (hIdx core R M) with _ | y'
  · simp only [reduceCtorEq, true_and, false_or]
    constructor
    · intro h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      have hqp := List.find?_some hq
      simp only [decide_eq_true_eq] at hqp
      exact ⟨q, List.mem_of_find?_eq_some hq, hqp.1, hqp.2, rfl⟩
    · rintro ⟨p, hp, hk, hM, rfl⟩
      obtain ⟨q, hqmem, hqk, hqM, hvis⟩ := visDig_of_pt hc hp hk hM
      unfold visDig at hvis
      rw [hc] at hvis
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hqmem
      have := hinj i j p q R hi hj hk hqk (hM.trans hqM.symm)
      subst this
      rw [hi] at hj
      obtain rfl := Option.some_injective _ hj
      exact hvis
  · simp only [Option.some.injEq, reduceCtorEq, false_and, or_false]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_eq_none_iff' (d : HState core) (R : core.Y) (M : HmsgInput core) :
    visDig d R M = none ↔ d.cache (hIdx core R M) = none ∧
      ∀ p ∈ d.pts, ¬ (p.key = some R ∧ p.M = M) :=
  visDig_eq_none_iff d R M

/-! ### The visible count -/

/-- The keys of the exposed points of message `M`. -/
def exposedKeys (d : HState core) (M : HmsgInput core) : Finset core.Y :=
  ((d.pts.filter fun p => decide (p.M = M)).filterMap HPt.key).toFinset

omit [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem usedKeys_subset (d : HState core) (hfin : (hmsgSet core d.cache).Finite) (M : HmsgInput core) :
    usedKeys d M ⊆ (hfin.toFinset.filter fun RM => RM.2 = M).image Prod.fst ∪ exposedKeys d M := by
  intro R hR
  simp only [usedKeys, Finset.mem_filter, Finset.mem_univ, true_and] at hR
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hR
  unfold visDig at hy
  rcases hc : d.cache (hIdx core R M) with _ | y'
  · rw [hc] at hy
    rw [Option.map_eq_some_iff] at hy
    obtain ⟨q, hq, -⟩ := hy
    have hqp := List.find?_some hq
    simp only [decide_eq_true_eq] at hqp
    refine Finset.mem_union_right _ ?_
    simp only [exposedKeys, List.mem_toFinset, List.mem_filterMap, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨q, ⟨List.mem_of_find?_eq_some hq, hqp.2⟩, hqp.1⟩
  · refine Finset.mem_union_left _ ?_
    simp only [Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, mem_hmsgSet]
    exact ⟨(R, M), ⟨by simp [hc], rfl⟩, rfl⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem card_exposedKeys_le (d : HState core) (M : HmsgInput core) :
    (exposedKeys d M).card ≤ (d.pts.filter fun p => p.key.isSome).length := by
  unfold exposedKeys
  refine (List.toFinset_card_le _).trans ?_
  refine (List.Sublist.length_le (List.Sublist.filterMap HPt.key List.filter_sublist)).trans ?_
  rw [List.length_filterMap_eq_countP, List.countP_eq_length_filter]

omit [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The number of used keys of a message is at most the visible count. -/
theorem card_usedKeys_le (d : HState core) (hfin : (hmsgSet core d.cache).Finite) (M : HmsgInput core) :
    (usedKeys d M).card ≤ visCnt d hfin := by
  refine (Finset.card_le_card (usedKeys_subset d hfin M)).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  unfold visCnt
  refine Nat.add_le_add ?_ (card_exposedKeys_le d M)
  exact Finset.card_image_le.trans (Finset.card_filter_le _ _)

omit [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The exposure probability is at most `cY`. -/
theorem inv_card_unusedKeys_le_cY (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite)
    (M : HmsgInput core) : ((unusedKeys d M).card : ℝ≥0∞)⁻¹ ≤ cY b d hfin := by
  unfold cY
  refine ENNReal.inv_le_inv.2 ?_
  have h1 : (unusedKeys d M).card = Fintype.card core.Y - (usedKeys d M).card := by
    unfold unusedKeys
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have h2 : (usedKeys d M).card ≤ cap b d hfin :=
    (card_usedKeys_le d hfin M).trans (by unfold cap; omega)
  rw [h1, cardY, Nat.card_eq_fintype_card, ← ENNReal.natCast_sub]
  exact_mod_cast Nat.sub_le_sub_left h2 _

/-! ### Entry sets along the transitions -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ents_congr {d d' : HState core} (hfin : (hmsgSet core d.cache).Finite)
    (hfin' : (hmsgSet core d'.cache).Finite) (hc : hmsgSet core d'.cache = hmsgSet core d.cache)
    (hl : d'.pts.length = d.pts.length) : ents d' hfin' = ents d hfin := by
  unfold ents
  rw [hl]
  congr 2
  ext RM
  simp [Set.Finite.mem_toFinset, hc]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem ents_cache_other (d : HState core) (hfin : (hmsgSet core d.cache).Finite)
    {t : (hashSpec core).Domain} (u : (hashSpec core).Range t) (ht : NotHmsg core t)
    (hfin' : (hmsgSet core (d.cache.cacheQuery t u)).Finite) :
    ents { d with cache := d.cache.cacheQuery t u } hfin' = ents d hfin :=
  ents_congr hfin hfin' (hmsgSet_cacheQuery_of_notHmsg core d.cache u ht) rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ents_setKey (d : HState core) (hfin : (hmsgSet core d.cache).Finite) (i : ℕ) (R : core.Y) :
    ents { d with pts := setKey d.pts i R } hfin = ents d hfin :=
  ents_congr (d := d) (d' := { d with pts := setKey d.pts i R }) hfin hfin rfl (by simp [setKey])

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem ents_fresh_pair (d : HState core) (hfin : (hmsgSet core d.cache).Finite) (R : core.Y)
    (M : HmsgInput core) (y : Dig gp)
    (hfin' : (hmsgSet core (d.cache.cacheQuery (hIdx core R M) y)).Finite) :
    ents { d with cache := d.cache.cacheQuery (hIdx core R M) y } hfin' =
      insert (.inl (R, M)) (ents d hfin) := by
  unfold ents
  simp only
  rw [toFinset_cacheQuery_hmsg core hfin hfin', Finset.map_insert, Finset.insert_union]
  rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ents_new_pt (d : HState core) (hfin : (hmsgSet core d.cache).Finite) (p : HPt gp core) :
    ents { d with pts := d.pts ++ [p] } hfin = insert (.inr d.pts.length) (ents d hfin) := by
  unfold ents
  simp only [List.length_append, List.length_singleton, Finset.range_add_one, Finset.map_insert]
  rw [Finset.union_insert]
  rfl

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem inl_notMem_ents (d : HState core) (hfin : (hmsgSet core d.cache).Finite) {R : core.Y}
    {M : HmsgInput core} (h : d.cache (hIdx core R M) = none) : (.inl (R, M) : Ent gp core) ∉ ents d hfin := by
  rw [inl_mem_ents]; simp [h]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem inr_length_notMem_ents (d : HState core) (hfin : (hmsgSet core d.cache).Finite) :
    (.inr d.pts.length : Ent gp core) ∉ ents d hfin := by
  rw [inr_mem_ents]; omega

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem finite_fresh_pair {d : HState core} (hfin : (hmsgSet core d.cache).Finite) (R : core.Y)
    (M : HmsgInput core) (y : Dig gp) : (hmsgSet core (d.cache.cacheQuery (hIdx core R M) y)).Finite :=
  (finite_cacheQuery_hmsg core R M y).2 hfin

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem finite_cache_other' {d : HState core} (hfin : (hmsgSet core d.cache).Finite)
    {t : (hashSpec core).Domain} (u : (hashSpec core).Range t) (ht : NotHmsg core t) :
    (hmsgSet core (d.cache.cacheQuery t u)).Finite :=
  (finite_cacheQuery_of_notHmsg core u ht).2 hfin

/-! ### Hidden weights along the transitions -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem isHid_inl (d : HState core) (RM : core.Y × HmsgInput core) : ¬ isHid d (.inl RM) := fun h => h

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem isHid_inr_iff (d : HState core) (i : ℕ) :
    isHid d (.inr i) ↔ ∃ p, d.pts[i]? = some p ∧ p.key = none := Iff.rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem wt_of_not_hid {d : HState core} {e : Ent gp core} (h : ¬ isHid d e) (ew : ℝ≥0∞) :
    wt ew d e = 1 := by
  unfold wt; rw [ite_eq_right h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem wt_of_hid {d : HState core} {e : Ent gp core} (h : isHid d e) (ew : ℝ≥0∞) :
    wt ew d e = ew := by
  unfold wt; rw [ite_eq_left h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem wt_le_one {d : HState core} (e : Ent gp core) {ew : ℝ≥0∞} (hew : ew ≤ 1) :
    wt ew d e ≤ 1 := by
  unfold wt; split_ifs <;> simp [hew]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Weights agree on entries whose hidden status agrees. -/
theorem wsum_wt_congr {d d' : HState core} (ew : ℝ≥0∞) (T : Table gp core) (E : Finset (Ent gp core))
    (h : ∀ e ∈ E, isHid d' e ↔ isHid d e) (w : ℝ≥0∞) (n F : ℕ) :
    wsum (wt ew d') T E w n F = wsum (wt ew d) T E w n F := by
  unfold wsum
  refine Finset.sum_congr rfl fun e he => ?_
  unfold wt
  rw [if_congr (h e he) rfl rfl]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Weights agree on entries whose hidden status agrees, except on an entry whose term is `0`. -/
theorem wsum_wt_congr_except {d d' : HState core} (ew : ℝ≥0∞) (T : Table gp core)
    (E : Finset (Ent gp core)) (e₀ : Ent gp core) (h : ∀ e ∈ E, e ≠ e₀ → (isHid d' e ↔ isHid d e))
    (w : ℝ≥0∞) (n F : ℕ) (h₀ : candTT T E w n F e₀ = 0) :
    wsum (wt ew d') T E w n F = wsum (wt ew d) T E w n F := by
  unfold wsum
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases he₀ : e = e₀
  · subst he₀; rw [h₀, mul_zero, mul_zero]
  · unfold wt
    rw [if_congr (h e he he₀) rfl rfl]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem isHid_setKey_ne (d : HState core) (i : ℕ) (R : core.Y) {e : Ent gp core} (he : e ≠ .inr i) :
    isHid { d with pts := setKey d.pts i R } e ↔ isHid d e := by
  rcases e with RM | j
  · exact Iff.rfl
  · have hij : i ≠ j := fun h => he (by rw [h])
    simp only [isHid, setKey, List.getElem?_modify_ne _ _ hij]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem not_isHid_setKey_self (d : HState core) (i : ℕ) (R : core.Y) {p : HPt gp core}
    (hp : d.pts[i]? = some p) : ¬ isHid { d with pts := setKey d.pts i R } (.inr i) := by
  rintro ⟨q, hq, hk⟩
  simp only [setKey, List.getElem?_modify_eq, hp, Option.map_eq_map, Option.map_some,
    Option.some.injEq] at hq
  subst hq
  cases hk

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem isHid_append_lt (d : HState core) (p : HPt gp core) {e : Ent gp core}
    (he : ∀ j, e = .inr j → j < d.pts.length) :
    isHid { d with pts := d.pts ++ [p] } e ↔ isHid d e := by
  rcases e with RM | j
  · exact Iff.rfl
  · simp only [isHid, List.getElem?_append_left (he j rfl)]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem isHid_append_self (d : HState core) (p : HPt gp core) :
    isHid { d with pts := d.pts ++ [p] } (.inr d.pts.length) ↔ p.key = none := by
  simp [isHid]

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem isHid_of_mem_ents {d : HState core} (hfin : (hmsgSet core d.cache).Finite) {e : Ent gp core}
    (he : e ∈ ents d hfin) : ∀ j, e = .inr j → j < d.pts.length := by
  rintro j rfl
  exact (inr_mem_ents d hfin j).1 he

/-! ### The visible count along the transitions -/

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem visCnt_cache_other (d : HState core) (hfin : (hmsgSet core d.cache).Finite)
    {t : (hashSpec core).Domain} (u : (hashSpec core).Range t) (ht : NotHmsg core t)
    (hfin' : (hmsgSet core (d.cache.cacheQuery t u)).Finite) :
    visCnt { d with cache := d.cache.cacheQuery t u } hfin' = visCnt d hfin := by
  unfold visCnt
  rw [toFinset_cacheQuery_of_notHmsg core ht hfin hfin']

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem visCnt_fresh_pair (d : HState core) (hfin : (hmsgSet core d.cache).Finite) {R : core.Y}
    {M : HmsgInput core} (hc : d.cache (hIdx core R M) = none) (y : Dig gp)
    (hfin' : (hmsgSet core (d.cache.cacheQuery (hIdx core R M) y)).Finite) :
    visCnt { d with cache := d.cache.cacheQuery (hIdx core R M) y } hfin' = visCnt d hfin + 1 := by
  unfold visCnt
  rw [toFinset_cacheQuery_hmsg core hfin hfin', Finset.card_insert_of_notMem (by
    rw [mem_toFinset_hmsgSet, hc]; simp)]
  ring

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visCnt_setKey (d : HState core) (hfin : (hmsgSet core d.cache).Finite) {i : ℕ} {p : HPt gp core}
    (hp : d.pts[i]? = some p) (hk : p.key = none) (R : core.Y) :
    visCnt { d with pts := setKey d.pts i R } hfin = visCnt d hfin + 1 := by
  unfold visCnt
  simp only [setKey]
  have hi : i < d.pts.length := (List.getElem?_eq_some_iff.1 hp).1
  have hpi : d.pts[i] = p := (List.getElem?_eq_some_iff.1 hp).2
  have : Inhabited (HPt gp core) := ⟨p⟩
  rw [List.modify_eq_set, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
    List.countP_set hi, hp]
  simp [hpi, hk]
  omega

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visCnt_append (d : HState core) (hfin : (hmsgSet core d.cache).Finite) (p : HPt gp core) :
    visCnt { d with pts := d.pts ++ [p] } hfin =
      visCnt d hfin + (if p.key.isSome then 1 else 0) := by
  unfold visCnt
  simp only [List.filter_append, List.length_append]
  rcases hk : p.key with _ | R <;> simp [hk]
  omega

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visCnt_setPrepQ (d : HState core) (hfin : (hmsgSet core d.cache).Finite)
    (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (Q) :
    visCnt { d with Prep := P, Q := Q } hfin = visCnt d hfin := rfl

/-! ### Hidden counts -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The number of hidden points of a message, as a count over the point list. -/
theorem length_hiddenIdx (pts : List (HPt gp core)) (M : HmsgInput core) :
    (hiddenIdx pts M).length = pts.countP fun p => decide (p.M = M ∧ p.hidden) := by
  unfold hiddenIdx
  induction pts using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
      rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
        List.length_append, List.countP_append]
      congr 1
      · rw [← ih]
        congr 1
        refine List.filter_congr fun i hi => ?_
        rw [List.mem_range] at hi
        rw [List.getElem?_append_left hi]
      · simp only [List.filter_singleton, List.getElem?_concat_length, List.countP_singleton,
          Option.some.injEq, exists_eq_left']
        split_ifs <;> simp_all

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem countP_hidden_pos (pts : List (HPt gp core)) {i : ℕ} {p : HPt gp core} (hp : pts[i]? = some p)
    (hk : p.key = none) : 0 < pts.countP fun q => decide (q.M = p.M ∧ q.hidden) :=
  List.countP_pos_iff.2 ⟨p, List.mem_of_getElem? hp, by simp [HPt.hidden, hk]⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem length_hiddenIdx_setKey_self (pts : List (HPt gp core)) {i : ℕ} {p : HPt gp core}
    (hp : pts[i]? = some p) (hk : p.key = none) (R : core.Y) :
    (hiddenIdx (setKey pts i R) p.M).length + 1 = (hiddenIdx pts p.M).length := by
  have hi : i < pts.length := (List.getElem?_eq_some_iff.1 hp).1
  have hpi : pts[i] = p := (List.getElem?_eq_some_iff.1 hp).2
  have : Inhabited (HPt gp core) := ⟨p⟩
  have hpos := countP_hidden_pos pts hp hk
  rw [length_hiddenIdx, length_hiddenIdx, setKey, List.modify_eq_set, List.countP_set hi, hp,
    Option.getD_some, hpi]
  simp only [HPt.hidden, hk, and_true, decide_true, reduceCtorEq, and_false, decide_false,
    Bool.false_eq_true, ite_false, add_zero, ite_true]
  simp only [HPt.hidden] at hpos
  omega

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem length_hiddenIdx_setKey_other (pts : List (HPt gp core)) {i : ℕ} {p : HPt gp core}
    (hp : pts[i]? = some p) (R : core.Y) {M : HmsgInput core} (hM : p.M ≠ M) :
    (hiddenIdx (setKey pts i R) M).length = (hiddenIdx pts M).length := by
  have hi : i < pts.length := (List.getElem?_eq_some_iff.1 hp).1
  have hpi : pts[i] = p := (List.getElem?_eq_some_iff.1 hp).2
  have : Inhabited (HPt gp core) := ⟨p⟩
  rw [length_hiddenIdx, length_hiddenIdx, setKey, List.modify_eq_set, List.countP_set hi, hp,
    Option.getD_some, hpi]
  simp [hM]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem length_hiddenIdx_append (pts : List (HPt gp core)) (p : HPt gp core) (M : HmsgInput core) :
    (hiddenIdx (pts ++ [p]) M).length =
      (hiddenIdx pts M).length + (if p.M = M ∧ p.key = none then 1 else 0) := by
  rw [length_hiddenIdx, length_hiddenIdx, List.countP_append, List.countP_singleton]
  simp only [HPt.hidden]
  by_cases h : p.M = M ∧ p.key = none <;> simp [h]

/-! ### Visibility along the transitions -/

/-- `find?` ignores a modification at a position where the predicate stays false. -/
theorem find?_modify_of_false {α : Type} (P : α → Bool) (f : α → α) :
    ∀ (l : List α) (i : ℕ), (∀ h : i < l.length, P l[i] = false ∧ P (f l[i]) = false) →
      (l.modify i f).find? P = l.find? P
  | [], i, _ => by simp
  | a :: l, 0, h => by
      have := h (by simp)
      simp only [List.getElem_cons_zero] at this
      rw [List.modify_zero_cons, List.find?_cons_of_neg (by simp [this.2]),
        List.find?_cons_of_neg (by simp [this.1])]
  | a :: l, i + 1, h => by
      rw [List.modify_succ_cons]
      by_cases hPa : P a = true
      · rw [List.find?_cons_of_pos hPa, List.find?_cons_of_pos hPa]
      · rw [List.find?_cons_of_neg hPa, List.find?_cons_of_neg hPa]
        exact find?_modify_of_false P f l i fun hi => by
          have := h (by simp; omega)
          simpa using this

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_cache_other (d : HState core) {t : (hashSpec core).Domain} (u : (hashSpec core).Range t)
    (ht : NotHmsg core t) (R : core.Y) (M : HmsgInput core) :
    visDig { d with cache := d.cache.cacheQuery t u } R M = visDig d R M := by
  unfold visDig
  simp only
  rw [QueryCache.cacheQuery_of_ne _ _ (ht R M).symm]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem visDig_fresh_pair (d : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp)
    (R' : core.Y) (M' : HmsgInput core) :
    visDig { d with cache := d.cache.cacheQuery (hIdx core R M) y } R' M' =
      if (R', M') = (R, M) then some y else visDig d R' M' := by
  unfold visDig
  simp only
  by_cases h : (R', M') = (R, M)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [QueryCache.cacheQuery_self]
  · rw [ite_eq_right h, QueryCache.cacheQuery_of_ne _ _ fun h' => h ((hIdx_inj core).1 h')]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_setKey (d : HState core) {i : ℕ} {p : HPt gp core} (hp : d.pts[i]? = some p)
    (hk : p.key = none) (R : core.Y) (R' : core.Y) (M' : HmsgInput core) (hne : ¬ (R' = R ∧ M' = p.M)) :
    visDig { d with pts := setKey d.pts i R } R' M' = visDig d R' M' := by
  unfold visDig
  rcases hc : d.cache (hIdx core R' M') with _ | y
  · simp only
    congr 1
    unfold setKey
    refine find?_modify_of_false _ _ d.pts i fun hi => ?_
    have hpi : d.pts[i] = p := (List.getElem?_eq_some_iff.1 hp).2
    rw [hpi]
    simp only [hk, reduceCtorEq, false_and, decide_false, Option.some.injEq, true_and]
    rw [decide_eq_false_iff_not]
    exact fun h => hne ⟨h.1.symm, h.2.symm⟩
  · rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The exposed point is visible at its key. -/
theorem visDig_setKey_self_isSome (d : HState core) {i : ℕ} {p : HPt gp core} (hp : d.pts[i]? = some p)
    (R : core.Y) (hc : d.cache (hIdx core R p.M) = none) :
    (visDig { d with pts := setKey d.pts i R } R p.M).isSome := by
  unfold visDig
  simp only [hc, Option.isSome_map, List.find?_isSome]
  refine ⟨{ p with key := some R }, ?_, by simp⟩
  exact List.mem_of_getElem? (i := i) (by rw [setKey, List.getElem?_modify_eq, hp]; rfl)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_append_key (d : HState core) (p : HPt gp core) (R' : core.Y) (M' : HmsgInput core)
    (hne : visDig d R' M' = none → ¬ (p.key = some R' ∧ p.M = M')) :
    visDig { d with pts := d.pts ++ [p] } R' M' = visDig d R' M' := by
  unfold visDig
  rcases hc : d.cache (hIdx core R' M') with _ | y
  · show Option.map HPt.y ((d.pts ++ [p]).find? _) = Option.map HPt.y (d.pts.find? _)
    rw [List.find?_append, List.find?_singleton]
    rcases hf : d.pts.find? (fun q => decide (q.key = some R' ∧ q.M = M')) with _ | q
    · have hne' : ¬ (p.key = some R' ∧ p.M = M') := hne (by unfold visDig; rw [hc, hf]; rfl)
      simp [hne']
    · rw [hf]; rfl
  · rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_append_self (d : HState core) (p : HPt gp core) {R : core.Y} (hk : p.key = some R)
    (hv : visDig d R p.M = none) :
    visDig { d with pts := d.pts ++ [p] } R p.M = some p.y := by
  obtain ⟨hc, hno⟩ := (visDig_eq_none_iff d R p.M).1 hv
  unfold visDig
  simp only [hc, List.find?_append]
  rw [List.find?_eq_none.2 (by
    intro q hq; simp only [decide_eq_true_eq]; exact hno q hq)]
  simp [hk]

/-! ### Used keys along the transitions -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem usedKeys_congr {d d' : HState core} (M : HmsgInput core)
    (h : ∀ R, visDig d' R M = visDig d R M) : usedKeys d' M = usedKeys d M := by
  unfold usedKeys
  congr 1
  funext R
  rw [h R]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem usedKeys_insert_of {d d' : HState core} (M : HmsgInput core) (R : core.Y)
    (h : ∀ R', R' ≠ R → visDig d' R' M = visDig d R' M) (hR : (visDig d' R M).isSome) :
    usedKeys d' M = insert R (usedKeys d M) := by
  unfold usedKeys
  ext R'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hR' : R' = R
  · subst hR'; simp [hR]
  · rw [h R' hR']; simp [hR']

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem card_unusedKeys_insert {d d' : HState core} (M : HmsgInput core) {R : core.Y}
    (h : usedKeys d' M = insert R (usedKeys d M)) (hR : visDig d R M = none) :
    (unusedKeys d' M).card + 1 = (unusedKeys d M).card := by
  unfold unusedKeys
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem (by
      simp [usedKeys, hR])]
  have : (usedKeys d M).card < Finset.card Finset.univ :=
    Finset.card_lt_card (Finset.ssubset_iff.2 ⟨R, by simp [usedKeys, hR], Finset.subset_univ _⟩)
  omega

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem card_unusedKeys_congr {d d' : HState core} (M : HmsgInput core)
    (h : usedKeys d' M = usedKeys d M) : (unusedKeys d' M).card = (unusedKeys d M).card := by
  unfold unusedKeys; rw [h]

/-! ### The invariant along the transitions -/

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem pinv_cache_other {d : HState core} (hI : PInv d) {t : (hashSpec core).Domain}
    (u : (hashSpec core).Range t) (ht : NotHmsg core t) :
    PInv { d with cache := d.cache.cacheQuery t u } where
  key_cache := fun p hp R hk => by
    simp only
    rw [QueryCache.cacheQuery_of_ne _ _ (ht R p.M).symm]
    exact hI.key_cache p hp R hk
  key_inj := hI.key_inj
  rec_vis := fun t' ht' => by
    rw [visDig_cache_other d u ht]
    exact hI.rec_vis t' ht'
  hid_le := fun M => by
    rw [card_unusedKeys_congr M (usedKeys_congr M fun R => visDig_cache_other d u ht R M)]
    exact hI.hid_le M

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem pinv_setPrep {d : HState core} (hI : PInv d) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    PInv { d with Prep := P } where
  key_cache := hI.key_cache
  key_inj := hI.key_inj
  rec_vis := hI.rec_vis
  hid_le := hI.hid_le

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem pinv_seeds {d : HState core} (hI : PInv d) (G : Finset core.W) (n : ℕ) (b : Bool) :
    PInv { d with gseeds := G, tcount := n, bad := b } where
  key_cache := hI.key_cache
  key_inj := hI.key_inj
  rec_vis := hI.rec_vis
  hid_le := hI.hid_le

omit [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A fresh pair at an unused key, with room among the unused keys. -/
theorem pinv_fresh_pair {d : HState core} (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (hv : visDig d R M = none) (hlt : (hiddenIdx d.pts M).length < (unusedKeys d M).card) (y : Dig gp) :
    PInv { d with cache := d.cache.cacheQuery (hIdx core R M) y } where
  key_cache := fun p hp R' hk => by
    simp only
    obtain ⟨-, hno⟩ := (visDig_eq_none_iff d R M).1 hv
    rw [QueryCache.cacheQuery_of_ne _ _ fun h => ?_]
    · exact hI.key_cache p hp R' hk
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hIdx_inj core).1 h)
      exact hno p hp ⟨hk, rfl⟩
  key_inj := hI.key_inj
  rec_vis := fun t' ht' => by
    obtain ⟨R', M', y'⟩ := t'
    rw [visDig_fresh_pair]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact absurd ht' (notMem_Q_of_visDig_none d hI hv y')
    · exact hI.rec_vis (R', M', y') ht'
  hid_le := fun M' => by
    show (hiddenIdx d.pts M').length ≤ _
    by_cases hM : M' = M
    · subst hM
      have hused : usedKeys { d with cache := d.cache.cacheQuery (hIdx core R M') y } M' =
          insert R (usedKeys d M') :=
        usedKeys_insert_of M' R (fun R' hR' => by rw [visDig_fresh_pair, ite_eq_right (by simp [hR'])])
          (by rw [visDig_fresh_pair, ite_eq_left rfl]; rfl)
      have := card_unusedKeys_insert M' hused hv
      omega
    · exact le_of_le_of_eq (hI.hid_le M') (card_unusedKeys_congr M' (usedKeys_congr M' fun R' => by
        rw [visDig_fresh_pair, ite_eq_right (by simp [hM])])).symm

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- Exposing a hidden point at an unused key. -/
theorem pinv_expose {d : HState core} (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (hv : visDig d R M = none) {i : ℕ} {p : HPt gp core} (hp : d.pts[i]? = some p) (hM : p.M = M)
    (hk : p.key = none) : PInv { d with pts := setKey d.pts i R } := by
  obtain ⟨hc, hno⟩ := (visDig_eq_none_iff d R M).1 hv
  have hi : i < d.pts.length := (List.getElem?_eq_some_iff.1 hp).1
  have : Inhabited (HPt gp core) := ⟨p⟩
  have hset : setKey d.pts i R = d.pts.set i { p with key := some R } := by
    rw [setKey, List.modify_eq_set, hp, Option.getD_some]
  have hget_self : (setKey d.pts i R)[i]? = some { p with key := some R } := by
    rw [setKey, List.getElem?_modify_eq, hp]; rfl
  have hget_ne : ∀ j, i ≠ j → (setKey d.pts i R)[j]? = d.pts[j]? := fun j hij => by
    rw [setKey, List.getElem?_modify_ne _ _ hij]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq R' hk'
    simp only at hq ⊢
    rw [hset] at hq
    rcases List.mem_or_eq_of_mem_set hq with hq | rfl
    · exact hI.key_cache q hq R' hk'
    · simp only [Option.some.injEq] at hk'
      subst hk'
      show d.cache (hIdx core _ p.M) = none
      rw [hM]; exact hc
  · intro i' j' q q' R' hq hq' hk1 hk2 hMq
    simp only at hq hq'
    by_cases hi' : i = i' <;> by_cases hj' : i = j'
    · omega
    · subst hi'
      rw [hget_self] at hq
      rw [hget_ne j' hj'] at hq'
      simp only [Option.some.injEq] at hq
      subst hq
      simp only [Option.some.injEq] at hk1
      subst hk1
      exact absurd (hno q' (List.mem_of_getElem? hq') ⟨hk2, hMq ▸ hM⟩) id
    · subst hj'
      rw [hget_self] at hq'
      rw [hget_ne i' hi'] at hq
      simp only [Option.some.injEq] at hq'
      subst hq'
      simp only [Option.some.injEq] at hk2
      subst hk2
      exact absurd (hno q (List.mem_of_getElem? hq) ⟨hk1, hMq.symm ▸ hM⟩) id
    · rw [hget_ne i' hi'] at hq
      rw [hget_ne j' hj'] at hq'
      exact hI.key_inj i' j' q q' R' hq hq' hk1 hk2 hMq
  · intro t' ht'
    obtain ⟨R', M', y'⟩ := t'
    rw [visDig_setKey d hp hk R]
    · exact hI.rec_vis (R', M', y') ht'
    · rintro ⟨rfl, rfl⟩
      exact notMem_Q_of_visDig_none d hI hv y' (hM ▸ ht')
  · intro M'
    show (hiddenIdx (setKey d.pts i R) M').length ≤ _
    by_cases hMM : M' = M
    · subst hMM
      have hused : usedKeys { d with pts := setKey d.pts i R } M' = insert R (usedKeys d M') :=
        usedKeys_insert_of M' R (fun R' hR' => visDig_setKey d hp hk R R' M' fun h => hR' h.1)
          (hM ▸ visDig_setKey_self_isSome d hp R (hM ▸ hc))
      have h1 := card_unusedKeys_insert M' hused hv
      have h2 := length_hiddenIdx_setKey_self d.pts hp hk R
      rw [hM] at h2
      have h3 := hI.hid_le M'
      omega
    · rw [length_hiddenIdx_setKey_other d.pts hp R (fun h => hMM (hM ▸ h).symm)]
      exact le_of_le_of_eq (hI.hid_le M') (card_unusedKeys_congr M' (usedKeys_congr M' fun R' =>
        visDig_setKey d hp hk R R' M' fun h => hMM (h.2.trans hM))).symm

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- Recording a target that is visible with its digest keeps the invariant (the state changes only
in `Prep` and `Q`). -/
theorem pinv_record {d : HState core} (hI : PInv d) (P : ITSRGRC.Prepared (Inst gp) gp.params.B)
    (t : ITSRGRC.Target core.Y (HmsgInput core) (Dig gp)) (ht : visDig d t.1 t.2.1 = some t.2.2) :
    PInv { d with Prep := P, Q := d.Q ++ [t] } where
  key_cache := hI.key_cache
  key_inj := hI.key_inj
  rec_vis := fun t' ht' => by
    simp only [List.mem_append, List.mem_singleton] at ht'
    rcases ht' with ht' | rfl
    · exact hI.rec_vis t' ht'
    · exact ht
  hid_le := hI.hid_le

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A hit on a hidden point at an unused key: exposure, then recording. -/
theorem pinv_hit_hidden {d : HState core} (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (hv : visDig d R M = none) {i : ℕ} {p : HPt gp core} (hp : d.pts[i]? = some p) (hM : p.M = M)
    (hk : p.key = none) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    PInv { d with Prep := P, Q := d.Q ++ [(R, M, p.y)], pts := setKey d.pts i R } := by
  have h1 := pinv_expose hI hv hp hM hk
  have h2 := pinv_record h1 P (R, M, p.y) (by
    show visDig { d with pts := setKey d.pts i R } R M = some p.y
    have := visDig_pt_eq { d with pts := setKey d.pts i R } h1 (i := i) (p := { p with key := some R })
      (by rw [setKey, List.getElem?_modify_eq, hp]; rfl) rfl
    simpa [hM] using this)
  exact h2

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A fresh hit: a new point with a known key, then recording. -/
theorem pinv_hit_fresh {d : HState core} (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (hv : visDig d R M = none) (hlt : (hiddenIdx d.pts M).length < (unusedKeys d M).card) (y : Dig gp)
    (P : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    PInv { d with Prep := P, Q := d.Q ++ [(R, M, y)], pts := d.pts ++ [(⟨M, y, some R⟩ : HPt gp core)] } := by
  obtain ⟨hc, hno⟩ := (visDig_eq_none_iff d R M).1 hv
  have h1 : PInv { d with pts := d.pts ++ [(⟨M, y, some R⟩ : HPt gp core)] } := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq R' hk'
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hI.key_cache q hq R' hk'
      · simp only [Option.some.injEq] at hk'
        subst hk'
        exact hc
    · intro i' j' q q' R' hq hq' hk1 hk2 hMq
      simp only at hq hq'
      rw [List.getElem?_append] at hq hq'
      split_ifs at hq hq' with hi' hj'
      · exact hI.key_inj i' j' q q' R' hq hq' hk1 hk2 hMq
      · -- `j'` is the new point
        rw [List.getElem?_singleton] at hq'
        by_cases h0 : j' - d.pts.length = 0
        · rw [ite_eq_left h0] at hq'
          obtain rfl := Option.some_injective _ hq'
          simp only [Option.some.injEq] at hk2
          subst hk2
          exact absurd (hno q (List.mem_of_getElem? hq) ⟨hk1, hMq⟩) id
        · rw [ite_eq_right h0] at hq'; cases hq'
      · rw [List.getElem?_singleton] at hq
        by_cases h0 : i' - d.pts.length = 0
        · rw [ite_eq_left h0] at hq
          obtain rfl := Option.some_injective _ hq
          simp only [Option.some.injEq] at hk1
          subst hk1
          exact absurd (hno q' (List.mem_of_getElem? hq') ⟨hk2, hMq.symm⟩) id
        · rw [ite_eq_right h0] at hq; cases hq
      · rw [List.getElem?_singleton] at hq hq'
        by_cases h0 : i' - d.pts.length = 0
        · by_cases h0' : j' - d.pts.length = 0
          · omega
          · rw [ite_eq_right h0'] at hq'; cases hq'
        · rw [ite_eq_right h0] at hq; cases hq
    · intro t' ht'
      obtain ⟨R', M', y'⟩ := t'
      rw [visDig_append_key d _ R' M' (fun hv' h => by
        obtain ⟨h1, h2⟩ := h
        simp only [Option.some.injEq] at h1 h2
        subst h1; subst h2
        exact notMem_Q_of_visDig_none d hI hv' y' ht')]
      exact hI.rec_vis (R', M', y') ht'
    · intro M'
      show (hiddenIdx (d.pts ++ [(⟨M, y, some R⟩ : HPt gp core)]) M').length ≤ _
      rw [length_hiddenIdx_append]
      simp only [reduceCtorEq, and_false, ite_false, add_zero]
      by_cases hM : M' = M
      · subst hM
        have hused : usedKeys { d with pts := d.pts ++ [(⟨M', y, some R⟩ : HPt gp core)] } M' =
            insert R (usedKeys d M') :=
          usedKeys_insert_of M' R (fun R' hR' => visDig_append_key d _ R' M' fun _ h => hR' (by
            have h1 := h.1
            simp only [Option.some.injEq] at h1
            exact h1.symm)) (by rw [visDig_append_self d _ rfl hv]; rfl)
        have := card_unusedKeys_insert M' hused hv
        omega
      · exact le_of_le_of_eq (hI.hid_le M') (card_unusedKeys_congr M' (usedKeys_congr M' fun R' =>
          visDig_append_key d _ R' M' fun _ h => hM (by simpa using h.2.symm))).symm
  exact pinv_record h1 P (R, M, y) (visDig_append_self d _ rfl hv)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A fresh miss: a new hidden point. -/
theorem pinv_miss_fresh {d : HState core} (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (_hv : visDig d R M = none) (hlt : (hiddenIdx d.pts M).length < (unusedKeys d M).card) (y : Dig gp) :
    PInv { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq R' hk'
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hI.key_cache q hq R' hk'
    · cases hk'
  · intro i' j' q q' R' hq hq' hk1 hk2 hMq
    simp only at hq hq'
    rw [List.getElem?_append] at hq hq'
    split_ifs at hq hq' with hi' hj'
    · exact hI.key_inj i' j' q q' R' hq hq' hk1 hk2 hMq
    · rw [List.getElem?_singleton] at hq'
      by_cases h0 : j' - d.pts.length = 0
      · rw [ite_eq_left h0] at hq'
        obtain rfl := Option.some_injective _ hq'
        cases hk2
      · rw [ite_eq_right h0] at hq'; cases hq'
    · rw [List.getElem?_singleton] at hq
      by_cases h0 : i' - d.pts.length = 0
      · rw [ite_eq_left h0] at hq
        obtain rfl := Option.some_injective _ hq
        cases hk1
      · rw [ite_eq_right h0] at hq; cases hq
    · rw [List.getElem?_singleton] at hq hq'
      by_cases h0 : i' - d.pts.length = 0
      · by_cases h0' : j' - d.pts.length = 0
        · omega
        · rw [ite_eq_right h0'] at hq'; cases hq'
      · rw [ite_eq_right h0] at hq; cases hq
  · intro t' ht'
    obtain ⟨R', M', y'⟩ := t'
    rw [visDig_append_key d _ R' M' (fun _ h => by simp at h)]
    exact hI.rec_vis (R', M', y') ht'
  · intro M'
    show (hiddenIdx (d.pts ++ [(⟨M, y, none⟩ : HPt gp core)]) M').length ≤ _
    rw [length_hiddenIdx_append]
    have hcard : (unusedKeys { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] } M').card =
        (unusedKeys d M').card :=
      card_unusedKeys_congr M' (usedKeys_congr M' fun R' => visDig_append_key d _ R' M' fun _ h => by
        simp at h)
    rw [hcard]
    by_cases hM : M = M'
    · subst hM
      rw [ite_eq_left ⟨rfl, rfl⟩]
      omega
    · rw [ite_eq_right (fun h => hM h.1), add_zero]
      exact hI.hid_le M'

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- The initial state satisfies the invariant. -/
theorem pinv_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) : PInv (initH core Prep₀) where
  key_cache := fun p hp => by simp [initH] at hp
  key_inj := fun i j p q R hp => by simp [initH] at hp
  rec_vis := fun t ht => by simp [initH] at ht
  hid_le := fun M => by simp [initH, hiddenIdx]

end SphincsG.ITSR.ITSRGRC.Proof.Union
