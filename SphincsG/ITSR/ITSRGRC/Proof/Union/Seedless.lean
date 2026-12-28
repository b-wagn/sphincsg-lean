import SphincsG.ITSR.ITSRGRC.Proof.Union.Real
import SphincsG.ITSR.ITSRGRC.Proof.Union.Kernel
import SphincsG.ITSR.ITSRGRC.Proof.Rom.Steps

/-!
# The seedless game, and the hop from the real game

The *seedless* game `KS` is the booked real game `KB` (`Real.lean`) with the targets' grinding
randomizers drawn uniformly instead of through `H^grind`, so that the cache holds no `H^grind`
entries at the targets' seeds, and with the two seed coincidences turned into deviations: an
adversary `H^grind` query on a target's seed, and a target seed already queried or used, raise
the bad flag; after it the game is in garbage mode.

Until the bad flag, `KS` on the *stripped* state (the targets' `H^grind` entries removed) has
the law of `KB` followed by stripping: this is a deterministic kernel (`stripB`), and
`probEvent_le_kernel_untilBad'` gives

  `Pr[win | KB] ≤ Pr[win ∧ ¬bad | KS] + Pr[bad | KS]`

(`winsB_le_seedless`). The invariant of the real side is that the cache has `H^grind` entries
only at seeds in the book.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### Stripping the targets' grind entries -/

variable {core}

/-- Remove the `H^grind` entries at the seeds of `T`. -/
def strip (T : Finset core.W) (c : Cache core) : Cache core :=
  QueryCache.ofFn fun t =>
    match t with
    | .inr p => if p.1 ∈ T then none else c (.inr p)
    | .inl q => c (.inl q)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem strip_inl (T : Finset core.W) (c : Cache core) (q) : strip T c (.inl q) = c (.inl q) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem strip_gIdx (T : Finset core.W) (c : Cache core) (W : core.W) (ctr : ℕ) :
    strip T c (gIdx core W ctr) = if W ∈ T then none else c (gIdx core W ctr) := rfl

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem strip_cacheQuery_inl (T : Finset core.W) (c : Cache core) (q) (u) :
    strip T (c.cacheQuery (.inl q) u) = (strip T c).cacheQuery (.inl q) u := by
  ext t
  rcases t with q' | p
  · by_cases h : q' = q
    · subst h; simp [strip]
    · have h' : (Sum.inl q' : (hashSpec core).Domain) ≠ .inl q := fun h'' => h (Sum.inl.inj h'')
      simp [strip, QueryCache.cacheQuery_of_ne _ _ h']
  · have h' : (Sum.inr p : (hashSpec core).Domain) ≠ .inl q := Sum.inr_ne_inl
    simp [strip]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem strip_cacheQuery_gIdx_mem {T : Finset core.W} {W : core.W} (hW : W ∈ T) (c : Cache core)
    (ctr : ℕ) (u : core.Y) :
    strip T (c.cacheQuery (gIdx core W ctr) u) = strip T c := by
  ext t
  rcases t with q | p
  · simp [strip]
  · by_cases h : p = (W, ctr)
    · subst h; simp [strip, hW]
    · have h' : (Sum.inr p : (hashSpec core).Domain) ≠ gIdx core W ctr :=
        fun h'' => h (Sum.inr.inj h'')
      simp [strip, QueryCache.cacheQuery_of_ne _ _ h']

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem strip_cacheQuery_gIdx_notMem {T : Finset core.W} {W : core.W} (hW : W ∉ T)
    (c : Cache core) (ctr : ℕ) (u : core.Y) :
    strip T (c.cacheQuery (gIdx core W ctr) u) = (strip T c).cacheQuery (gIdx core W ctr) u := by
  ext t
  rcases t with q | p
  · simp [strip]
  · by_cases h : p = (W, ctr)
    · subst h; simp [strip, hW]
    · have h' : (Sum.inr p : (hashSpec core).Domain) ≠ gIdx core W ctr :=
        fun h'' => h (Sum.inr.inj h'')
      simp [strip, QueryCache.cacheQuery_of_ne _ _ h']

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Stripping one more seed without entries changes nothing. -/
theorem strip_insert_of_none {T : Finset core.W} {W : core.W} {c : Cache core}
    (h : ∀ ctr, c (gIdx core W ctr) = none) : strip (insert W T) c = strip T c := by
  ext t
  rcases t with q | ⟨W', ctr⟩
  · rfl
  · simp only [strip, QueryCache.ofFn_apply, Finset.mem_insert]
    by_cases hW : W' = W
    · subst hW; simp [h ctr]
    · simp [hW]

/-- Stripping, on `FState`. -/
def stripF (T : Finset core.W) (s : FState core) : FState core :=
  { s with cache := strip T s.cache }

/-- The stripped booked state. -/
def stripB (s : BState core) : BState core :=
  ({ s.1 with cache := strip s.2.tseeds s.1.cache }, s.2)

/-- The real-side invariant: `H^grind` entries only at booked seeds. -/
def InvA (s : BState core) : Prop :=
  ∀ W ctr, (s.1.cache (gIdx core W ctr)).isSome → W ∈ s.2.gseeds ∨ W ∈ s.2.tseeds

variable (core)

/-! ### The seedless game -/

/-- The seedless grinding loop: fresh uniform randomizers. -/
noncomputable def sLoop (M : HmsgInput core) :
    ℕ → StateT (FState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B))
  | 0 => pure none
  | fuel + 1 => do
      let R ← ($ᵗ core.Y : ProbComp _)
      fAfterR core M R (sLoop M fuel)

/-- The seedless handler before the bad check. -/
noncomputable def KS₀ : QueryImpl (advSpec core) (StateT (BState core) ProbComp)
  | .inl (.inl n) => StateT.lift (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inl (.inr (.inl (.hmsg R pk root m))) => liftL (roStep core (hIdx core R (pk, root, m)))
  | .inl (.inr (.inl (.thash pk a xs))) => liftL (roStep core (.inl (.thash pk a xs)))
  | .inl (.inr (.inr (W, ctr))) => do
      let s ← get
      if W ∈ s.2.tseeds then do
        set (s.1, { s.2 with gseeds := insert W s.2.gseeds, bad := true })
        StateT.lift ($ᵗ core.Y : ProbComp _)
      else do
        set (s.1, { s.2 with gseeds := insert W s.2.gseeds })
        liftL (roStep core (gIdx core W ctr))
  | .inr (.inl ()) => liftL (fReset core)
  | .inr (.inr M) => do
      let W ← ($ᵗ core.W : ProbComp _)
      let s ← get
      if W ∈ s.2.gseeds ∨ W ∈ s.2.tseeds then do
        set (s.1, { s.2 with bad := true })
        pure none
      else do
        set (s.1, { s.2 with tseeds := insert W s.2.tseeds })
        liftL (sLoop core M gp.params.L)

/-- **The seedless handler.** -/
noncomputable def KS : QueryImpl (advSpec core) (StateT (BState core) ProbComp) := fun t => do
  let s ← get
  if s.2.bad then garbage core t else KS₀ core t

omit [Fintype core.Y] [Fintype core.W] in
theorem KS_run_bad (t : (advSpec core).Domain) {s : BState core} (hs : s.2.bad = true) :
    (KS core t).run s = (garbage core t).run s := by
  simp [KS, StateT.run_bind, StateT.run_get, hs]

omit [Fintype core.Y] [Fintype core.W] in
theorem KS_run_good (t : (advSpec core).Domain) {s : BState core} (hs : s.2.bad = false) :
    (KS core t).run s = (KS₀ core t).run s := by
  simp [KS, StateT.run_bind, StateT.run_get, hs]

omit [Fintype core.Y] [Fintype core.W] in
/-- The bad flag is absorbing for `KS`. -/
theorem KS_bad_mono (t : (advSpec core).Domain) (s : BState core) (hs : s.2.bad = true) (z)
    (hz : z ∈ support ((KS core t).run s)) : z.2.2.bad = true := by
  rw [KS_run_bad core t hs] at hz
  rw [garbage_support core t s z hz]; exact hs

/-! ### Support lemmas for the real side -/

omit [Fintype core.Y] [Fintype core.W] in
theorem roStep_support_cache (t : (hashSpec core).Domain) (s : FState core) (z)
    (hz : z ∈ support ((roStep core t).run s)) :
    z.2.Prep = s.Prep ∧ z.2.Q = s.Q ∧ z.2.flag = s.flag ∧
      ∀ t', t' ≠ t → z.2.cache t' = s.cache t' := by
  rw [roStep_run] at hz
  split at hz
  · rw [mem_support_pure_iff] at hz; subst hz; exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz; subst hz
    exact ⟨rfl, rfl, rfl, fun t' ht' => QueryCache.cacheQuery_of_ne _ _ ht'⟩

omit [Fintype core.Y] [Fintype core.W] in
/-- The grind entries a state of the real loop can gain are at the loop's seed. -/
theorem fLoop_support_grind (M : HmsgInput core) (W : core.W) :
    ∀ (fuel ctr : ℕ) (s : FState core) (z), z ∈ support ((fLoop core M W ctr fuel).run s) →
      ∀ W' ctr', W' ≠ W → z.2.cache (gIdx core W' ctr') = s.cache (gIdx core W' ctr')
  | 0, ctr, s, z, hz => by
      simp only [fLoop, StateT.run_pure, mem_support_pure_iff] at hz; subst hz
      exact fun _ _ _ => rfl
  | fuel + 1, ctr, s, z, hz => by
      intro W' ctr' hW'
      simp only [fLoop, StateT.run_bind] at hz
      obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have h1 := (roStep_support_cache core _ s p hp).2.2.2 (gIdx core W' ctr')
        (fun h => hW' ((gIdx_inj core).1 h).1)
      -- `fAfterR`: an `H_msg` step then `fAfterY`
      simp only [fAfterR, StateT.run_bind] at hz
      obtain ⟨q, hq, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have h2 := (roStep_support_cache core _ p.2 q hq).2.2.2 (gIdx core W' ctr')
        (gIdx_ne_hIdx core W' ctr' p.1 M)
      simp only [fAfterY, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz
      · simp only [StateT.run_bind, liftM_run_StateT', StateT.run_set, StateT.run_pure, bind_assoc,
          pure_bind] at hz
        obtain ⟨I', -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
        rw [mem_support_pure_iff] at hz; subst hz
        simp only
        rw [h2, h1]
      · rw [fLoop_support_grind M W fuel (ctr + 1) q.2 z hz W' ctr' hW', h2, h1]

omit [Fintype core.Y] [Fintype core.W] in
/-- The grind entries the seedless loop never touches. -/
theorem sLoop_support_grind (M : HmsgInput core) :
    ∀ (fuel : ℕ) (s : FState core) (z), z ∈ support ((sLoop core M fuel).run s) →
      ∀ W' ctr', z.2.cache (gIdx core W' ctr') = s.cache (gIdx core W' ctr')
  | 0, s, z, hz => by
      simp only [sLoop, StateT.run_pure, mem_support_pure_iff] at hz; subst hz
      exact fun _ _ => rfl
  | fuel + 1, s, z, hz => by
      intro W' ctr'
      simp only [sLoop, StateT.run_bind,liftM_run_StateT', bind_assoc,
        pure_bind] at hz
      obtain ⟨R, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      simp only [fAfterR, StateT.run_bind] at hz
      obtain ⟨q, hq, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have h2 := (roStep_support_cache core _ s q hq).2.2.2 (gIdx core W' ctr')
        (gIdx_ne_hIdx core W' ctr' R M)
      simp only [fAfterY, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz
      · simp only [StateT.run_bind, liftM_run_StateT', StateT.run_set, StateT.run_pure, bind_assoc,
          pure_bind] at hz
        obtain ⟨I', -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
        rw [mem_support_pure_iff] at hz; subst hz
        exact h2
      · rw [sLoop_support_grind M fuel q.2 z hz W' ctr', h2]

omit [Fintype core.Y] [Fintype core.W] in
/-- The bad flag is absorbing for `KB`, and the book only grows. -/
theorem KB_support_book (t : (advSpec core).Domain) (s : BState core) (z)
    (hz : z ∈ support ((KB core t).run s)) :
    s.2.gseeds ⊆ z.2.2.gseeds ∧ s.2.tseeds ⊆ z.2.2.tseeds ∧ (s.2.bad = true → z.2.2.bad = true) := by
  rcases t with (n | (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩) | (⟨⟩ | M)
  · simp only [KB, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact ⟨le_rfl, le_rfl, id⟩
  · simp only [KB, liftL_run, support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact ⟨le_rfl, le_rfl, id⟩
  · simp only [KB, liftL_run, support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact ⟨le_rfl, le_rfl, id⟩
  · simp only [KB, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind, liftL_run,
      support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨Finset.subset_insert _ _, le_rfl, fun h => by simp [h]⟩
  · simp only [KB, liftL_run, support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact ⟨le_rfl, le_rfl, id⟩
  · simp only [KB, StateT.run_bind,liftM_run_StateT', StateT.run_get,
      StateT.run_set, bind_assoc, pure_bind, liftL_run, support_bind, support_map, Set.mem_iUnion,
      Set.mem_image] at hz
    obtain ⟨W, -, _, _, rfl⟩ := hz
    exact ⟨le_rfl, Finset.subset_insert _ _, fun h => by simp [h]⟩

omit [Fintype core.Y] [Fintype core.W] in
theorem KB_bad_mono (t : (advSpec core).Domain) (s : BState core) (hs : s.2.bad = true) (z)
    (hz : z ∈ support ((KB core t).run s)) : z.2.2.bad = true :=
  (KB_support_book core t s z hz).2.2 hs

omit [Fintype core.Y] [Fintype core.W] in
/-- The invariant is preserved by `KB`. -/
theorem KB_invA (t : (advSpec core).Domain) (s : BState core) (hs : InvA s) (z)
    (hz : z ∈ support ((KB core t).run s)) : InvA z.2 := by
  obtain ⟨hg, ht, -⟩ := KB_support_book core t s z hz
  intro W' ctr' hsome
  rcases t with (n | (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩) | (⟨⟩ | M)
  · simp only [KB, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact hs W' ctr' hsome
  · simp only [KB, liftL_run, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    have := (roStep_support_cache core (.inl (.thash pk a xs)) s.1 p hp).2.2.2 (gIdx core W' ctr')
      Sum.inr_ne_inl
    simp only at hsome; rw [this] at hsome
    exact hs W' ctr' hsome
  · simp only [KB, liftL_run, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    have := (roStep_support_cache core (hIdx core R (pk, r, m)) s.1 p hp).2.2.2 (gIdx core W' ctr')
      (gIdx_ne_hIdx core W' ctr' R (pk, r, m))
    simp only at hsome; rw [this] at hsome
    exact hs W' ctr' hsome
  · simp only [KB, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind, liftL_run,
      support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    by_cases hW : W' = W
    · subst hW; exact Or.inl (Finset.mem_insert_self _ _)
    · have := (roStep_support_cache core (gIdx core W ctr) s.1 p hp).2.2.2 (gIdx core W' ctr')
        (fun h => hW ((gIdx_inj core).1 h).1)
      simp only at hsome; rw [this] at hsome
      rcases hs W' ctr' hsome with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr h
  · simp only [KB, liftL_run, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    simp only [fReset, StateT.run_bind,liftM_run_StateT', StateT.run_modify,
      StateT.run_pure, bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    exact hs W' ctr' hsome
  · simp only [KB, StateT.run_bind,liftM_run_StateT', StateT.run_get,
      StateT.run_set, bind_assoc, pure_bind, liftL_run, support_bind, support_map, Set.mem_iUnion,
      Set.mem_image] at hz
    obtain ⟨W, -, p, hp, rfl⟩ := hz
    by_cases hW : W' = W
    · subst hW; exact Or.inr (Finset.mem_insert_self _ _)
    · have := fLoop_support_grind core M W gp.params.L 0 s.1 p hp W' ctr' hW
      simp only at hsome; rw [this] at hsome
      rcases hs W' ctr' hsome with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_insert_of_mem h)

/-! ### Commutation of the loops with stripping -/

omit [Fintype core.Y] [Fintype core.W] in
theorem roStep_strip (T : Finset core.W) (t : (hashSpec core).Domain) (ht : NotGrind core t)
    (s : FState core) :
    Prod.map id (stripF T) <$> (roStep core t).run s = (roStep core t).run (stripF T s) := by
  have hts : strip T s.cache t = s.cache t := by
    rcases t with q | p
    · rfl
    · exact absurd rfl (ht p.1 p.2)
  have hcq : ∀ u, strip T (s.cache.cacheQuery t u) = (strip T s.cache).cacheQuery t u := by
    intro u
    rcases t with q | p
    · exact strip_cacheQuery_inl T s.cache q u
    · exact absurd rfl (ht p.1 p.2)
  rw [roStep_run, roStep_run]
  simp only [stripF, hts]
  rcases s.cache t with _ | u
  · simp only [map_bind, map_pure, Prod.map_apply, id_eq]
    refine bind_congr fun u => ?_
    simp [stripF, hcq]
  · simp [stripF]

omit [Fintype core.Y] [Fintype core.W] in
theorem roStep_strip_gIdx {T : Finset core.W} {W : core.W} (hW : W ∉ T) (ctr : ℕ)
    (s : FState core) :
    Prod.map id (stripF T) <$> (roStep core (gIdx core W ctr)).run s =
      (roStep core (gIdx core W ctr)).run (stripF T s) := by
  have hts : strip T s.cache (gIdx core W ctr) = s.cache (gIdx core W ctr) := by
    rw [strip_gIdx, ite_eq_right hW]
  rw [roStep_run, roStep_run]
  simp only [stripF, hts]
  rcases s.cache (gIdx core W ctr) with _ | u
  · simp only [map_bind, map_pure, Prod.map_apply, id_eq]
    refine bind_congr fun u => ?_
    simp [stripF, strip_cacheQuery_gIdx_notMem hW]
  · simp [stripF]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem fAfterY_strip (T : Finset core.W) (M : HmsgInput core) (R : core.Y) (y : Dig gp)
    (cont cont' : StateT (FState core) ProbComp _) (P : FState core → Prop)
    (hcont : ∀ s, P s → Prod.map id (stripF T) <$> cont.run s = cont'.run (stripF T s))
    (s : FState core) (hs : P s) :
    Prod.map id (stripF T) <$> (fAfterY core M R y cont).run s =
      (fAfterY core M R y cont').run (stripF T s) := by
  simp only [fAfterY, StateT.run_bind, StateT.run_get,pure_bind,stripF]
  rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B s.Prep (instOf y) with _ | i
  · simpa [stripF] using hcont s hs
  · simp only [liftM_run_StateT',StateT.run_bind, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, map_bind, map_pure]
    rfl

omit [Fintype core.Y] [Fintype core.W] in
theorem fAfterR_strip (T : Finset core.W) (M : HmsgInput core) (R : core.Y)
    (cont cont' : StateT (FState core) ProbComp _) (P : FState core → Prop)
    (hP : ∀ s y, P s → P { s with cache := s.cache.cacheQuery (hIdx core R M) y })
    (hcont : ∀ s, P s → Prod.map id (stripF T) <$> cont.run s = cont'.run (stripF T s))
    (s : FState core) (hs : P s) :
    Prod.map id (stripF T) <$> (fAfterR core M R cont).run s =
      (fAfterR core M R cont').run (stripF T s) := by
  simp only [fAfterR, StateT.run_bind, roStep_run]
  have hts : strip T s.cache (hIdx core R M) = s.cache (hIdx core R M) := rfl
  simp only [stripF, hts]
  rcases hy : s.cache (hIdx core R M) with _ | y
  · simp only [bind_assoc, pure_bind, map_bind]
    refine bind_congr fun y => ?_
    have := fAfterY_strip core T M R y cont cont' P hcont
      { s with cache := s.cache.cacheQuery (hIdx core R M) y } (hP s y hs)
    simp only [stripF] at this
    rw [this, strip_cacheQuery_inl]
  · simp only [pure_bind]
    exact fAfterY_strip core T M R y cont cont' P hcont s hs

variable {core} in
/-- The seed-free invariant: no `H^grind` entry at `W` from counter `ctr` on. -/
def NoGrind (W : core.W) (ctr : ℕ) (s : FState core) : Prop :=
  ∀ ctr', ctr ≤ ctr' → s.cache (gIdx core W ctr') = none

omit [Fintype core.Y] [Fintype core.W] in
/-- **The real loop, stripped at its seed, is the seedless loop.** -/
theorem fLoop_strip (T : Finset core.W) (M : HmsgInput core) (W : core.W) (hW : W ∈ T) :
    ∀ (fuel ctr : ℕ) (s : FState core), NoGrind W ctr s →
      Prod.map id (stripF T) <$> (fLoop core M W ctr fuel).run s =
        (sLoop core M fuel).run (stripF T s)
  | 0, ctr, s, _ => by simp [fLoop, sLoop]
  | fuel + 1, ctr, s, hs => by
      simp only [fLoop, sLoop, StateT.run_bind,liftM_run_StateT', bind_assoc,
        pure_bind]
      rw [roStep_run, hs ctr le_rfl]
      simp only [bind_assoc, pure_bind, map_bind, uniform_range_gIdx]
      refine bind_congr fun R => ?_
      have hinv : NoGrind W (ctr + 1) { s with cache := s.cache.cacheQuery (gIdx core W ctr) R } := by
        intro ctr' hctr'
        simp only
        rw [QueryCache.cacheQuery_of_ne _ _ (fun h => by have := ((gIdx_inj core).1 h).2; omega)]
        exact hs ctr' (by omega)
      have := fAfterR_strip core T M R (fLoop core M W (ctr + 1) fuel) (sLoop core M fuel)
        (NoGrind W (ctr + 1))
        (fun s y h ctr' hctr' => by
          simp only
          rw [QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr' R M)]
          exact h ctr' hctr')
        (fun s h => fLoop_strip T M W hW fuel (ctr + 1) s h)
        { s with cache := s.cache.cacheQuery (gIdx core W ctr) R } hinv
      rw [this]
      simp only [stripF, strip_cacheQuery_gIdx_mem hW]

/-! ### The per-query commutation -/

variable {core} in
/-- The real step followed by stripping, as a map. -/
abbrev stripRun {α : Type} (x : ProbComp (α × BState core)) : ProbComp (α × BState core) :=
  (fun z => (z.1, stripB z.2)) <$> x

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem liftL_stripB {α : Type} (x y : StateT (FState core) ProbComp α) (s : BState core)
    (h : Prod.map id (stripF s.2.tseeds) <$> x.run s.1 = y.run (stripF s.2.tseeds s.1)) :
    stripRun ((liftL x).run s) = (liftL y).run (stripB s) := by
  simp only [liftL_run, stripB, Functor.map_map, stripF] at h ⊢
  rw [← h, Functor.map_map]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- A computation whose outcomes are all bad gives no good outcome. -/
theorem probOutput_eq_zero_of_all_bad {α : Type} (x : ProbComp (α × BState core))
    (hx : ∀ z ∈ support x, z.2.2.bad = true) (p : α × BState core) (hp : p.2.2.bad = false) :
    Pr{let y ← x}[y = p] = 0 := by
  refine (prEvent_eq_zero_iff _ _).2 fun q hq hqp => ?_
  subst hqp
  have := hx q hq
  rw [hp] at this
  exact Bool.false_ne_true this

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Two computations whose outcomes are all bad agree on good outcomes. -/
theorem probOutput_eq_of_all_bad {α : Type} (x y : ProbComp (α × BState core))
    (hx : ∀ z ∈ support x, z.2.2.bad = true) (hy : ∀ z ∈ support y, z.2.2.bad = true)
    (p : α × BState core) (hp : p.2.2.bad = false) : Pr{let y ← x}[y = p] = Pr{let x ← y}[x = p] := by
  rw [probOutput_eq_zero_of_all_bad core x hx p hp, probOutput_eq_zero_of_all_bad core y hy p hp]

omit [Fintype core.Y] [Fintype core.W] in
/-- **Commutation of `KS` on the stripped state with `KB` then stripping, on good outcomes.** -/
theorem stepA (t : (advSpec core).Domain) (s : BState core) (hs : InvA s) (hb : s.2.bad = false)
    (p : _ × BState core) (hp : p.2.2.bad = false) :
    Pr{let x ← (KS core t).run (stripB s)}[x = p] = Pr{let x ← stripRun ((KB core t).run s)}[x = p] := by
  have hb' : (stripB s).2.bad = false := hb
  rw [KS_run_good core t hb']
  rcases t with (n | (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩) | (⟨⟩ | M)
  · congr 1
  · congr 2
    exact (liftL_stripB core _ _ s (roStep_strip core _ (.inl (.thash pk a xs))
      (fun W ctr h => Sum.inl_ne_inr h) _)).symm
  · congr 2
    exact (liftL_stripB core _ _ s (roStep_strip core _ _ (notGrind_hIdx core R (pk, r, m)) _)).symm
  · -- the adversary's grind query
    simp only [KS₀, KB, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind, stripB, hb,
      Bool.false_or]
    by_cases hW : W ∈ s.2.tseeds
    · rw [ite_eq_left hW]
      refine probOutput_eq_of_all_bad core _ _ (fun z hz => ?_) (fun z hz => ?_) p hp
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_lift, pure_bind, support_bind,
          support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz
        rfl
      · simp only [stripRun, liftL_run, Functor.map_map, support_map, Set.mem_image] at hz
        obtain ⟨_, _, rfl⟩ := hz
        simp [stripB, hW]
    · rw [ite_eq_right hW]
      simp only [hW, decide_false]
      congr 2
      exact (liftL_stripB core _ _ (s.1, ⟨insert W s.2.gseeds, s.2.tseeds, false⟩)
        (roStep_strip_gIdx core hW ctr s.1)).symm
  · congr 2
    simp only [KS₀, KB]
    refine (liftL_stripB core _ _ s ?_).symm
    simp only [fReset, StateT.run_bind,liftM_run_StateT', StateT.run_modify,
      StateT.run_pure, bind_assoc, pure_bind, map_bind, map_pure]
    rfl
  · -- the target query
    simp only [KS₀, KB, StateT.run_bind,liftM_run_StateT', StateT.run_get,
      StateT.run_set, bind_assoc, pure_bind, stripRun, map_bind, OracleComp.prEvent_bind_eq_tsum_prEvent, stripB,
      hb, Bool.false_or]
    refine tsum_congr fun W => ?_
    congr 1
    by_cases hW : W ∈ s.2.gseeds ∨ W ∈ s.2.tseeds
    · rw [ite_eq_left hW]
      refine probOutput_eq_of_all_bad core _ _ (fun z hz => ?_) (fun z hz => ?_) p hp
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        rfl
      · simp only [liftL_run, Functor.map_map, support_map, Set.mem_image] at hz
        obtain ⟨_, _, rfl⟩ := hz
        simp [hW]
    · rw [ite_eq_right hW]
      simp only [hW, decide_false]
      simp only [StateT.run_bind, StateT.run_set, pure_bind]
      push Not at hW
      congr 2
      have hnone : ∀ ctr, s.1.cache (gIdx core W ctr) = none := fun ctr => by
        by_contra h
        have : (s.1.cache (gIdx core W ctr)).isSome := by
          rcases h' : s.1.cache (gIdx core W ctr) with _ | u
          · exact absurd h' h
          · rfl
        rcases hs W ctr this with h1 | h1
        · exact hW.1 h1
        · exact hW.2 h1
      have hT : strip (insert W s.2.tseeds) s.1.cache = strip s.2.tseeds s.1.cache :=
        strip_insert_of_none hnone
      have key := fLoop_strip core (insert W s.2.tseeds) M W (Finset.mem_insert_self _ _)
        gp.params.L 0 s.1 (fun ctr _ => hnone ctr)
      rw [← hT]
      exact (liftL_stripB core _ _ (s.1, ⟨s.2.gseeds, insert W s.2.tseeds, false⟩) key).symm

/-! ### The hop -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem strip_empty (T : Finset core.W) : strip T (∅ : Cache core) = ∅ := by
  apply QueryCache.ext
  intro t
  rcases t with q | p
  · rfl
  · show (if p.1 ∈ T then none else (∅ : Cache core) (.inr p)) = (∅ : Cache core) (.inr p)
    split_ifs <;> rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem stripB_initB (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    stripB (initB core Prep₀) = initB core Prep₀ := by
  simp only [stripB, initB, init, strip_empty]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem invA_initB (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) : InvA (initB core Prep₀) := by
  intro W ctr h
  simp [initB, init] at h

omit [Fintype core.Y] [Fintype core.W] in
/-- **The real game is bounded by the seedless game until bad.** -/
theorem winsB_le_seedless (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    Pr{let x ← (simulateQ (KB core) (ext core adv Prep₀)).run (initB core Prep₀)}[WinsB x] ≤
      Pr{let z ← (simulateQ (KS core) (ext core adv Prep₀)).run (initB core Prep₀)}[WinsB z ∧ ¬ z.2.2.bad = true] +
      Pr{let z ← (simulateQ (KS core) (ext core adv Prep₀)).run (initB core Prep₀)}[z.2.2.bad = true] := by
  have h := probEvent_le_kernel_untilBad' (KS core) (KB core) (fun s => pure (stripB s)) InvA
    (fun s => s.2.bad = true) (fun s => s.2.bad = true)
    (fun d s hs => by
      rw [support_pure, Set.mem_singleton_iff] at hs; subst hs; exact Iff.rfl)
    (fun t s hs z hz => KS_bad_mono core t s hs z hz)
    (fun t s hs z hz => KB_bad_mono core t s hs z hz)
    (fun t d hd hdb p hp => by
      rw [pure_bind, thenRes_pure]
      exact stepA core t d hd (by simpa using hdb) p (by simpa using hp))
    (fun t d hd _ z hz _ => KB_invA core t d hd z hz)
    (ext core adv Prep₀) (initB core Prep₀) (invA_initB core Prep₀) (by simp [initB])
    WinsB WinsB (fun z _ _ s hs => by
      rw [support_pure, Set.mem_singleton_iff] at hs; subst hs; exact Iff.rfl)
  rw [pure_bind, stripB_initB] at h
  exact h

end SphincsG.ITSR.ITSRGRC.Proof.Union
