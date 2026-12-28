import SphincsG.ITSR.ITSRGRC.Proof.Union.HopUpd
import SphincsG.ITSR.ITSRGRC.Proof.Union.PotInv

/-!
# What the fills preserve

The support of the fills (`fillMsg`, `fillAll`, `fillHidden`): every field other than the
points is unchanged, the visible digests are preserved and the invariant `PInv` is kept; for a
message `M` not among the filled ones, its hidden points, its unused keys and its visible digests
are those of the original state. Also: updates local to *every* message (`GLocal`) commute with
every fill.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### The invariant after a key assignment -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hlen_eq (d : HState core) (M : HmsgInput core) : hlen d M = (hiddenIdx d.pts M).length := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- Assigning the hidden points of `M` distinct unused keys keeps the invariant. -/
theorem pinv_setKeysM {d : HState core} (hI : PInv d) (M : HmsgInput core) {n : ℕ}
    (κ : Fin n → core.Y) (hκ : Valid (unusedKeys d M) κ) (hn : hlen d M ≤ n) :
    PInv (setKeysM d M (extK κ)) := by
  have hnd := hiddenIdx_nodup d.pts M
  have hunused : ∀ j, visDig d (κ j) M = none := fun j => by
    have := hκ.2 j
    simp only [unusedKeys, usedKeys, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
      Option.isSome_iff_ne_none, not_not] at this
    exact this
  -- the points after the assignment
  have hpts : ∀ (i : ℕ) (q : HPt gp core), (setKeysM d M (extK κ)).pts[i]? = some q →
      ∃ p : HPt gp core, d.pts[i]? = some p ∧
        ((q = p ∧ (posIn (hiddenIdx d.pts M) i >>= extK κ) = none) ∨
         (∃ j : Fin n, (hiddenIdx d.pts M)[j.val]? = some i ∧ q = { p with key := some (κ j) })) := by
    intro i q hq
    rw [setKeysM_pts, getElem?_setKeys] at hq
    rcases hp : d.pts[i]? with _ | p
    · rw [hp] at hq; cases hq
    · rw [hp] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      refine ⟨p, rfl, ?_⟩
      rcases hk : posIn (hiddenIdx d.pts M) i >>= extK κ with _ | R
      · left; rw [hk] at hq; exact ⟨hq.symm, rfl⟩
      · right
        obtain ⟨j, hj, hjR⟩ := posIn_ext_spec hnd κ i R hk
        rw [hk] at hq
        exact ⟨j, hj, by rw [← hq, hjR]; rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq R hk
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    obtain ⟨p, hp, hcase⟩ := hpts i q hi
    rcases hcase with ⟨hqp, -⟩ | ⟨j, hj, rfl⟩
    · rw [hqp] at hk ⊢
      exact hI.key_cache p (List.mem_of_getElem? hp) R hk
    · simp only [Option.some.injEq] at hk
      subst hk
      obtain ⟨p', hp', hpM, -⟩ := hiddenIdx_point d.pts M hj
      rw [hp] at hp'
      obtain rfl := Option.some_injective _ hp'
      show d.cache (hIdx core (κ j) p.M) = none
      rw [hpM]
      exact ((visDig_eq_none_iff d (κ j) M).1 (hunused j)).1
  · intro i i' q q' R hq hq' hk hk' hM
    obtain ⟨p, hp, hc⟩ := hpts i q hq
    obtain ⟨p', hp', hc'⟩ := hpts i' q' hq'
    rcases hc with ⟨hqp, -⟩ | ⟨j, hj, rfl⟩ <;> rcases hc' with ⟨hqp', -⟩ | ⟨j', hj', rfl⟩
    · rw [hqp] at hk hM; rw [hqp'] at hk' hM
      exact hI.key_inj i i' p p' R hp hp' hk hk' hM
    · -- old key `R` of `p` and new key of `p'`: `R` would be visible and unused
      exfalso
      rw [hqp] at hk hM
      simp only [Option.some.injEq] at hk'
      subst hk'
      obtain ⟨p'', hp'', hpM', -⟩ := hiddenIdx_point d.pts M hj'
      rw [hp'] at hp''; obtain rfl := Option.some_injective _ hp''
      simp only at hM
      exact ((visDig_eq_none_iff d (κ j') M).1 (hunused j')).2 p (List.mem_of_getElem? hp)
        ⟨hk, hM.trans hpM'⟩
    · exfalso
      rw [hqp'] at hk' hM
      simp only [Option.some.injEq] at hk
      subst hk
      obtain ⟨p'', hp'', hpM, -⟩ := hiddenIdx_point d.pts M hj
      rw [hp] at hp''; obtain rfl := Option.some_injective _ hp''
      simp only at hM
      exact ((visDig_eq_none_iff d (κ j) M).1 (hunused j)).2 p' (List.mem_of_getElem? hp')
        ⟨hk', hM.symm.trans hpM⟩
    · simp only [Option.some.injEq] at hk hk'
      subst hk
      have := hκ.1 (hk'.symm)
      subst this
      rw [hj] at hj'
      exact Option.some_injective _ hj'
  · intro t ht
    by_cases hM : t.2.1 = M
    · have := visDig_setKeysM_of_some d M κ (fun j => hκ.2 j) t.1 (hM ▸ hI.rec_vis t ht)
      rw [hM]; exact this
    · rw [visDig_setKeysM_ne d hM]; exact hI.rec_vis t ht
  · intro M'
    by_cases hM : M' = M
    · subst hM
      show (hiddenIdx (setKeysM d M' (extK κ)).pts M').length ≤ _
      rw [setKeysM_pts, hiddenIdx_setKeys_self d.pts M' hn κ]
      simp
    · show (hiddenIdx (setKeysM d M (extK κ)).pts M').length ≤ _
      rw [hiddenIdx_setKeysM_ne d hM, unusedKeys_setKeysM_ne d hM]
      exact hI.hid_le M'

/-! ### Globally local updates -/

/-- An update local to every message. -/
structure GLocal (u : HState core → HState core) : Prop where
  unused : ∀ d M, unusedKeys (u d) M = unusedKeys d M
  hidden : ∀ d M, hiddenIdx (u d).pts M = hiddenIdx d.pts M
  keys : ∀ d M κ, setKeysM (u d) M κ = u (setKeysM d M κ)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem GLocal.hlen {u : HState core → HState core} (hu : GLocal u) (d : HState core) (M : HmsgInput core) :
    hlen (u d) M = hlen d M := by
  show (hiddenIdx (u d).pts M).length = _; rw [hu.hidden]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem fillMsg_glocal {u : HState core → HState core} (hu : GLocal u) (M : HmsgInput core)
    (d : HState core) : fillMsg M (u d) = u <$> fillMsg M d := by
  unfold fillMsg fillWith
  rw [hu.unused, hu.hlen, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun κ => ?_
  simp only [pure_bind, Function.comp_apply, hu.keys]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem fillAll_glocal {u : HState core → HState core} (hu : GLocal u) :
    ∀ (L : List (HmsgInput core)) (d : HState core), fillAll L (u d) = u <$> fillAll L d
  | [], d => by simp [fillAll]
  | M :: L, d => by
      simp only [fillAll]
      rw [fillMsg_glocal hu M d, bind_map_left, map_bind]
      exact bind_congr fun d₁ => fillAll_glocal hu L d₁

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- The law of the hidden-key fill after a globally local update. -/
theorem probOutput_fillHidden_glocal {u : HState core → HState core} (hu : GLocal u) (d : HState core)
    (z : HState core) : Pr{let x ← fillHidden (u d)}[x = z] = Pr{let x ← u <$> fillHidden d}[x = z] := by
  unfold fillHidden
  have hperm : (hmsgs (u d)).Perm (hmsgs d) := by
    rw [List.perm_ext_iff_of_nodup (hmsgs_nodup _) (hmsgs_nodup _)]
    intro M
    rw [mem_hmsgs, mem_hmsgs, hu.hlen]
  rw [probOutput_fillAll_perm hperm, fillAll_glocal hu]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem glocal_cache_other {t : (hashSpec core).Domain} (ht : NotHmsg core t)
    (u : (hashSpec core).Range t) :
    GLocal (fun d : HState core => { d with cache := d.cache.cacheQuery t u }) :=
  ⟨fun d M => by
      unfold unusedKeys usedKeys
      congr 1
      exact Finset.filter_congr fun R _ => by rw [visDig_cache_other d u ht],
   fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem glocal_recPQ (t) (i) (I') : GLocal (recPQ (core := core) t i I') :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem glocal_setPrep (P : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    GLocal (fun d : HState core => { d with Prep := P }) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem glocal_seeds (f : Finset core.W → Finset core.W) (g : ℕ → ℕ) (b : Bool → Bool) :
    GLocal (fun d : HState core => { d with gseeds := f d.gseeds, tcount := g d.tcount, bad := b d.bad }) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ### Supports -/

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem mem_support_fillMsg {M : HmsgInput core} {d d₁ : HState core} (h : d₁ ∈ support (fillMsg M d)) :
    ∃ κ : Fin (hlen d M) → core.Y, κ ∈ support (assignF (unusedKeys d M) (hlen d M)) ∧
      d₁ = setKeysM d M (extK κ) := by
  unfold fillMsg fillWith at h
  obtain ⟨κ, hκ, h⟩ := (mem_support_bind_iff _ _ _).1 h
  rw [mem_support_pure_iff] at h
  exact ⟨κ, hκ, h⟩

/-- The fields other than the points are unchanged by a fill. -/
structure SameFields (d d₁ : HState core) : Prop where
  cache : d₁.cache = d.cache
  Prep : d₁.Prep = d.Prep
  Q : d₁.Q = d.Q
  gseeds : d₁.gseeds = d.gseeds
  tcount : d₁.tcount = d.tcount
  bad : d₁.bad = d.bad
  len : d₁.pts.length = d.pts.length

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem SameFields.refl (d : HState core) : SameFields d d := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem SameFields.trans {d d₁ d₂ : HState core} (h : SameFields d d₁) (h' : SameFields d₁ d₂) :
    SameFields d d₂ :=
  ⟨h'.cache.trans h.cache, h'.Prep.trans h.Prep, h'.Q.trans h.Q, h'.gseeds.trans h.gseeds,
   h'.tcount.trans h.tcount, h'.bad.trans h.bad, h'.len.trans h.len⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem sameFields_setKeysM (d : HState core) (M : HmsgInput core) (κ : ℕ → Option core.Y) :
    SameFields d (setKeysM d M κ) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem support_fillAll_fields : ∀ (L : List (HmsgInput core)) (d d₁ : HState core),
    d₁ ∈ support (fillAll L d) → SameFields d d₁
  | [], d, d₁, h => by
      simp only [fillAll, support_pure, Set.mem_singleton_iff] at h; subst h; exact SameFields.refl _
  | M :: L, d, d₁, h => by
      simp only [fillAll] at h
      obtain ⟨d₂, hd₂, h⟩ := (mem_support_bind_iff _ _ _).1 h
      obtain ⟨κ, -, rfl⟩ := mem_support_fillMsg hd₂
      exact (sameFields_setKeysM d M _).trans (support_fillAll_fields L _ d₁ h)

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- The invariant along a fill. -/
theorem pinv_fillAll : ∀ (L : List (HmsgInput core)) (d : HState core), PInv d → ∀ d₁ ∈ support (fillAll L d),
    PInv d₁
  | [], d, hI, d₁, h => by
      simp only [fillAll, support_pure, Set.mem_singleton_iff] at h; subst h; exact hI
  | M :: L, d, hI, d₁, h => by
      simp only [fillAll] at h
      obtain ⟨d₂, hd₂, h⟩ := (mem_support_bind_iff _ _ _).1 h
      obtain ⟨κ, hκ, rfl⟩ := mem_support_fillMsg hd₂
      have hv := valid_of_mem_support_assignF _ (hI.hid_le M) hκ
      exact pinv_fillAll L _ (pinv_setKeysM hI M κ hv le_rfl) d₁ h

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- Visible digests persist along a fill. -/
theorem support_fillAll_vis : ∀ (L : List (HmsgInput core)) (d : HState core), PInv d →
    ∀ d₁ ∈ support (fillAll L d), ∀ R M y, visDig d R M = some y → visDig d₁ R M = some y
  | [], d, _, d₁, h, R, M, y, hv => by
      simp only [fillAll, support_pure, Set.mem_singleton_iff] at h; subst h; exact hv
  | M' :: L, d, hI, d₁, h, R, M, y, hv => by
      simp only [fillAll] at h
      obtain ⟨d₂, hd₂, h⟩ := (mem_support_bind_iff _ _ _).1 h
      obtain ⟨κ, hκ, rfl⟩ := mem_support_fillMsg hd₂
      have hvalid := valid_of_mem_support_assignF _ (hI.hid_le M') hκ
      have hI' := pinv_setKeysM hI M' κ hvalid le_rfl
      refine support_fillAll_vis L _ hI' d₁ h R M y ?_
      by_cases hM : M = M'
      · subst hM
        exact visDig_setKeysM_of_some d M κ (fun j => hvalid.2 j) R hv
      · rw [visDig_setKeysM_ne d hM]; exact hv

/-- What a fill of other messages leaves of message `M`. -/
structure SameM (M : HmsgInput core) (d d₁ : HState core) : Prop where
  vis : ∀ R, visDig d₁ R M = visDig d R M
  hidden : hiddenIdx d₁.pts M = hiddenIdx d.pts M
  pts : ∀ i ∈ hiddenIdx d.pts M, d₁.pts[i]? = d.pts[i]?
  len : d₁.pts.length = d.pts.length

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem SameM.unused {M : HmsgInput core} {d d₁ : HState core} (h : SameM M d d₁) :
    unusedKeys d₁ M = unusedKeys d M := by
  unfold unusedKeys usedKeys
  congr 1
  exact Finset.filter_congr fun R _ => by rw [h.vis R]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem SameM.hlen {M : HmsgInput core} {d d₁ : HState core} (h : SameM M d d₁) : hlen d₁ M = hlen d M := by
  show (hiddenIdx d₁.pts M).length = _; rw [h.hidden]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem SameM.refl (M : HmsgInput core) (d : HState core) : SameM M d d := ⟨fun _ => rfl, rfl, fun _ _ => rfl, rfl⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem SameM.trans {M : HmsgInput core} {d d₁ d₂ : HState core} (h : SameM M d d₁) (h' : SameM M d₁ d₂) :
    SameM M d d₂ :=
  ⟨fun R => (h'.vis R).trans (h.vis R), h'.hidden.trans h.hidden,
   fun i hi => (h'.pts i (h.hidden ▸ hi)).trans (h.pts i hi), h'.len.trans h.len⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem sameM_setKeysM_ne (d : HState core) {M M' : HmsgInput core} (hne : M' ≠ M) (κ : ℕ → Option core.Y) :
    SameM M d (setKeysM d M' κ) :=
  ⟨fun R => visDig_setKeysM_ne d (Ne.symm hne) κ R, hiddenIdx_setKeysM_ne d (Ne.symm hne) κ, fun i hi => by
    rw [setKeysM_pts]
    refine getElem?_setKeys_of_notMem d.pts κ fun hi' => ?_
    obtain ⟨p, hp, hpM, -⟩ := (mem_hiddenIdx d.pts M i).1 hi
    obtain ⟨q, hq, hqM, -⟩ := (mem_hiddenIdx d.pts M' i).1 hi'
    rw [hp] at hq
    obtain rfl := Option.some_injective _ hq
    exact hne (hqM.symm.trans hpM), by simp⟩

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem support_fillAll_M (M : HmsgInput core) : ∀ (L : List (HmsgInput core)), M ∉ L →
    ∀ (d d₁ : HState core), d₁ ∈ support (fillAll L d) → SameM M d d₁
  | [], _, d, d₁, h => by
      simp only [fillAll, support_pure, Set.mem_singleton_iff] at h; subst h; exact SameM.refl M _
  | M' :: L, hM, d, d₁, h => by
      have hne : M' ≠ M := fun h => hM (h ▸ List.mem_cons_self)
      have hL : M ∉ L := fun h => hM (List.mem_cons_of_mem _ h)
      simp only [fillAll] at h
      obtain ⟨d₂, hd₂, h⟩ := (mem_support_bind_iff _ _ _).1 h
      obtain ⟨κ, -, rfl⟩ := mem_support_fillMsg hd₂
      exact (sameM_setKeysM_ne d hne _).trans (support_fillAll_M M L hL _ d₁ h)

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- `fillMsg` after an `M`-local update, on a state with the same `M`-structure. -/
theorem fillMsg_eq_assignF {M : HmsgInput core} {u : HState core → HState core} (_hu : MLocal M u)
    (d : HState core) :
    fillMsg M (u d) = (assignF (unusedKeys (u d) M) (hlen (u d) M) >>= fun κ => pure (setKeysM (u d) M (extK κ))) :=
  rfl

end SphincsG.ITSR.ITSRGRC.Proof.Union
