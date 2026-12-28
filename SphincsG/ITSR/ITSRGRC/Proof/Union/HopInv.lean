import SphincsG.ITSR.ITSRGRC.Proof.Union.HopLoop

/-!
# The invariant along the hidden-key game

`InvH`: the invariant `PInv` of the hidden-key state together with the bound `tcount ≤ |𝒲 ∖ gseeds|`
on the number of targets, which the kernel's seed injection needs. Support lemmas for every
step of the hidden-key game give its preservation on non-bad outcomes and the facts that the
seed-free queries keep the seeds.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-- The invariant of the hidden-key game for the kernel. -/
def InvH (d : HState core) : Prop := PInv d ∧ d.tcount ≤ (Finset.univ \ d.gseeds).card

/-- Seeds (and the target count) are unchanged. -/
def SameSeeds (d d' : HState core) : Prop := d'.gseeds = d.gseeds ∧ d'.tcount = d.tcount

/-! ### The lookup -/

/-- What the lookup can return on a state satisfying the invariant. -/
def LkOk (d : HState core) (R : core.Y) (M : HmsgInput core) : Lookup gp core → Prop
  | .visible y => visDig d R M = some y
  | .hidden j y => visDig d R M = none ∧ ∃ p, d.pts[j]? = some p ∧ p.M = M ∧ p.key = none ∧ p.y = y
  | .fresh _ => visDig d R M = none ∧ hlen d M < (unusedKeys d M).card

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem support_lookupH {d : HState core} (hI : PInv d) (R : core.Y) (M : HmsgInput core) (z)
    (hz : z ∈ support ((lookupH core R M).run d)) : z.2 = d ∧ LkOk d R M z.1 := by
  unfold lookupH at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hv : visDig d R M with _ | y <;> simp only [hv] at hz
  · simp only [StateT.run_bind, liftM_run_StateT', bind_assoc, pure_bind, liftM_self] at hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨κ, hκ, hz⟩ := hz
    have hval := valid_of_mem_support_assignF _ (hI.hid_le M) hκ
    split at hz
    · rename_i j hj
      split at hz
      · rename_i p hp
        simp only [StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        obtain ⟨q, hq, hM, hhid⟩ := hiddenIdx_spec d.pts M j
        rw [hp] at hq
        obtain rfl := Option.some_injective _ hq
        exact ⟨rfl, hv, p, hp, hM, hhid, rfl⟩
      · rename_i hp
        exfalso
        obtain ⟨q, hq, -, -⟩ := hiddenIdx_spec d.pts M j
        rw [hp] at hq
        cases hq
    · rename_i hfind
      simp only [StateT.run_bind, liftM_run_StateT', StateT.run_pure, bind_assoc, pure_bind,
        liftM_self, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨y, -, rfl⟩ := hz
      refine ⟨rfl, hv, ?_⟩
      have hall : ∀ j, κ j ≠ R := by
        intro j hj
        have := List.find?_eq_none.1 hfind j (List.mem_finRange j)
        simp [hj] at this
      have hR : R ∈ unusedKeys d M := by simp [unusedKeys, usedKeys, hv]
      have hsub : used κ ⊆ (unusedKeys d M).erase R := by
        intro x hx
        rw [mem_used] at hx
        obtain ⟨j, rfl⟩ := hx
        exact Finset.mem_erase.2 ⟨hall j, hval.2 j⟩
      have hcard := Finset.card_le_card hsub
      rw [card_used_of_injective hval.1, Finset.card_erase_of_mem hR] at hcard
      have hpos : 0 < (unusedKeys d M).card := Finset.card_pos.2 ⟨R, hR⟩
      show (hiddenIdx d.pts M).length < _
      omega
  · simp only [StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact ⟨rfl, hv⟩

/-! ### `H_msg` -/

omit [Fintype core.W] in
theorem support_hmsgH {d : HState core} (hI : PInv d) (R : core.Y) (M : HmsgInput core) (z)
    (hz : z ∈ support ((hmsgH core R M).run d)) : PInv z.2 ∧ SameSeeds d z.2 := by
  rw [hmsgH_run'] at hz
  obtain ⟨rd, hrd, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨hd, hr⟩ := support_lookupH hI R M rd hrd
  obtain ⟨r, d'⟩ := rd
  simp only at hd hr
  subst hd
  rcases r with y | ⟨i, y⟩ | y
  · rw [show hmsgK R M (.visible y, d') = pure (y, d') from rfl, mem_support_pure_iff] at hz
    subst hz
    exact ⟨hI, rfl, rfl⟩
  · rw [show hmsgK R M (.hidden i y, d') = pure (y, { d' with pts := setKey d'.pts i R }) from rfl,
      mem_support_pure_iff] at hz
    subst hz
    obtain ⟨hv, p, hp, hpM, hph, -⟩ := hr
    exact ⟨pinv_expose hI hv hp hpM hph, rfl, rfl⟩
  · rw [show hmsgK R M (.fresh y, d') = pure (y, cqH d' R M y) from rfl, mem_support_pure_iff] at hz
    subst hz
    obtain ⟨hv, hlt⟩ := hr
    exact ⟨pinv_fresh_pair hI hv hlt y, rfl, rfl⟩

/-! ### Other hash queries, resets -/

omit [Fintype core.W] in
theorem support_otherH {d : HState core} (hI : PInv d) {t : (hashSpec core).Domain} (ht : NotHmsg core t)
    (z) (hz : z ∈ support ((otherH core t).run d)) : PInv z.2 ∧ SameSeeds d z.2 := by
  unfold otherH at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hc : d.cache t with _ | u
  · rw [hc] at hz
    simp only [liftM_run_StateT', StateT.run_bind, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
      liftM_self, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨pinv_cache_other hI u ht, rfl, rfl⟩
  · rw [hc] at hz
    simp only [StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact ⟨hI, rfl, rfl⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem support_resetH {d : HState core} (hI : PInv d) (z) (hz : z ∈ support ((resetH core).run d)) :
    PInv z.2 ∧ SameSeeds d z.2 := by
  unfold resetH at hz
  simp only [StateT.run_bind,liftM_run_StateT', StateT.run_modify, StateT.run_pure,
    bind_assoc, pure_bind, liftM_self, mem_support_bind_iff,
    mem_support_pure_iff] at hz
  obtain ⟨P, -, rfl⟩ := hz
  exact ⟨pinv_setPrep hI P, rfl, rfl⟩

/-! ### The grinding loop -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem support_recordH {d : HState core} (hI : PInv d) (M : HmsgInput core) (R : core.Y)
    (r : Lookup gp core) (i : Fin gp.params.B) (z)
    (hz : z ∈ support ((recordH core M R r i).run d)) (hr : LkOk d R M r) :
    PInv z.2 ∧ SameSeeds d z.2 := by
  rcases r with y | ⟨j, y⟩ | y
  · rw [recordH_run_visible] at hz
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨I', -, rfl⟩ := hz
    exact ⟨pinv_record hI _ (R, M, y) hr, rfl, rfl⟩
  · rw [recordH_run_hidden] at hz
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨I', -, rfl⟩ := hz
    obtain ⟨hv, p, hp, hpM, hph, rfl⟩ := hr
    exact ⟨pinv_hit_hidden hI hv hp hpM hph _, rfl, rfl⟩
  · rw [recordH_run_fresh] at hz
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨I', -, rfl⟩ := hz
    obtain ⟨hv, hlt⟩ := hr
    exact ⟨pinv_hit_fresh hI hv hlt y _, rfl, rfl⟩

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem support_attemptH {d : HState core} (hI : PInv d) (M : HmsgInput core)
    (contH : StateT (HState core) ProbComp (HitT gp core))
    (hcont : ∀ d', PInv d' → ∀ z ∈ support (contH.run d'), PInv z.2 ∧ SameSeeds d' z.2) (z)
    (hz : z ∈ support ((attemptH core M contH).run d)) : PInv z.2 ∧ SameSeeds d z.2 := by
  rw [attemptH_run'] at hz
  obtain ⟨R, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨rd, hrd, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨hd, hr⟩ := support_lookupH hI R M rd hrd
  obtain ⟨r, d'⟩ := rd
  simp only at hd hr
  subst hd
  rcases r with y | ⟨i, y⟩ | y
  · rw [attK_visible] at hz
    rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y) with _ | i'
    · rw [hs] at hz
      exact hcont d' hI z hz
    · rw [hs] at hz
      exact support_recordH hI M R (.visible y) i' z hz hr
  · rw [attK_hidden] at hz
    rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y) with _ | i'
    · rw [hs] at hz
      exact hcont d' hI z hz
    · rw [hs] at hz
      exact support_recordH hI M R (.hidden i y) i' z hz hr
  · rw [attK_fresh] at hz
    rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y) with _ | i'
    · rw [hs] at hz
      obtain ⟨hv, hlt⟩ := hr
      have hI' : PInv (appendPt M y none d') := pinv_miss_fresh hI hv hlt y
      obtain ⟨h1, h2⟩ := hcont _ hI' z hz
      exact ⟨h1, h2⟩
    · rw [hs] at hz
      exact support_recordH hI M R (.fresh y) i' z hz hr

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem support_loopH (M : HmsgInput core) : ∀ (fuel : ℕ) {d : HState core}, PInv d →
    ∀ z ∈ support ((loopH core M fuel).run d), PInv z.2 ∧ SameSeeds d z.2
  | 0, d, hI, z, hz => by
      simp only [loopH, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz; exact ⟨hI, rfl, rfl⟩
  | fuel + 1, d, hI, z, hz =>
      support_attemptH hI M (loopH core M fuel) (fun d' hI' z hz => support_loopH M fuel hI' z hz) z hz

/-! ### Seeds -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- A valid injection into `A` avoiding `W ∈ A` has fewer items than `A`. -/
theorem card_lt_of_avoid {A : Finset core.W} {t : ℕ} {κ : Fin t → core.W} (hκ : Valid A κ) {W : core.W}
    (hW : W ∈ A) (hall : ∀ j, κ j ≠ W) : t < A.card := by
  have hsub : used κ ⊆ A.erase W := by
    intro x hx
    obtain ⟨j, rfl⟩ := (mem_used κ x).1 hx
    exact Finset.mem_erase.2 ⟨hall j, hκ.2 j⟩
  have := Finset.card_le_card hsub
  rw [card_used_of_injective hκ.1, Finset.card_erase_of_mem hW] at this
  have hpos : 0 < A.card := Finset.card_pos.2 ⟨W, hW⟩
  omega

theorem support_grindH {d : HState core} (hI : InvH d) (_hb : d.bad = false) (W : core.W) (ctr : ℕ) (z)
    (hz : z ∈ support ((grindH core W ctr).run d)) (hzb : z.2.bad = false) : InvH z.2 := by
  unfold grindH at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  split_ifs at hz with hW
  · obtain ⟨h1, h2⟩ := support_otherH hI.1 (notHmsg_gIdx core W ctr) z hz
    exact ⟨h1, by rw [h2.1, h2.2]; exact hI.2⟩
  · simp only [StateT.run_bind, liftM_run_StateT', bind_assoc, pure_bind, liftM_self,
      mem_support_bind_iff] at hz
    obtain ⟨κ, hκ, hz⟩ := hz
    have hval := valid_of_mem_support_assignF _ hI.2 hκ
    split_ifs at hz with hex
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_lift, pure_bind, mem_support_bind_iff,
        mem_support_pure_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      cases hzb
    · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hz
      obtain ⟨h1, h2⟩ := support_otherH (pinv_seeds hI.1 (insert W d.gseeds) d.tcount d.bad)
        (notHmsg_gIdx core W ctr) z hz
      refine ⟨h1, ?_⟩
      rw [h2.1, h2.2]
      push Not at hex
      have hlt := card_lt_of_avoid hval (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hW⟩) hex
      show d.tcount ≤ (Finset.univ \ insert W d.gseeds).card
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hW⟩)]
      omega

omit [DecidableEq core.AdrsKey] in
theorem support_targetH {d : HState core} (hI : InvH d) (_hb : d.bad = false) (M : HmsgInput core) (z)
    (hz : z ∈ support ((targetH core M).run d)) (hzb : z.2.bad = false) : InvH z.2 := by
  simp only [targetH, StateT.run_bind, StateT.run_get, pure_bind, liftM_run_StateT', bind_assoc,
    liftM_self, mem_support_bind_iff] at hz
  obtain ⟨κ, hκ, W, -, hz⟩ := hz
  have hval := valid_of_mem_support_assignF _ hI.2 hκ
  split_ifs at hz with hbad
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
    subst hz
    cases hzb
  · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hz
    push Not at hbad
    obtain ⟨h1, h2⟩ := support_loopH M gp.params.L (pinv_seeds hI.1 d.gseeds (d.tcount + 1) d.bad) z hz
    refine ⟨h1, ?_⟩
    rw [h2.1, h2.2]
    show d.tcount + 1 ≤ (Finset.univ \ d.gseeds).card
    exact card_lt_of_avoid hval (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hbad.1⟩) hbad.2

/-- **The invariant is preserved on non-bad outcomes.** -/
theorem invH_KH (t : (advSpec core).Domain) {d : HState core} (hI : InvH d) (hb : d.bad = false) (z)
    (hz : z ∈ support ((KH core t).run d)) (hzb : z.2.bad = false) : InvH z.2 := by
  rw [KH_run_good core t hb] at hz
  rcases t with (n | (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩) | (⟨⟩ | M)
  · simp only [KH₀, StateT.run_lift, mem_support_bind_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact hI
  · change z ∈ support ((otherH core (.inl (.thash pk a xs))).run d) at hz
    obtain ⟨h1, h2⟩ := support_otherH hI.1 (t := .inl (.thash pk a xs)) (fun R M h => by simp [hIdx] at h) z hz
    exact ⟨h1, by rw [h2.1, h2.2]; exact hI.2⟩
  · obtain ⟨h1, h2⟩ := support_hmsgH hI.1 R (pk, r, m) z hz
    exact ⟨h1, by rw [h2.1, h2.2]; exact hI.2⟩
  · exact support_grindH hI hb W ctr z hz hzb
  · obtain ⟨h1, h2⟩ := support_resetH hI.1 z hz
    exact ⟨h1, by rw [h2.1, h2.2]; exact hI.2⟩
  · exact support_targetH hI hb M z hz hzb

/-- The seed-free queries keep the seeds. -/
theorem sameSeeds_KH_hash {d : HState core} (hI : PInv d) (hb : d.bad = false) (t : (hashSpec core).Domain)
    (ht : NotGrind core t) (z) (hz : z ∈ support ((KH core (.inl (.inr t))).run d)) : SameSeeds d z.2 := by
  rw [KH_run_good core _ hb] at hz
  rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
  · change z ∈ support ((otherH core (.inl (.thash pk a xs))).run d) at hz
    exact (support_otherH hI (t := .inl (.thash pk a xs)) (fun R M h => by simp [hIdx] at h) z hz).2
  · exact (support_hmsgH hI R (pk, r, m) z hz).2
  · exact absurd rfl (ht W ctr)

theorem sameSeeds_KH_unif {d : HState core} (hb : d.bad = false) (n : ℕ) (z)
    (hz : z ∈ support ((KH core (.inl (.inl n))).run d)) : SameSeeds d z.2 := by
  rw [KH_run_good core _ hb] at hz
  simp only [KH₀, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨_, _, rfl⟩ := hz; exact ⟨rfl, rfl⟩

theorem sameSeeds_KH_reset {d : HState core} (hI : PInv d) (hb : d.bad = false) (z)
    (hz : z ∈ support ((KH core (.inr (.inl ()))).run d)) : SameSeeds d z.2 := by
  rw [KH_run_good core _ hb] at hz
  exact (support_resetH hI z hz).2

end SphincsG.ITSR.ITSRGRC.Proof.Union
