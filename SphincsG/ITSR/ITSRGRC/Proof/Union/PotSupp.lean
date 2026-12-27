import SphincsG.ITSR.ITSRGRC.Proof.Union.PotLoop
import SphincsG.ITSR.ITSRGRC.Proof.Union.HopInj
import SphincsG.ITSR.ITSRGRC.Proof.Union.Kernel

/-!
# Support lemmas of the hidden-key game

The invariant `PInv` is preserved by every handler of `KH` (hence along the whole simulation), the
lookup's outcomes are characterised, and the final `H_msg` query of the extended program leaves
its output pair visible on good final states.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### The lookup -/

/-- What the lookup can return on a state satisfying the invariant. -/
def LookupOk (d : HState core) (R : core.Y) (M : HmsgInput core) : Lookup gp core → Prop
  | .visible y => visDig d R M = some y
  | .hidden j y => visDig d R M = none ∧ ∃ p, d.pts[j]? = some p ∧ p.M = M ∧ p.key = none ∧ p.y = y
  | .fresh _ => visDig d R M = none ∧ (hiddenIdx d.pts M).length < (unusedKeys d M).card

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem lookupH_support (d : HState core) (hI : PInv d) (R : core.Y) (M : HmsgInput core) (z)
    (hz : z ∈ support ((lookupH core R M).run d)) : z.2 = d ∧ LookupOk d R M z.1 := by
  refine ⟨lookupH_state d R M z hz, ?_⟩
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
        exact ⟨hv, p, hp, hM, hhid, rfl⟩
      · rename_i hp
        exfalso
        obtain ⟨q, hq, -, -⟩ := hiddenIdx_spec d.pts M j
        rw [hp] at hq
        cases hq
    · rename_i hfind
      simp only [StateT.run_bind, liftM_run_StateT', StateT.run_pure, bind_assoc, pure_bind,
        liftM_self, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨y, -, rfl⟩ := hz
      refine ⟨hv, ?_⟩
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
      omega
  · simp only [StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact hv

/-! ### The handlers -/

omit [Fintype core.W] in
theorem hmsgH_support (d : HState core) (hI : PInv d) (R : core.Y) (M : HmsgInput core) (z)
    (hz : z ∈ support ((hmsgH core R M).run d)) : PInv z.2 ∧ visDig z.2 R M = some z.1 := by
  rw [hmsgH_run, mem_support_bind_iff] at hz
  obtain ⟨⟨r, d₁⟩, hr, hz⟩ := hz
  obtain ⟨hd₁, hok⟩ := lookupH_support d hI R M (r, d₁) hr
  simp only at hd₁ hok
  rw [hd₁] at hz
  rcases r with y | ⟨j, y⟩ | y
  · rw [afterH_run_visible, mem_support_pure_iff] at hz
    subst hz
    exact ⟨hI, hok⟩
  · obtain ⟨hv, p, hp, hM, hk, hy⟩ := hok
    rw [afterH_run_hidden, mem_support_pure_iff] at hz
    subst hz
    have hI' := pinv_expose hI hv hp hM hk
    refine ⟨hI', ?_⟩
    have hc : d.cache (hIdx core R M) = none := ((visDig_eq_none_iff d R M).1 hv).1
    have hmem : ({ p with key := some R } : HPt gp core) ∈ setKey d.pts j R :=
      List.mem_of_getElem? (i := j) (by rw [setKey, List.getElem?_modify_eq, hp]; rfl)
    exact (visDig_eq_some_iff hI'.keyInj R M y).2 (Or.inr ⟨hc, _, hmem, rfl, hM, hy⟩)
  · obtain ⟨hv, hlt⟩ := hok
    rw [afterH_run_fresh, mem_support_pure_iff] at hz
    subst hz
    exact ⟨pinv_fresh_pair hI hv hlt y, visDig_of_cache (QueryCache.cacheQuery_self _ _ _)⟩

omit [Fintype core.W] in
theorem otherH_support (d : HState core) (hI : PInv d) (t : (hashSpec core).Domain) (ht : NotHmsg core t)
    (z) (hz : z ∈ support ((otherH core t).run d)) : PInv z.2 := by
  rw [otherH_run] at hz
  split at hz
  · rw [mem_support_pure_iff] at hz; subst hz; exact hI
  · rw [mem_support_bind_iff] at hz
    obtain ⟨u, -, hz⟩ := hz
    rw [mem_support_pure_iff] at hz; subst hz
    exact pinv_cache_other hI u ht

theorem grindH_support (d : HState core) (hI : PInv d) (W : core.W) (ctr : ℕ) (z)
    (hz : z ∈ support ((grindH core W ctr).run d)) : PInv z.2 := by
  unfold grindH at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  split_ifs at hz with hW
  · exact otherH_support d hI _ (notHmsg_gIdx core W ctr) z hz
  · simp only [StateT.run_bind, liftM_run_StateT', bind_assoc, pure_bind, liftM_self,
      mem_support_bind_iff] at hz
    obtain ⟨κ, -, hz⟩ := hz
    split_ifs at hz with hκ
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_lift, pure_bind, mem_support_bind_iff,
        mem_support_pure_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact pinv_seeds hI _ _ _
    · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hz
      exact otherH_support _ (pinv_seeds hI _ _ _) _ (notHmsg_gIdx core W ctr) z hz

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem resetH_support (d : HState core) (hI : PInv d) (z)
    (hz : z ∈ support ((resetH core).run d)) : PInv z.2 := by
  simp only [resetH, StateT.run_bind, liftM_run_StateT', StateT.run_modify, StateT.run_pure,
    bind_assoc, pure_bind, liftM_self, mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨P, -, rfl⟩ := hz
  exact pinv_setPrep hI P

/-! ### The loop -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem afterA_support (M : HmsgInput core) (R : core.Y) (cont)
    (hcont : ∀ d' : HState core, PInv d' → ∀ z ∈ support (cont.run d'), PInv z.2)
    (r : Lookup gp core) (d : HState core) (hI : PInv d) (hok : LookupOk d R M r) :
    ∀ z ∈ support ((afterA M R cont r).run d), PInv z.2 := by
  intro z hz
  rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf r.dig) with _ | i
  · rcases r with y | ⟨j, y⟩ | y
    · rw [afterA_run_miss_visible d M R cont y hslot] at hz; exact hcont d hI z hz
    · rw [afterA_run_miss_hidden d M R cont j y hslot] at hz; exact hcont d hI z hz
    · rw [afterA_run_miss_fresh d M R cont y hslot] at hz
      exact hcont _ (pinv_miss_fresh hI hok.1 hok.2 y) z hz
  · rw [afterA_run_hit d M R cont r hslot, mem_support_bind_iff] at hz
    obtain ⟨I', -, hz⟩ := hz
    rw [mem_support_pure_iff] at hz
    subst hz
    rcases r with y | ⟨j, y⟩ | y
    · exact pinv_record hI (d.Prep.set i I') (R, M, y) hok
    · obtain ⟨hv, p, hp, hM, hk, rfl⟩ := hok
      exact pinv_hit_hidden hI hv hp hM hk (d.Prep.set i I')
    · exact pinv_hit_fresh hI hok.1 hok.2 y (d.Prep.set i I')

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem loopH_support (M : HmsgInput core) :
    ∀ (fuel : ℕ) (d : HState core), PInv d → ∀ z ∈ support ((loopH core M fuel).run d), PInv z.2
  | 0, d, hI, z, hz => by
      simp only [loopH, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz; exact hI
  | fuel + 1, d, hI, z, hz => by
      simp only [loopH] at hz
      rw [attemptH_run, mem_support_bind_iff] at hz
      obtain ⟨R, -, hz⟩ := hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨z₁, hz₁, hz⟩ := hz
      obtain ⟨hd₁, hok⟩ := lookupH_support d hI R M z₁ hz₁
      rw [hd₁] at hz
      exact afterA_support M R _ (fun d' hI' z hz => loopH_support M fuel d' hI' z hz) z₁.1 d hI hok z hz

omit [DecidableEq core.AdrsKey] in
theorem targetH_support (d : HState core) (hI : PInv d) (M : HmsgInput core) (z)
    (hz : z ∈ support ((targetH core M).run d)) : PInv z.2 := by
  simp only [targetH, StateT.run_bind, StateT.run_get, pure_bind, liftM_run_StateT', bind_assoc,
    liftM_self, mem_support_bind_iff] at hz
  obtain ⟨κ, -, W, -, hz⟩ := hz
  split_ifs at hz with hW
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
    subst hz
    exact pinv_seeds hI _ _ _
  · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hz
    exact loopH_support M gp.params.L _ (pinv_seeds hI d.gseeds (d.tcount + 1) d.bad) z hz

/-- **The invariant is preserved by every query.** -/
theorem KH_pinv (t : (advSpec core).Domain) (d : HState core) (hI : PInv d) :
    ∀ z ∈ support ((KH core t).run d), PInv z.2 := by
  intro z hz
  by_cases hb : d.bad = true
  · rw [KH_run_bad core t hb] at hz
    rw [garbage_support core t d z hz]; exact hI
  · rw [KH_run_good core t (by simpa using hb)] at hz
    rcases t with (n | t) | (⟨⟩ | M)
    · simp only [KH₀, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact hI
    · rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
      · change z ∈ support ((otherH core (.inl (.thash pk a xs))).run d) at hz
        exact otherH_support d hI (.inl (.thash pk a xs)) (fun R M h => by simp [hIdx] at h) z hz
      · exact (hmsgH_support d hI R (pk, r, m) z hz).1
      · exact grindH_support d hI W ctr z hz
    · exact resetH_support d hI z hz
    · exact targetH_support d hI M z hz

/-- The invariant holds on every reachable state of a simulation from a state satisfying it. -/
theorem simulateQ_KH_pinv {α : Type} (oa : OracleComp (advSpec core) α) (d : HState core) (hI : PInv d) :
    ∀ z ∈ support ((simulateQ (KH core) oa).run d), PInv z.2 :=
  bad_of_mem_support_simulateQ (KH core) PInv (fun t s hs => KH_pinv t s hs) oa d hI

/-! ### The final query of the extended program -/

/-- On a good final state, the output pair of the extended program is visible with its digest. -/
theorem ext_support_vis (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) (d : HState core) (hI : PInv d) (z)
    (hz : z ∈ support ((simulateQ (KH core) (ext core adv Prep₀)).run d)) (hb : z.2.bad = false) :
    visDig z.2 z.1.1 z.1.2.1 = some z.1.2.2 := by
  unfold ext at hz
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, StateT.run_bind,
    StateT.run_pure] at hz
  obtain ⟨⟨⟨R, M⟩, s₁⟩, hs₁, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨⟨y, s₂⟩, hy, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rw [mem_support_pure_iff] at hz; subst hz
  have hI₁ : PInv s₁ := simulateQ_KH_pinv _ d hI _ hs₁
  have hb₁ : s₁.bad = false := by
    by_contra h
    have := KH_bad_mono core _ s₁ (by simpa using h) (y, s₂) hy
    simp only at this hb
    rw [this] at hb; cases hb
  rw [KH_run_good core _ hb₁] at hy
  obtain ⟨pk, root, m⟩ := M
  exact (hmsgH_support s₁ hI₁ R (pk, root, m) (y, s₂) hy).2

end SphincsG.ITSR.ITSRGRC.Proof.Union
