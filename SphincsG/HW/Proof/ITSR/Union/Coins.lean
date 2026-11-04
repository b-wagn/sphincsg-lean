import SphincsG.HW.Proof.ITSR.Union.PotSupp
import SphincsG.HW.Proof.ITSR.RomBound

/-!
# The seed coins of the hidden-key game

The bad event of `KH` (a target's seed coinciding with a queried or an earlier target's seed, or
an adversary's grind seed hitting a forgotten target seed) is bounded by a potential on the seed
bookkeeping: `Ψc b d = bT (g + tcount + bG + bT)/|𝒲| + bG (tcount + bT) (|𝒲| − g − bG)⁻¹` on
good states (`g` known seeds, `tcount` targets so far), `1` on bad states.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.Proof.ITSR.Union

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### The seed fields along the handlers -/

/-- The seed bookkeeping of `d'` agrees with that of `d`. -/
def SeedFields (d d' : HState core) : Prop :=
  d'.bad = d.bad ∧ d'.gseeds = d.gseeds ∧ d'.tcount = d.tcount

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem SeedFields.refl (d : HState core) : SeedFields d d := ⟨rfl, rfl, rfl⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem SeedFields.trans {d d₁ d₂ : HState core} (h : SeedFields d d₁) (h' : SeedFields d₁ d₂) :
    SeedFields d d₂ :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

omit [Fintype core.W] in
theorem hmsgH_seedFields (d : HState core) (R : core.Y) (M : HmsgInput core) (z)
    (hz : z ∈ support ((hmsgH core R M).run d)) : SeedFields d z.2 := by
  rw [hmsgH_run, mem_support_bind_iff] at hz
  obtain ⟨⟨r, d₁⟩, hr, hz⟩ := hz
  have hd₁ := lookupH_state d R M (r, d₁) hr
  simp only at hd₁
  rw [hd₁] at hz
  rcases r with y | ⟨j, y⟩ | y
  · rw [afterH_run_visible, mem_support_pure_iff] at hz; subst hz; exact SeedFields.refl d
  · rw [afterH_run_hidden, mem_support_pure_iff] at hz; subst hz; exact ⟨rfl, rfl, rfl⟩
  · rw [afterH_run_fresh, mem_support_pure_iff] at hz; subst hz; exact ⟨rfl, rfl, rfl⟩

omit [Fintype core.Y] [Fintype core.W] in
theorem otherH_seedFields (d : HState core) (t : (hashSpec core).Domain) (z)
    (hz : z ∈ support ((otherH core t).run d)) : SeedFields d z.2 := by
  rw [otherH_run] at hz
  split at hz
  · rw [mem_support_pure_iff] at hz; subst hz; exact SeedFields.refl d
  · rw [mem_support_bind_iff] at hz
    obtain ⟨u, -, hz⟩ := hz
    rw [mem_support_pure_iff] at hz; subst hz
    exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem resetH_seedFields (d : HState core) (z)
    (hz : z ∈ support ((resetH core).run d)) : SeedFields d z.2 := by
  simp only [resetH, StateT.run_bind, liftM_run_StateT', StateT.run_modify, StateT.run_pure,
    bind_assoc, pure_bind, liftM_self, mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨P, -, rfl⟩ := hz
  exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem afterA_seedFields (M : HmsgInput core) (R : core.Y) (cont)
    (hcont : ∀ d' : HState core, ∀ z ∈ support (cont.run d'), SeedFields d' z.2)
    (r : Lookup gp core) (d : HState core) :
    ∀ z ∈ support ((afterA M R cont r).run d), SeedFields d z.2 := by
  intro z hz
  rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf r.dig) with _ | i
  · rcases r with y | ⟨j, y⟩ | y
    · rw [afterA_run_miss_visible d M R cont y hslot] at hz; exact hcont d z hz
    · rw [afterA_run_miss_hidden d M R cont j y hslot] at hz; exact hcont d z hz
    · rw [afterA_run_miss_fresh d M R cont y hslot] at hz
      exact (hcont { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] } z hz)
  · rw [afterA_run_hit d M R cont r hslot, mem_support_bind_iff] at hz
    obtain ⟨I', -, hz⟩ := hz
    rw [mem_support_pure_iff] at hz
    subst hz
    exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem loopH_seedFields (M : HmsgInput core) :
    ∀ (fuel : ℕ) (d : HState core), ∀ z ∈ support ((loopH core M fuel).run d), SeedFields d z.2
  | 0, d, z, hz => by
      simp only [loopH, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz; exact SeedFields.refl d
  | fuel + 1, d, z, hz => by
      simp only [loopH] at hz
      rw [attemptH_run, mem_support_bind_iff] at hz
      obtain ⟨R, -, hz⟩ := hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨z₁, hz₁, hz⟩ := hz
      rw [lookupH_state d R M z₁ hz₁] at hz
      exact afterA_seedFields M R _ (fun d' z hz => loopH_seedFields M fuel d' z hz) z₁.1 d z hz

/-! ### The invariant -/

/-- The targets so far fit into the seeds the adversary did not query (unless bad). -/
def CInv (d : HState core) : Prop := d.bad = true ∨ d.tcount ≤ (Finset.univ \ d.gseeds).card

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
theorem cinv_of_seedFields {d d' : HState core} (h : SeedFields d d') (hI : CInv d) : CInv d' := by
  unfold CInv
  rw [h.1, h.2.1, h.2.2]
  exact hI

omit [Fintype core.Y] in
theorem grindH_cinv (d : HState core) (hI : CInv d) (hb : d.bad = false) (W : core.W) (ctr : ℕ) (z)
    (hz : z ∈ support ((grindH core W ctr).run d)) : CInv z.2 := by
  unfold grindH at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  split_ifs at hz with hW
  · exact cinv_of_seedFields (otherH_seedFields d (gIdx core W ctr) z hz) hI
  · simp only [StateT.run_bind, liftM_run_StateT', bind_assoc, pure_bind, liftM_self,
      mem_support_bind_iff] at hz
    obtain ⟨κ, hκ, hz⟩ := hz
    split_ifs at hz with hκW
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_lift, pure_bind, mem_support_bind_iff,
        mem_support_pure_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact Or.inl rfl
    · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hz
      refine cinv_of_seedFields (otherH_seedFields { d with gseeds := insert W d.gseeds } (gIdx core W ctr) z hz) ?_
      have hle : d.tcount ≤ (Finset.univ \ d.gseeds).card := by
        rcases hI with hI | hI
        · rw [hb] at hI; cases hI
        · exact hI
      have hval := valid_of_mem_support_assignF _ hle hκ
      refine Or.inr ?_
      show d.tcount ≤ (Finset.univ \ insert W d.gseeds).card
      have hsub : used κ ⊆ Finset.univ \ insert W d.gseeds := by
        intro x hx
        rw [mem_used] at hx
        obtain ⟨j, rfl⟩ := hx
        have := hval.2 j
        rw [Finset.mem_sdiff] at this ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hκW ⟨j, h⟩, this.2⟩
      have := Finset.card_le_card hsub
      rwa [card_used_of_injective hval.1] at this

omit [DecidableEq core.AdrsKey] in
theorem targetH_cinv (d : HState core) (hI : CInv d) (hb : d.bad = false) (M : HmsgInput core) (z)
    (hz : z ∈ support ((targetH core M).run d)) : CInv z.2 := by
  simp only [targetH, StateT.run_bind, StateT.run_get, pure_bind, liftM_run_StateT', bind_assoc,
    liftM_self, mem_support_bind_iff] at hz
  obtain ⟨κ, hκ, W, -, hz⟩ := hz
  split_ifs at hz with hW
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
    subst hz
    exact Or.inl rfl
  · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hz
    refine cinv_of_seedFields (loopH_seedFields M gp.params.L _ z hz) ?_
    have hle : d.tcount ≤ (Finset.univ \ d.gseeds).card := by
      rcases hI with hI | hI
      · rw [hb] at hI; cases hI
      · exact hI
    have hval := valid_of_mem_support_assignF _ hle hκ
    rw [not_or] at hW
    refine Or.inr ?_
    show d.tcount + 1 ≤ (Finset.univ \ d.gseeds).card
    have hsub : insert W (used κ) ⊆ Finset.univ \ d.gseeds := by
      intro x hx
      rw [Finset.mem_insert, mem_used] at hx
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | ⟨j, rfl⟩
      · exact hW.1
      · exact (Finset.mem_sdiff.1 (hval.2 j)).2
    have hW' : W ∉ used κ := by
      rw [mem_used]; rintro ⟨j, hj⟩; exact hW.2 ⟨j, hj⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hW', card_used_of_injective hval.1] at this

/-- **The invariant is preserved by every query.** -/
theorem KH_cinv (t : (advSpec core).Domain) (d : HState core) (hI : CInv d) :
    ∀ z ∈ support ((KH core t).run d), CInv z.2 := by
  intro z hz
  by_cases hb : d.bad = true
  · rw [KH_run_bad core t hb] at hz
    rw [garbage_support core t d z hz]; exact hI
  · have hb' : d.bad = false := by simpa using hb
    rw [KH_run_good core t hb'] at hz
    rcases t with (n | t) | (⟨⟩ | M)
    · simp only [KH₀, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact hI
    · rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
      · change z ∈ support ((otherH core (.inl (.thash pk a xs))).run d) at hz
        exact cinv_of_seedFields (otherH_seedFields d (.inl (.thash pk a xs)) z hz) hI
      · exact cinv_of_seedFields (hmsgH_seedFields d R (pk, r, m) z hz) hI
      · exact grindH_cinv d hI hb' W ctr z hz
    · exact cinv_of_seedFields (resetH_seedFields d z hz) hI
    · exact targetH_cinv d hI hb' M z hz

/-! ### The potential -/

/-- The pairs of target queries not yet both made: the past targets paired with the future ones,
and the pairs among the future ones. A pair collides with probability `1/|𝒲|`. -/
def pairsT (b : Budget) (d : HState core) : ℕ := b.target * d.tcount + b.target.choose 2

/-- The pairs of a target query and a grind query not yet both made: a past target with a future
grind query, a future target with a past or future grind query. The grind query hits the
target's seed with probability at most `1/(|𝒲| - q_G)`. -/
def pairsG (b : Budget) (d : HState core) : ℕ :=
  d.tcount * b.grind + b.target * (d.gseeds.card + b.grind)

/-- The seed potential: on a good state, the union bound over the unresolved pairs of seeds;
`1` on a bad state. -/
noncomputable def Ψc (b : Budget) (d : HState core) : ℝ≥0∞ :=
  if d.bad then 1 else
    (pairsT b d : ℝ≥0∞) * (Fintype.card core.W : ℝ≥0∞)⁻¹ +
      (pairsG b d : ℝ≥0∞) *
        ((Fintype.card core.W : ℝ≥0∞) - ((d.gseeds.card + b.grind : ℕ) : ℝ≥0∞))⁻¹

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
theorem Ψc_bad (b : Budget) {d : HState core} (h : d.bad = true) : Ψc b d = 1 := by
  simp [Ψc, h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
theorem Ψc_congr (b : Budget) {d d' : HState core} (h : SeedFields d d') : Ψc b d' = Ψc b d := by
  unfold Ψc pairsT pairsG
  rw [h.1, h.2.1, h.2.2]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
theorem Ψc_mono (b b' : Budget) (d : HState core) (h : b ≤ b') : Ψc b d ≤ Ψc b' d := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨b1', b2', b3', b4'⟩ := b'
  simp only [Prod.le_def] at h
  obtain ⟨-, h2, -, h4⟩ := h
  unfold Ψc
  split_ifs
  · exact le_rfl
  have hT : pairsT (b1, b2, b3, b4) d ≤ pairsT (b1', b2', b3', b4') d := by
    unfold pairsT
    simp only [Budget.target]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h4) (Nat.choose_le_choose 2 h4)
  have hG : pairsG (b1, b2, b3, b4) d ≤ pairsG (b1', b2', b3', b4') d := by
    unfold pairsG
    simp only [Budget.grind, Budget.target]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul h4 (Nat.add_le_add_left h2 _))
  have hinv : ((Fintype.card core.W : ℝ≥0∞) - ((d.gseeds.card + b2 : ℕ) : ℝ≥0∞))⁻¹ ≤
      ((Fintype.card core.W : ℝ≥0∞) - ((d.gseeds.card + b2' : ℕ) : ℝ≥0∞))⁻¹ := by
    refine ENNReal.inv_le_inv.2 (tsub_le_tsub_left ?_ _)
    exact_mod_cast Nat.add_le_add_left h2 _
  simp only [Budget.grind]
  exact add_le_add (mul_le_mul' (by exact_mod_cast hT) le_rfl) (mul_le_mul' (by exact_mod_cast hG) hinv)

theorem le_add_budget (b c : Budget) : b ≤ b + c := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨c1, c2, c3, c4⟩ := c
  simp [Prod.le_def]

/-! ### The steps -/

theorem stepc_bad (t : (advSpec core).Domain) (b b' : Budget) {d : HState core} (hd : d.bad = true) :
    expect ((KH core t).run d) (fun z => Ψc b z.2) ≤ Ψc b' d := by
  rw [KH_run_bad core t hd, Ψc_bad b' hd]
  refine expect_le_of_le fun z hz => ?_
  rw [garbage_support core t d z hz, Ψc_bad b hd]

/-- A query that keeps the seed fields. -/
theorem stepc_keep (t : (advSpec core).Domain) (b : Budget) {d : HState core} (hb : d.bad = false)
    (hsf : ∀ z ∈ support ((KH₀ core t).run d), SeedFields d z.2) :
    expect ((KH core t).run d) (fun z => Ψc b z.2) ≤ Ψc (b + cost core t) d := by
  rw [KH_run_good core t hb]
  refine expect_le_of_le fun z hz => ?_
  rw [Ψc_congr b (hsf z hz)]
  exact Ψc_mono b _ d (le_add_budget b _)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The union bound over the slots. -/
theorem ite_exists_le_sum {h : ℕ} (κ : Fin h → core.W) (W : core.W) :
    (if ∃ j, κ j = W then (1 : ℝ≥0∞) else 0) ≤ ∑ j : Fin h, if κ j = W then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨j, hj⟩ := hex
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    rw [if_pos hj]
  · exact zero_le

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
/-- The probability that the injection hits a given slot of `A`. -/
theorem expect_assignF_hit_le (A : Finset core.W) {h : ℕ} (hh : h ≤ A.card) {W : core.W} (hW : W ∈ A) :
    expect (assignF A h) (fun κ => if ∃ j, κ j = W then (1 : ℝ≥0∞) else 0) ≤
      (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹ := by
  unfold expect
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (ite_exists_le_sum κ W) zero_le).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_assignF_hit A hh _ hW]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
theorem card_univ_sdiff (s : Finset core.W) :
    ((Finset.univ \ s).card : ℝ≥0∞) = (Fintype.card core.W : ℝ≥0∞) - (s.card : ℝ≥0∞) := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, ENNReal.natCast_sub]

/-- **`H^grind` queries.** -/
theorem stepc_grind (W : core.W) (ctr : ℕ) (b : Budget) (d : HState core) (hI : CInv d) :
    expect ((KH core (.inl (.inr (gIdx core W ctr)))).run d) (fun z => Ψc b z.2) ≤
      Ψc (b + cost core (.inl (.inr (gIdx core W ctr)))) d := by
  by_cases hb : d.bad = true
  · exact stepc_bad _ b _ hb
  · have hb' : d.bad = false := by simpa using hb
    rw [cost_grind, KH_run_good core _ hb']
    simp only [KH₀, grindH, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hW
    · refine expect_le_of_le fun z hz => ?_
      rw [Ψc_congr b (otherH_seedFields d (gIdx core W ctr) z hz)]
      exact Ψc_mono b _ d (le_add_budget b _)
    · simp only [StateT.run_bind, liftM_run_StateT', bind_assoc, pure_bind, expect_bind, liftM_self]
      have hle : d.tcount ≤ (Finset.univ \ d.gseeds).card := by
        rcases hI with hI | hI
        · rw [hb'] at hI; cases hI
        · exact hI
      have hWA : W ∈ Finset.univ \ d.gseeds := by simp [hW]
      set d' : HState core := { d with gseeds := insert W d.gseeds } with hd'
      -- pointwise in the injection
      have hκ : ∀ κ : Fin d.tcount → core.W,
          expect ((if ∃ j, κ j = W then
              (do set { d with gseeds := insert W d.gseeds, bad := true }
                  StateT.lift ($ᵗ core.Y : ProbComp _) : StateT (HState core) ProbComp core.Y)
            else (do set d'; otherH core (gIdx core W ctr))).run d) (fun z => Ψc b z.2) ≤
            (if ∃ j, κ j = W then 1 else 0) + Ψc b d' := by
        intro κ
        split_ifs with hex
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_lift, pure_bind, expect_bind,
            expect_pure]
          refine (expect_le_of_le fun u _ => le_of_eq (Ψc_bad b rfl)).trans le_self_add
        · simp only [StateT.run_bind, StateT.run_set, pure_bind, zero_add]
          refine expect_le_of_le fun z hz => le_of_eq ?_
          exact Ψc_congr b (otherH_seedFields d' (gIdx core W ctr) z hz)
      refine (expect_mono fun κ _ => hκ κ).trans ?_
      rw [expect_add]
      refine (add_le_add (expect_assignF_hit_le _ hle hWA) (expect_const_le _ _)).trans ?_
      rw [card_univ_sdiff]
      -- the algebra
      have hg : (insert W d.gseeds).card = d.gseeds.card + 1 := Finset.card_insert_of_notMem hW
      have hinv : ((Fintype.card core.W : ℝ≥0∞) - (d.gseeds.card : ℝ≥0∞))⁻¹ ≤
          ((Fintype.card core.W : ℝ≥0∞) - ((d.gseeds.card + 1 + b.grind : ℕ) : ℝ≥0∞))⁻¹ := by
        refine ENNReal.inv_le_inv.2 (tsub_le_tsub_left ?_ _)
        exact_mod_cast Nat.le_add_right_of_le (Nat.le_add_right _ _)
      have h1 : (d.tcount : ℝ≥0∞) * ((Fintype.card core.W : ℝ≥0∞) - (d.gseeds.card : ℝ≥0∞))⁻¹ ≤
          (d.tcount : ℝ≥0∞) *
            ((Fintype.card core.W : ℝ≥0∞) - ((d.gseeds.card + 1 + b.grind : ℕ) : ℝ≥0∞))⁻¹ :=
        mul_le_mul' le_rfl hinv
      refine (add_le_add h1 le_rfl).trans (le_of_eq ?_)
      obtain ⟨b1, b2, b3, b4⟩ := b
      have hbad' : d'.bad = false := hb'
      have hT : pairsT (b1, b2, b3, b4) d' = pairsT (b1, b2 + 1, b3, b4) d := rfl
      have hG : pairsG (b1, b2 + 1, b3, b4) d = pairsG (b1, b2, b3, b4) d' + d.tcount := by
        unfold pairsG
        simp only [Budget.grind, Budget.target, hd', hg]
        ring
      simp only [Ψc, hbad', hb', Bool.false_eq_true, if_false, Budget.grind,Prod.mk_add_mk, add_zero, hT, hG]
      have hgs : d'.gseeds.card = d.gseeds.card + 1 := hg
      rw [hgs]
      have e1 : d.gseeds.card + (b2 + 1) = d.gseeds.card + 1 + b2 := by omega
      rw [e1]
      push_cast
      ring

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
/-- The probability that a uniform seed is known or hits the injection. -/
theorem card_filter_seed_le (G : Finset core.W) {h : ℕ} (κ : Fin h → core.W) :
    ((Finset.univ.filter fun W : core.W => W ∈ G ∨ ∃ j, κ j = W).card : ℝ≥0∞) ≤
      (G.card : ℝ≥0∞) + h := by
  have hsub : (Finset.univ.filter fun W : core.W => W ∈ G ∨ ∃ j, κ j = W) ⊆ G ∪ used κ := by
    intro W hW
    rw [Finset.mem_filter] at hW
    rw [Finset.mem_union, mem_used]
    exact hW.2
  have h1 := Finset.card_le_card hsub
  have h2 : (used κ).card ≤ h := by
    unfold used
    exact (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h3 := Finset.card_union_le G (used κ)
  exact_mod_cast h1.trans (h3.trans (Nat.add_le_add_left h2 _))

/-- **`Target` queries.** -/
theorem stepc_target (M : HmsgInput core) (b : Budget) (d : HState core) :
    expect ((KH core (.inr (.inr M))).run d) (fun z => Ψc b z.2) ≤
      Ψc (b + cost core (.inr (.inr M))) d := by
  by_cases hb : d.bad = true
  · exact stepc_bad _ b _ hb
  · have hb' : d.bad = false := by simpa using hb
    rw [cost_target, KH_run_good core _ hb']
    simp only [KH₀, targetH, StateT.run_bind, StateT.run_get, pure_bind, liftM_run_StateT', bind_assoc,
      liftM_self, expect_bind]
    set d' : HState core := { d with tcount := d.tcount + 1 } with hd'
    refine expect_le_of_le fun κ _ => ?_
    have hW : ∀ W : core.W,
        expect ((if W ∈ d.gseeds ∨ ∃ j, κ j = W then
            (do set { d with bad := true }; pure none : StateT (HState core) ProbComp _)
          else (do set d'; loopH core M gp.params.L)).run d) (fun z => Ψc b z.2) ≤
          (if W ∈ d.gseeds ∨ ∃ j, κ j = W then 1 else 0) + Ψc b d' := by
      intro W
      split_ifs with hc
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, expect_pure]
        rw [Ψc_bad b rfl]
        exact le_self_add
      · simp only [StateT.run_bind, StateT.run_set, pure_bind, zero_add]
        refine expect_le_of_le fun z hz => le_of_eq ?_
        exact Ψc_congr b (loopH_seedFields M gp.params.L d' z hz)
    refine (expect_mono fun W _ => hW W).trans ?_
    rw [expect_add]
    refine (add_le_add le_rfl (expect_const_le _ _)).trans ?_
    rw [expect_uniform, ← Finset.mul_sum, Finset.sum_boole]
    refine (add_le_add (mul_le_mul_of_nonneg_left (card_filter_seed_le d.gseeds κ) zero_le) le_rfl).trans ?_
    obtain ⟨b1, b2, b3, b4⟩ := b
    have hbad' : d'.bad = false := hb'
    have hc : (b4 + 1).choose 2 = b4 + b4.choose 2 := by
      have := Nat.choose_succ_succ b4 1
      simpa [Nat.choose_one_right] using this
    have hT : pairsT (b1, b2, b3, b4 + 1) d = pairsT (b1, b2, b3, b4) d' + d.tcount := by
      unfold pairsT
      simp only [Budget.target, hd', hc]
      ring
    have hG : pairsG (b1, b2, b3, b4 + 1) d = pairsG (b1, b2, b3, b4) d' + d.gseeds.card := by
      unfold pairsG
      simp only [Budget.grind, Budget.target, hd']
      ring
    have key : Ψc (b1, b2, b3, b4 + 1) d =
        Ψc (b1, b2, b3, b4) d' + (d.tcount : ℝ≥0∞) * (Fintype.card core.W : ℝ≥0∞)⁻¹ +
          (d.gseeds.card : ℝ≥0∞) *
            ((Fintype.card core.W : ℝ≥0∞) - ((d.gseeds.card + b2 : ℕ) : ℝ≥0∞))⁻¹ := by
      simp only [Ψc, hbad', hb', Bool.false_eq_true, if_false, Budget.grind,hT, hG]
      have hgs : d'.gseeds.card = d.gseeds.card := rfl
      rw [hgs]
      push_cast
      ring
    rw [show ((b1, b2, b3, b4) : Budget) + (0, 0, 0, 1) = (b1, b2, b3, b4 + 1) from rfl, key]
    have hinv : (Fintype.card core.W : ℝ≥0∞)⁻¹ ≤
        ((Fintype.card core.W : ℝ≥0∞) - ((d.gseeds.card + b2 : ℕ) : ℝ≥0∞))⁻¹ :=
      ENNReal.inv_le_inv.2 tsub_le_self
    calc (Fintype.card core.W : ℝ≥0∞)⁻¹ * ((d.gseeds.card : ℝ≥0∞) + d.tcount) + Ψc (b1, b2, b3, b4) d'
        = Ψc (b1, b2, b3, b4) d' + (d.tcount : ℝ≥0∞) * (Fintype.card core.W : ℝ≥0∞)⁻¹ +
          (d.gseeds.card : ℝ≥0∞) * (Fintype.card core.W : ℝ≥0∞)⁻¹ := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hinv)

/-- **All queries.** -/
theorem stepc_all (t : (advSpec core).Domain) (b : Budget) (d : HState core) (hI : CInv d) :
    expect ((KH core t).run d) (fun z => Ψc b z.2) ≤ Ψc (b + cost core t) d := by
  by_cases hb : d.bad = true
  · exact stepc_bad t b _ hb
  · have hb' : d.bad = false := by simpa using hb
    rcases t with (n | t) | (⟨⟩ | M)
    · refine stepc_keep _ b hb' fun z hz => ?_
      simp only [KH₀, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact SeedFields.refl d
    · rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
      · refine stepc_keep _ b hb' fun z hz => ?_
        change z ∈ support ((otherH core (.inl (.thash pk a xs))).run d) at hz
        exact otherH_seedFields d (.inl (.thash pk a xs)) z hz
      · exact stepc_keep _ b hb' fun z hz => hmsgH_seedFields d R (pk, r, m) z hz
      · exact stepc_grind W ctr b d hI
    · exact stepc_keep _ b hb' fun z hz => resetH_seedFields d z hz
    · exact stepc_target M b d

/-! ### The bound -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
theorem one_le_Ψc_of_bad {d : HState core} (h : d.bad = true) : 1 ≤ Ψc 0 d := by
  rw [Ψc_bad 0 h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
theorem cinv_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) : CInv (initH core Prep₀) :=
  Or.inr (Nat.zero_le _)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] in
theorem Ψc_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) (q₁ q₂ qH qG : ℕ) :
    Ψc (qH + 1, qG, q₁, q₂) (initH core Prep₀) =
      (q₂.choose 2 : ℝ≥0∞) / (Fintype.card core.W : ℝ≥0∞) +
        (qG : ℝ≥0∞) * q₂ * ((Fintype.card core.W : ℝ≥0∞) - (qG : ℕ))⁻¹ := by
  simp [Ψc, pairsT, pairsG, initH, Budget.grind, Budget.target, div_eq_mul_inv]
  ring

/-- **The probability of the bad event** of the hidden-key game. -/
theorem bad_le_coins (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (q₁ q₂ qH qG : ℕ) (hq : adv.QueryBound q₁ q₂) (hH : HmsgQueryBound adv qH)
    (hG : GrindQueryBound adv qG) (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    Pr[fun z : (core.Y × HmsgInput core × Dig gp) × HState core => z.2.bad = true |
        (simulateQ (KH core) (ext core adv Prep₀)).run (initH core Prep₀)] ≤
      (q₂.choose 2 : ℝ≥0∞) / (Nat.card core.W : ℝ≥0∞) +
        (qG : ℝ≥0∞) * q₂ * ((Nat.card core.W : ℝ≥0∞) - (qG : ℕ))⁻¹ := by
  rw [Nat.card_eq_fintype_card, ← Ψc_initH Prep₀ q₁ q₂ qH qG]
  exact probEvent_le_potential_budget_inv (P₁ := IsHmsgQuery core) (P₂ := IsGrindQuery core)
    (P₃ := IsResetQ core) (P₄ := IsTargetQ core) (KH core) Ψc CInv Ψc_mono
    (fun t s hs => KH_cinv t s hs) (fun t b s hs => stepc_all t b s hs) _
    (fun z hz => one_le_Ψc_of_bad hz) _ _ (ext_withinBudget core adv q₁ q₂ qH qG hq hH hG Prep₀) _
    (cinv_initH Prep₀)

end SphincsG.Proof.ITSR.Union
