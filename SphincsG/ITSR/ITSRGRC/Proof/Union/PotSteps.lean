import SphincsG.ITSR.ITSRGRC.Proof.Union.PotInv

/-!
# The step inequalities of the hidden-key potential, I

The potential engine with an invariant (`probEvent_le_potential_budget_inv`), the structural
lemmas on `ΦH` (cache changes at other indices, seed bookkeeping, refills), and the steps for the
uniform, `thash`, `H^grind`, `Reset` and `H_msg` queries. The `Target` step is in
`PotLoop.lean`.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

/-! ### The potential engine with an invariant -/

section engine

variable {ι : Type} {spec : OracleSpec ι} {σ α : Type}
variable (P₁ P₂ P₃ P₄ : ι → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
  [DecidablePred P₄]

theorem tsum_potential_simulateQ_le_budget_inv (impl : QueryImpl spec (StateT σ ProbComp))
    (Φ : Budget → σ → ℝ≥0∞) (Inv : σ → Prop) (hmono : ∀ b b' s, b ≤ b' → Φ b s ≤ Φ b' s)
    (hinv : ∀ (t : ι) (s : σ), Inv s → ∀ z ∈ support ((impl t).run s), Inv z.2)
    (hstep : ∀ (t : ι) (b : Budget) (s : σ), Inv s →
      ∑' z, Pr{let x ← (impl t).run s}[x = z] * Φ b z.2 ≤ Φ (b + queryCost P₁ P₂ P₃ P₄ t) s)
    (oa : OracleComp spec α) (b : Budget)
    (hoa : WithinBudget (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (P₄ := P₄) oa b) (s : σ) (hs : Inv s) :
    ∑' z, Pr{let x ← (simulateQ impl oa).run s}[x = z] * Φ 0 z.2 ≤ Φ b s := by
  induction oa using OracleComp.inductionOn generalizing b s with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure]
      rw [tsum_eq_single (x, s) (fun z hz => by
        let : Decidable ((x, s) = z) := Classical.dec _
        simp [Ne.symm hz])]
      let : Decidable ((x, s) = (x, s)) := Classical.dec _
      simpa [prEvent_pure] using hmono 0 b s (by simp)
  | query_bind t oa ih =>
      obtain ⟨b', rfl, hb'⟩ := hoa.query_bind
      rw [simulateQ_query_bind, StateT.run_bind]
      calc ∑' z, Pr{let x ← (impl t).run s >>= fun u => (simulateQ impl (oa u.1)).run u.2}[x = z] *
            Φ 0 z.2
          = ∑' z, (∑' u, Pr{let x ← (impl t).run s}[x = u] *
              Pr{let x ← (simulateQ impl (oa u.1)).run u.2}[x = z]) * Φ 0 z.2 :=
            tsum_congr fun z => by rw [OracleComp.prEvent_bind_eq_tsum]
        _ = ∑' u, Pr{let x ← (impl t).run s}[x = u] *
              ∑' z, Pr{let x ← (simulateQ impl (oa u.1)).run u.2}[x = z] * Φ 0 z.2 := by
            simp_rw [← ENNReal.tsum_mul_right]
            rw [tsum_comm]
            refine tsum_congr fun u => ?_
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun z => by ring
        _ ≤ ∑' u, Pr{let x ← (impl t).run s}[x = u] * Φ b' u.2 := by
            refine tsum_le_tsum fun u => ?_
            by_cases hu : u ∈ support ((impl t).run s)
            · exact mul_le_mul_of_nonneg_left (ih u.1 b' (hb' u.1) u.2 (hinv t s hs u hu)) zero_le
            · rw [prEvent_eq_zero_of_not_mem_support _ hu]; simp
        _ ≤ Φ (b' + queryCost P₁ P₂ P₃ P₄ t) s := hstep t b' s hs

/-- **Potential bound with budgets and an invariant.** -/
theorem probEvent_le_potential_budget_inv (impl : QueryImpl spec (StateT σ ProbComp))
    (Φ : Budget → σ → ℝ≥0∞) (Inv : σ → Prop) (hmono : ∀ b b' s, b ≤ b' → Φ b s ≤ Φ b' s)
    (hinv : ∀ (t : ι) (s : σ), Inv s → ∀ z ∈ support ((impl t).run s), Inv z.2)
    (hstep : ∀ (t : ι) (b : Budget) (s : σ), Inv s →
      ∑' z, Pr{let x ← (impl t).run s}[x = z] * Φ b z.2 ≤ Φ (b + queryCost P₁ P₂ P₃ P₄ t) s)
    (P : α × σ → Prop) (hP : ∀ z, P z → 1 ≤ Φ 0 z.2) (oa : OracleComp spec α) (b : Budget)
    (hoa : WithinBudget (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (P₄ := P₄) oa b) (s : σ) (hs : Inv s) :
    Pr{let x ← (simulateQ impl oa).run s}[P x] ≤ Φ b s := by
  refine le_trans ?_ (tsum_potential_simulateQ_le_budget_inv P₁ P₂ P₃ P₄ impl Φ Inv hmono hinv
    hstep oa b hoa s hs)
  classical
  rw [OracleComp.prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun z => ?_
  split_ifs with hz
  · exact le_mul_of_one_le_right' (hP z hz)
  · exact zero_le

end engine

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### Structural lemmas on the potential -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ΦEH_congr {d d' : HState core} (hfin : (hmsgSet core d.cache).Finite)
    (hfin' : (hmsgSet core d'.cache).Finite) (b : Budget) (htbl : tbl d' = tbl d)
    (hents : ents d' hfin' = ents d hfin) (hvis : visCnt d' hfin' = visCnt d hfin)
    (hhid : ∀ e, isHid d' e ↔ isHid d e) : ΦEH b d' hfin' = ΦEH b d hfin := by
  unfold ΦEH pieces
  have hew : ew b d' hfin' = ew b d hfin := by unfold ew cY cap; rw [hvis]
  rw [htbl, hents, hew]
  congr 1
  unfold wsum
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold wt
  rw [if_congr (hhid e) rfl rfl]

omit [Fintype core.Y] [Fintype core.W] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A cache change at a non-`H_msg` index does not change the potential. -/
theorem ΦH_cache_other (b : Budget) (d : HState core) {t : (hashSpec core).Domain}
    (u : (hashSpec core).Range t) (ht : NotHmsg core t) :
    ΦH b { d with cache := d.cache.cacheQuery t u } = ΦH b d := by
  unfold ΦH
  simp only
  by_cases hb : d.bad = true
  · simp [hb]
  · have hb' : d.bad = false := by simpa using hb
    rw [ite_eq_right (by simp [hb']), ite_eq_right (by simp [hb'])]
    by_cases hfin : (hmsgSet core d.cache).Finite
    · have hfin' := finite_cache_other' hfin u ht
      rw [dite_eq_left hfin, dite_eq_left hfin']
      exact ΦEH_congr hfin hfin' b (tbl_cache_other d u ht) (ents_cache_other d hfin u ht hfin')
        (visCnt_cache_other d hfin u ht hfin') (fun e => Iff.rfl)
    · rw [dite_eq_right hfin, dite_eq_right (fun h => hfin ((finite_cacheQuery_of_notHmsg core u ht).1 h))]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The seed bookkeeping does not enter the potential. -/
theorem ΦH_seeds (b : Budget) (d : HState core) (G : Finset core.W) (n : ℕ) :
    ΦH b { d with gseeds := G, tcount := n } = ΦH b d := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ΦH_le_one_of_bad (b : Budget) {d : HState core} (h : d.bad = true) : ΦH b d ≤ 1 := by
  rw [ΦH_bad b h]; exact zero_le

/-- Garbage mode: the expected potential of a bad state stays `0`. -/
theorem expect_KH_bad (t : (advSpec core).Domain) (b : Budget) {d : HState core} (hd : d.bad = true) :
    expect ((KH core t).run d) (fun z => ΦH b z.2) = 0 := by
  rw [KH_run_bad core t hd]
  refine le_antisymm (expect_le_of_le fun z hz => ?_) zero_le
  rw [garbage_support core t d z hz, ΦH_bad b hd]

/-! ### The easy steps -/

theorem step_unif (n : ℕ) (b : Budget) (d : HState core) :
    expect ((KH core (.inl (.inl n))).run d) (fun z => ΦH b z.2) ≤
      ΦH (b + cost core (.inl (.inl n))) d := by
  rw [cost_unif, add_zero]
  by_cases hb : d.bad = true
  · rw [expect_KH_bad _ b hb]; exact zero_le
  · rw [KH_run_good core _ (by simpa using hb)]
    simp only [KH₀, StateT.run_lift, expect_bind, expect_pure]
    exact expect_const_le _ _

omit [Fintype core.Y] [Fintype core.W] in
theorem otherH_run (t : (hashSpec core).Domain) (d : HState core) :
    (otherH core t).run d = (match d.cache t with
      | some u => pure (u, d)
      | none => ($ᵗ (hashSpec core).Range t) >>= fun u =>
          pure (u, { d with cache := d.cache.cacheQuery t u })) := by
  unfold otherH
  rcases h : d.cache t with _ | u <;> simp [h, StateT.run_get, StateT.run_set]

omit [Fintype core.Y] [Fintype core.W] in
theorem expect_otherH_le (t : (hashSpec core).Domain) (ht : NotHmsg core t) (b : Budget)
    (d : HState core) : expect ((otherH core t).run d) (fun z => ΦH b z.2) ≤ ΦH b d := by
  rw [otherH_run]
  rcases d.cache t with _ | u
  · simp only [expect_bind, expect_pure]
    refine expect_le_of_le fun u _ => ?_
    rw [ΦH_cache_other b d u ht]
  · simp

theorem step_thash (pk) (a) (xs) (b : Budget) (d : HState core) :
    expect ((KH core (.inl (.inr (.inl (.thash pk a xs))))).run d) (fun z => ΦH b z.2) ≤
      ΦH (b + cost core (.inl (.inr (.inl (.thash pk a xs))))) d := by
  rw [cost_hash_other core _ (fun R M h => by simp [hIdx] at h) (fun W ctr h => by simp [gIdx] at h),
    add_zero]
  by_cases hb : d.bad = true
  · rw [expect_KH_bad _ b hb]; exact zero_le
  · rw [KH_run_good core _ (by simpa using hb)]
    exact expect_otherH_le _ (fun R M h => by simp [hIdx] at h) b d

theorem step_grind (W : core.W) (ctr : ℕ) (b : Budget) (d : HState core) :
    expect ((KH core (.inl (.inr (gIdx core W ctr)))).run d) (fun z => ΦH b z.2) ≤
      ΦH (b + cost core (.inl (.inr (gIdx core W ctr)))) d := by
  rw [cost_grind]
  have hmono : b ≤ b + (0, 1, 0, 0) := by obtain ⟨b1, b2, b3, b4⟩ := b; simp [Prod.le_def]
  refine le_trans ?_ (ΦH_mono b _ d hmono)
  by_cases hb : d.bad = true
  · rw [expect_KH_bad _ b hb]; exact zero_le
  · rw [KH_run_good core _ (by simpa using hb)]
    simp only [KH₀, grindH, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hW
    · exact expect_otherH_le _ (notHmsg_gIdx core W ctr) b d
    · simp only [StateT.run_bind, liftM_run_StateT', bind_assoc, pure_bind, expect_bind, liftM_self]
      refine expect_le_of_le fun κ _ => ?_
      split_ifs with hκ
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_lift, pure_bind, expect_bind,
          expect_pure]
        refine expect_le_of_le fun u _ => ?_
        rw [ΦH_bad b rfl]; exact zero_le
      · simp only [StateT.run_bind, StateT.run_set, pure_bind]
        refine (expect_otherH_le _ (notHmsg_gIdx core W ctr) b _).trans ?_
        exact (ΦH_seeds b d _ _).le

/-! ### The refill -/

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The pieces after a refill, averaged over a uniform prepared list. -/
theorem expect_pieces_prepared (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (E : Finset (Ent gp core))
    (w : ℝ≥0∞) (n F : ℕ) (G : ℝ≥0∞) :
    expect ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B)
        (fun P => pieces ω (T.setPrep P) E w n F G) ≤ pieces ω T E w (n + gp.params.B) F G := by
  unfold pieces wsum avgAT
  simp only [expect_add, expect_mul_left, expect_finset_sum]
  refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_) zero_le) zero_le)
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    unfold candTT
    rw [expect_powSum]
    refine powSum_mono_g fun S _ => ?_
    rcases hy : T.dig e with _ | y
    · rw [gCT_of_none T w _ F e hy S]
      refine expect_le_of_le fun P _ => ?_
      rw [gCT_setPrep]
      simp only [hy]
      exact le_rfl
    · rw [gCT_of_some T w _ F e hy S]
      by_cases hfr : T.Fresh e y
      · have h1 : (fun P => gCT (T.setPrep P) w n F e S) = fun P =>
            cindT T (instOf y) S *
              Fterm (pLeaf gp) (qInst gp) (σST T S y) (uCount P (instOf y)) n (xw gp w) F := by
          funext P
          rw [gCT_setPrep]
          simp only [hy, hfr, ite_true]
        rw [h1, ite_eq_left hfr, expect_mul_left]
        exact mul_le_mul_of_nonneg_left (expect_Fterm_prepared (gp := gp) _ _ _ _ _ _) zero_le
      · rw [ite_eq_right hfr]
        refine expect_le_of_le fun P _ => ?_
        rw [gCT_setPrep]
        simp only [hy, hfr, ite_false]
        exact le_rfl
  · unfold instAT
    rw [expect_powSum]
    refine powSum_mono_g fun S _ => ?_
    simp only [gIT_setPrep]
    rw [expect_mul_left]
    exact mul_le_mul_of_nonneg_left (expect_Fterm_prepared (gp := gp) _ _ _ _ _ _) zero_le

theorem step_reset (b : Budget) (d : HState core) :
    expect ((KH core (.inr (.inl ()))).run d) (fun z => ΦH b z.2) ≤
      ΦH (b + cost core (.inr (.inl ()))) d := by
  rw [cost_reset]
  by_cases hb : d.bad = true
  · rw [expect_KH_bad _ b hb]; exact zero_le
  · have hb' : d.bad = false := by simpa using hb
    rw [KH_run_good core _ hb']
    simp only [KH₀, resetH, StateT.run_bind, liftM_run_StateT', StateT.run_modify, StateT.run_pure,
      bind_assoc, pure_bind, expect_bind, expect_pure, liftM_self]
    by_cases hfin : (hmsgSet core d.cache).Finite
    · have hΦ : ∀ P, ΦH b { d with Prep := P } = ΦEH b { d with Prep := P } hfin :=
        fun P => ΦH_of_finite b (d := { d with Prep := P }) hb' hfin
      simp_rw [hΦ]
      rw [ΦH_of_finite _ hb' hfin]
      unfold ΦEH
      rw [wgt_add_reset, nDraws_add_reset, Fcnt_add_reset]
      have hent : ∀ P, ents { d with Prep := P } hfin = ents d hfin := fun P => rfl
      have hew : ∀ P, ew b { d with Prep := P } hfin = ew b d hfin := fun P => rfl
      have hwt : ∀ P, wt (ew b d hfin) { d with Prep := P } = wt (ew b d hfin) d := fun P => rfl
      have hb2 : resv gp (b + (0, 0, 1, 0)) (ew b d hfin) = resv gp b (ew b d hfin) := by
        obtain ⟨b1, b2, b3, b4⟩ := b; simp [resv, Budget.hmsg, Budget.target]
      have hew2 : ew (b + (0, 0, 1, 0)) d hfin = ew b d hfin := by
        obtain ⟨b1, b2, b3, b4⟩ := b; simp [ew, cY, cap, Budget.hmsg, Budget.target]
      simp_rw [hent, hew, hwt, tbl_setPrep]
      rw [hew2, hb2]
      exact expect_pieces_prepared _ _ _ _ _ _ _
    · have : ∀ P, ΦH b { d with Prep := P } = 1 :=
        fun P => ΦH_of_infinite b (d := { d with Prep := P }) hb' hfin
      simp_rw [this]
      rw [ΦH_of_infinite _ hb' hfin]
      exact expect_const_le _ _

/-! ### Weighted-sum helpers for the exposure accounting -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Raising the hidden weight by `c` adds `c` times the hidden candidates' terms. -/
theorem wsum_wt_add (e₁ c : ℝ≥0∞) (d : HState core) (T : Table gp core) (E : Finset (Ent gp core))
    (w : ℝ≥0∞) (n F : ℕ) :
    wsum (wt (e₁ + c) d) T E w n F =
      wsum (wt e₁ d) T E w n F + c * ∑ e ∈ E.filter (isHid d), candTT T E w n F e := by
  unfold wsum
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold wt
  split_ifs <;> ring

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Changing the weight of one entry to at most `1` costs at most that entry's term. -/
theorem wsum_le_wsum_add_of_changed {ω ω' : Ent gp core → ℝ≥0∞} (T : Table gp core)
    {E : Finset (Ent gp core)} {e₀ : Ent gp core} (he₀ : e₀ ∈ E)
    (hω : ∀ e ∈ E, e ≠ e₀ → ω' e = ω e) (h₀ : ω' e₀ ≤ 1) (w : ℝ≥0∞) (n F : ℕ) :
    wsum ω' T E w n F ≤ wsum ω T E w n F + candTT T E w n F e₀ := by
  unfold wsum
  rw [← Finset.sum_erase_add _ _ he₀, ← Finset.sum_erase_add _ (fun e => ω e * candTT T E w n F e) he₀]
  rw [Finset.sum_congr rfl fun e he => by
    rw [hω e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)]]
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  calc ω' e₀ * candTT T E w n F e₀ ≤ 1 * candTT T E w n F e₀ :=
        mul_le_mul_of_nonneg_right h₀ zero_le
    _ = candTT T E w n F e₀ := one_mul _
    _ ≤ _ := le_add_self

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hiddenIdx_nodup' (pts : List (HPt gp core)) (M : HmsgInput core) : (hiddenIdx pts M).Nodup :=
  List.Nodup.filter _ List.nodup_range

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The hidden points of a message are among the hidden entries. -/
theorem sum_hiddenIdx_le (d : HState core) (hfin : (hmsgSet core d.cache).Finite) (M : HmsgInput core)
    (f : Ent gp core → ℝ≥0∞) :
    ∑ j : Fin (hiddenIdx d.pts M).length, f (.inr ((hiddenIdx d.pts M).get j)) ≤
      ∑ e ∈ (ents d hfin).filter (isHid d), f e := by
  have hinj : Function.Injective fun j : Fin (hiddenIdx d.pts M).length =>
      (.inr ((hiddenIdx d.pts M).get j) : Ent gp core) := by
    intro j j' h
    simp only [Sum.inr.injEq] at h
    exact (List.Nodup.get_inj_iff (hiddenIdx_nodup' d.pts M)).1 h
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (fun j _ j' _ h => hinj h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => zero_le
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨j, -, rfl⟩ := he
  obtain ⟨p, hp, -, hhid⟩ := hiddenIdx_spec d.pts M j
  rw [Finset.mem_filter, inr_mem_ents]
  exact ⟨(List.getElem?_eq_some_iff.1 hp).1, ⟨p, hp, hhid⟩⟩

/-! ### The `H_msg` step -/

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem lookupH_run_visible (d : HState core) {R : core.Y} {M : HmsgInput core} {y : Dig gp}
    (hv : visDig d R M = some y) : (lookupH core R M).run d = pure (.visible y, d) := by
  unfold lookupH
  simp [StateT.run_bind, StateT.run_get, hv]

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
/-- The lookup never changes the state. -/
theorem lookupH_state (d : HState core) (R : core.Y) (M : HmsgInput core) (z)
    (hz : z ∈ support ((lookupH core R M).run d)) : z.2 = d := by
  unfold lookupH at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hv : visDig d R M with _ | y <;> simp only [hv] at hz
  · simp only [StateT.run_bind, liftM_run_StateT', bind_assoc, pure_bind, liftM_self] at hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨κ, -, hz⟩ := hz
    split at hz
    · split at hz
      · simp only [StateT.run_pure, mem_support_pure_iff] at hz; subst hz; rfl
      · simp only [StateT.run_bind, liftM_run_StateT', StateT.run_pure, bind_assoc, pure_bind,
          liftM_self, mem_support_bind_iff, mem_support_pure_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz; rfl
    · simp only [StateT.run_bind, liftM_run_StateT', StateT.run_pure, bind_assoc, pure_bind,
        liftM_self, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨_, -, rfl⟩ := hz; rfl
  · simp only [StateT.run_pure, mem_support_pure_iff] at hz; subst hz; rfl

/-- The continuation of the adversary's `H_msg` query after the lookup. -/
noncomputable def afterH (R : core.Y) (M : HmsgInput core) : Lookup gp core → StateT (HState core) ProbComp (Dig gp)
  | .visible y => pure y
  | .hidden i y => do
      modify fun d => { d with pts := setKey d.pts i R }
      pure y
  | .fresh y => do
      modify fun d => { d with cache := d.cache.cacheQuery (hIdx core R M) y }
      pure y

omit [Fintype core.W] in
theorem hmsgH_run (R : core.Y) (M : HmsgInput core) (d : HState core) :
    (hmsgH core R M).run d = (lookupH core R M).run d >>= fun z => (afterH R M z.1).run z.2 := by
  unfold hmsgH
  rw [StateT.run_bind]
  refine bind_congr fun z => ?_
  rcases z with ⟨r, d₁⟩
  rcases r <;> rfl

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem afterH_run_hidden (R : core.Y) (M : HmsgInput core) (i : ℕ) (y : Dig gp) (d : HState core) :
    (afterH R M (.hidden i y)).run d = pure (y, { d with pts := setKey d.pts i R }) := by
  show (modify (fun d : HState core => { d with pts := setKey d.pts i R }) >>= fun _ => pure y :
    StateT (HState core) ProbComp (Dig gp)).run d = _
  simp [StateT.run_modify]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem afterH_run_fresh (R : core.Y) (M : HmsgInput core) (y : Dig gp) (d : HState core) :
    (afterH R M (.fresh y)).run d = pure (y, { d with cache := d.cache.cacheQuery (hIdx core R M) y }) := by
  show (modify (fun d : HState core => { d with cache := d.cache.cacheQuery (hIdx core R M) y }) >>=
    fun _ => pure y : StateT (HState core) ProbComp (Dig gp)).run d = _
  simp [StateT.run_modify]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem afterH_run_visible (R : core.Y) (M : HmsgInput core) (y : Dig gp) (d : HState core) :
    (afterH R M (.visible y)).run d = pure (y, d) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ew_cap_eq {b : Budget} {d d' : HState core} (hfin : (hmsgSet core d.cache).Finite)
    (hfin' : (hmsgSet core d'.cache).Finite) (h : cap b d' hfin' = cap (b + (1, 0, 0, 0)) d hfin) :
    ew b d' hfin' = (b.hmsg : ℝ≥0∞) * cY (b + (1, 0, 0, 0)) d hfin := by
  unfold ew cY
  rw [h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cap_add_hmsg (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) :
    cap (b + (1, 0, 0, 0)) d hfin = visCnt d hfin + b.hmsg + b.target + 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp [cap, Budget.hmsg, Budget.target]
  ring

omit [Fintype core.W] [SampleableType core.Y] in
/-- The uncached `H_msg` query on a finite good state: the exposure of a hidden point costs at
most its term (paid by the exposure weight), a fresh digest is a new candidate (paid by the
future-candidate reserve and the Pascal step). -/
theorem step_hmsg_finite (R : core.Y) (M : HmsgInput core) (b : Budget) (d : HState core) (hI : PInv d)
    (hb : d.bad = false) (hv : visDig d R M = none) (hfin : (hmsgSet core d.cache).Finite) :
    ∑ j : Fin (hiddenIdx d.pts M).length, ((unusedKeys d M).card : ℝ≥0∞)⁻¹ *
        ΦH b { d with pts := setKey d.pts ((hiddenIdx d.pts M).get j) R } +
      (1 - ((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹) *
        expect ($ᵗ Dig gp) (fun y => ΦH b { d with cache := d.cache.cacheQuery (hIdx core R M) y }) ≤
      ΦH (b + (1, 0, 0, 0)) d := by
  have hc : d.cache (hIdx core R M) = none := ((visDig_eq_none_iff d R M).1 hv).1
  have hw : wgt core (b + (1, 0, 0, 0)) = wgt core b := wgt_add_hmsg core b
  have hn : nDraws gp (b + (1, 0, 0, 0)) = nDraws gp b := nDraws_add_hmsg b
  have hF : Fcnt gp (b + (1, 0, 0, 0)) = Fcnt gp b + 1 := Fcnt_add_hmsg b
  have hcap : ∀ (d' : HState core) (hfin' : (hmsgSet core d'.cache).Finite),
      visCnt d' hfin' = visCnt d hfin + 1 → ew b d' hfin' = (b.hmsg : ℝ≥0∞) * cY (b + (1, 0, 0, 0)) d hfin :=
    fun d' hfin' h => ew_cap_eq hfin hfin' (by rw [cap_add_hmsg]; unfold cap; rw [h]; ring)
  set E := ents d hfin with hEdef
  set T := tbl d with hTdef
  set w := wgt core b
  set n := nDraws gp b
  set F := Fcnt gp b
  set c := cY (b + (1, 0, 0, 0)) d hfin with hcdef
  set e₀ : ℝ≥0∞ := (b.hmsg : ℝ≥0∞) * c with he₀
  set Y := wsum (wt e₀ d) T E w n (F + 1) + resv gp b e₀ * avgAT T E w n (F + 1) with hYdef
  -- the exposure of hidden point `j`
  have hexp : ∀ j : Fin (hiddenIdx d.pts M).length,
      ΦH b { d with pts := setKey d.pts ((hiddenIdx d.pts M).get j) R } ≤
        Y + candTT T E w n (F + 1) (.inr ((hiddenIdx d.pts M).get j)) := by
    intro j
    obtain ⟨p, hp, hM, hhid⟩ := hiddenIdx_spec d.pts M j
    set i := (hiddenIdx d.pts M).get j
    have hfin_i : (hmsgSet core ({ d with pts := setKey d.pts i R } : HState core).cache).Finite := hfin
    rw [ΦH_of_finite b (d := { d with pts := setKey d.pts i R }) hb hfin_i]
    unfold ΦEH
    rw [tbl_expose d hI hv hp hM hhid, ents_setKey d hfin i R, hcap _ hfin_i (visCnt_setKey d hfin hp hhid R)]
    unfold pieces
    rw [hYdef]
    have hi : i < d.pts.length := (List.getElem?_eq_some_iff.1 hp).1
    have h1 : wsum (wt e₀ { d with pts := setKey d.pts i R }) T E w n F ≤
        wsum (wt e₀ d) T E w n F + candTT T E w n F (.inr i) :=
      wsum_le_wsum_add_of_changed T ((inr_mem_ents d hfin i).2 hi)
        (fun e _ he => by unfold wt; rw [if_congr (isHid_setKey_ne d i R he) rfl rfl])
        (by rw [wt_of_not_hid (not_isHid_setKey_self d i R hp)]) w n F
    calc wsum (wt e₀ { d with pts := setKey d.pts i R }) T E w n F + resv gp b e₀ * avgAT T E w n F
        ≤ (wsum (wt e₀ d) T E w n F + candTT T E w n F (.inr i)) + resv gp b e₀ * avgAT T E w n F :=
          add_le_add h1 le_rfl
      _ ≤ (wsum (wt e₀ d) T E w n (F + 1) + candTT T E w n (F + 1) (.inr i)) +
          resv gp b e₀ * avgAT T E w n (F + 1) :=
          add_le_add (add_le_add (wsum_mono _ T E le_rfl le_rfl (Nat.le_succ F))
            (candTT_mono T E le_rfl le_rfl (Nat.le_succ F) _))
            (mul_le_mul_of_nonneg_left (avgAT_mono T E le_rfl le_rfl (Nat.le_succ F)) zero_le)
      _ = _ := by ring
  -- a fresh digest
  have hfr : expect ($ᵗ Dig gp) (fun y => ΦH b { d with cache := d.cache.cacheQuery (hIdx core R M) y }) ≤
      Y + avgAT T E w n (F + 1) := by
    have hE : (.inl (R, M) : Ent gp core) ∉ E := inl_notMem_ents d hfin hc
    have hpt : ∀ y : Dig gp, ΦH b { d with cache := d.cache.cacheQuery (hIdx core R M) y } ≤
        newBoundW (wt e₀ d) T (.inl (R, M)) (resv gp b e₀) E w n F (instOf y) (leafVec y) := by
      intro y
      have hfin_y := finite_fresh_pair hfin R M y
      rw [ΦH_of_finite b (d := { d with cache := d.cache.cacheQuery (hIdx core R M) y }) hb hfin_y]
      unfold ΦEH
      rw [tbl_fresh_pair d hI hv y, ents_fresh_pair d hfin R M y hfin_y,
        hcap _ hfin_y (visCnt_fresh_pair d hfin hc y hfin_y)]
      have hwt : wt e₀ { d with cache := d.cache.cacheQuery (hIdx core R M) y } = wt e₀ d := rfl
      rw [hwt]
      exact wsum_add_le (wt e₀ d) T (.inl (R, M)) y hE (resv gp b e₀) w n F
    refine (expect_mono fun y _ => hpt y).trans ?_
    rw [expect_uniform, sum_uniform_digest]
    refine (sum_newBoundW (wt e₀ d) T (.inl (R, M)) (resv gp b e₀) w n F).trans ?_
    rw [wt_of_not_hid (isHid_inl d (R, M)), one_mul, hYdef]
    have : avgAT T E w n F ≤ avgAT T E w n (F + 1) := avgAT_mono T E le_rfl le_rfl (Nat.le_succ F)
    calc wsum (wt e₀ d) T E w n (F + 1) + avgAT T E w n F + resv gp b e₀ * avgAT T E w n (F + 1)
        ≤ wsum (wt e₀ d) T E w n (F + 1) + avgAT T E w n (F + 1) + resv gp b e₀ * avgAT T E w n (F + 1) :=
          add_le_add (add_le_add le_rfl this) le_rfl
      _ = _ := by ring
  -- combine
  set h : ℕ := (hiddenIdx d.pts M).length
  set N : ℝ≥0∞ := ((unusedKeys d M).card : ℝ≥0∞)
  have hN1 : (h : ℝ≥0∞) * N⁻¹ ≤ 1 := by
    have hpos : (0 : ℝ≥0∞) < N := by
      have : 0 < (unusedKeys d M).card := Finset.card_pos.2 ⟨R, by simp [unusedKeys, usedKeys, hv]⟩
      show (0 : ℝ≥0∞) < ((unusedKeys d M).card : ℝ≥0∞)
      exact_mod_cast this
    have hle : (h : ℝ≥0∞) ≤ N := by
      show ((hiddenIdx d.pts M).length : ℝ≥0∞) ≤ ((unusedKeys d M).card : ℝ≥0∞)
      exact_mod_cast hI.hid_le M
    calc (h : ℝ≥0∞) * N⁻¹ ≤ N * N⁻¹ := mul_le_mul_of_nonneg_right hle zero_le
      _ = 1 := ENNReal.mul_inv_cancel hpos.ne' (natCast_ne_top _)
  have hNc : N⁻¹ ≤ c := inv_card_unusedKeys_le_cY (b + (1, 0, 0, 0)) d hfin M
  have hsumY : ∑ j : Fin h, N⁻¹ * (Y + candTT T E w n (F + 1) (.inr ((hiddenIdx d.pts M).get j))) =
      (h : ℝ≥0∞) * N⁻¹ * Y + N⁻¹ * ∑ j : Fin h, candTT T E w n (F + 1) (.inr ((hiddenIdx d.pts M).get j)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    ring
  have hhid : ∑ j : Fin h, candTT T E w n (F + 1) (.inr ((hiddenIdx d.pts M).get j)) ≤
      ∑ e ∈ E.filter (isHid d), candTT T E w n (F + 1) e :=
    sum_hiddenIdx_le d hfin M _
  -- the potential before
  have hbefore : ΦH (b + (1, 0, 0, 0)) d = Y + c * ∑ e ∈ E.filter (isHid d), candTT T E w n (F + 1) e +
      avgAT T E w n (F + 1) + (gp.params.L : ℝ≥0∞) * b.target * c * avgAT T E w n (F + 1) := by
    rw [ΦH_of_finite _ hb hfin]
    unfold ΦEH pieces
    rw [hw, hn, hF, ← hEdef, ← hTdef]
    have hew : ew (b + (1, 0, 0, 0)) d hfin = e₀ + c := by
      unfold ew
      rw [← hcdef, he₀]
      obtain ⟨b1, b2, b3, b4⟩ := b
      simp only [Budget.hmsg, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
      ring
    rw [hew, wsum_wt_add, hYdef]
    have hresv : resv gp (b + (1, 0, 0, 0)) (e₀ + c) =
        resv gp b e₀ + 1 + (gp.params.L : ℝ≥0∞) * b.target * c := by
      unfold resv
      obtain ⟨b1, b2, b3, b4⟩ := b
      simp only [Budget.hmsg, Budget.target, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
      ring
    rw [hresv]
    ring
  calc ∑ j : Fin h, N⁻¹ * ΦH b { d with pts := setKey d.pts ((hiddenIdx d.pts M).get j) R } +
        (1 - (h : ℝ≥0∞) * N⁻¹) *
          expect ($ᵗ Dig gp) (fun y => ΦH b { d with cache := d.cache.cacheQuery (hIdx core R M) y })
      ≤ ∑ j : Fin h, N⁻¹ * (Y + candTT T E w n (F + 1) (.inr ((hiddenIdx d.pts M).get j))) +
        (1 - (h : ℝ≥0∞) * N⁻¹) * (Y + avgAT T E w n (F + 1)) :=
        add_le_add (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hexp j) zero_le)
          (mul_le_mul_of_nonneg_left hfr zero_le)
    _ = ((h : ℝ≥0∞) * N⁻¹ + (1 - (h : ℝ≥0∞) * N⁻¹)) * Y +
        N⁻¹ * ∑ j : Fin h, candTT T E w n (F + 1) (.inr ((hiddenIdx d.pts M).get j)) +
        (1 - (h : ℝ≥0∞) * N⁻¹) * avgAT T E w n (F + 1) := by
        rw [hsumY]; ring
    _ ≤ 1 * Y + c * ∑ e ∈ E.filter (isHid d), candTT T E w n (F + 1) e + 1 * avgAT T E w n (F + 1) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by rw [add_tsub_cancel_of_le hN1]) zero_le)
          (mul_le_mul' hNc hhid)) (mul_le_mul_of_nonneg_right tsub_le_self zero_le)
    _ ≤ _ := by
        rw [hbefore, one_mul, one_mul]
        exact le_add_right le_rfl

/-- **`H_msg` queries.** -/
theorem step_hmsg (R : core.Y) (M : HmsgInput core) (b : Budget) (d : HState core) (hI : PInv d) :
    expect ((KH core (.inl (.inr (hIdx core R M)))).run d) (fun z => ΦH b z.2) ≤
      ΦH (b + cost core (.inl (.inr (hIdx core R M)))) d := by
  rw [cost_hmsg]
  have hmono : b ≤ b + (1, 0, 0, 0) := by obtain ⟨b1, b2, b3, b4⟩ := b; simp [Prod.le_def]
  by_cases hb : d.bad = true
  · rw [expect_KH_bad _ b hb]; exact zero_le
  · have hb' : d.bad = false := by simpa using hb
    rw [KH_run_good core _ hb']
    obtain ⟨pk, root, m⟩ := M
    show expect ((hmsgH core R (pk, root, m)).run d) (fun z => ΦH b z.2) ≤ _
    rw [hmsgH_run]
    rcases hv : visDig d R (pk, root, m) with _ | y
    · -- an uncached pair
      rw [expect_bind, expect_lookupH d R (pk, root, m) hv (hI.hid_le _)]
      simp only [afterH_run_hidden, afterH_run_fresh, expect_pure]
      by_cases hfin : (hmsgSet core d.cache).Finite
      · exact step_hmsg_finite R (pk, root, m) b d hI hb' hv hfin
      · -- infinitely many cached pairs: the potential is `1` before and after
        rw [ΦH_of_infinite _ hb' hfin]
        have h1 : ∀ j : Fin (hiddenIdx d.pts (pk, root, m)).length,
            ΦH b { d with pts := setKey d.pts ((hiddenIdx d.pts (pk, root, m)).get j) R } = 1 :=
          fun j => ΦH_of_infinite b (d := { d with pts := setKey _ _ R }) hb' hfin
        have h2 : ∀ y : Dig gp,
            ΦH b { d with cache := d.cache.cacheQuery (hIdx core R (pk, root, m)) y } = 1 :=
          fun y => ΦH_of_infinite b (d := { d with cache := _ }) hb'
            (fun h => hfin ((finite_cacheQuery_hmsg core R (pk, root, m) y).1 h))
        simp_rw [h1, h2, mul_one]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (expect_const_le _ _) zero_le)).trans ?_
        rw [mul_one, add_tsub_cancel_of_le]
        have hn : (0 : ℝ≥0∞) < ((unusedKeys d (pk, root, m)).card : ℝ≥0∞) := by
          have : 0 < (unusedKeys d (pk, root, m)).card :=
            Finset.card_pos.2 ⟨R, by simp [unusedKeys, usedKeys, hv]⟩
          exact_mod_cast this
        have hle : ((hiddenIdx d.pts (pk, root, m)).length : ℝ≥0∞) ≤
            ((unusedKeys d (pk, root, m)).card : ℝ≥0∞) := by exact_mod_cast hI.hid_le (pk, root, m)
        calc ((hiddenIdx d.pts (pk, root, m)).length : ℝ≥0∞) * ((unusedKeys d (pk, root, m)).card : ℝ≥0∞)⁻¹
            ≤ ((unusedKeys d (pk, root, m)).card : ℝ≥0∞) * ((unusedKeys d (pk, root, m)).card : ℝ≥0∞)⁻¹ :=
              mul_le_mul_of_nonneg_right hle zero_le
          _ = 1 := ENNReal.mul_inv_cancel hn.ne' (natCast_ne_top _)
    · -- a visible pair: nothing changes
      rw [lookupH_run_visible d hv, expect_bind, expect_pure, afterH_run_visible, expect_pure]
      exact ΦH_mono b _ d hmono

end SphincsG.ITSR.ITSRGRC.Proof.Union
