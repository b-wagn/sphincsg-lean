import SphincsG.SW.Proof.ITSR.Rom.Hit

/-!
# The grinding loop and the `Start` step

The eager `Start` draws the seed, flags it if known, and runs the hash-only grinding loop
`gLoop`, whose first hit is *stored* in the session (not committed). The potential of the
resulting state is the average over the replacement instance of the potential with the hit as a
ghost (`pot₁_of_hit`), so one attempt is bounded exactly as in the hardware proof
(`HW/Proof/ITSR/Rom/Loop.lean`, `fAfterR_le`), with three additions:

* after a fresh hit, the new ghost's own term averages to the instance term the hardware bound
  leaves unused (`sum_instAx_set_le`, `main_add_instA_le_innerB`), and every old ghost's term
  takes the hit's martingale step (`sum_candT_gCh`);
* after a landing hit on a candidate, the candidate's own term survives as the new ghost's term
  (`landing_main_ghost_le`), and every old ghost pays its own landing increase (`candT_hl_le`,
  the per-ghost part `Dc` of the total increase `DG`);
* the binomial inequality absorbs the ghosts' landing increases too (`ghost_binomial`).

`gLoop_bound` is the loop bound, `step_start` the `Start` step (the known-seed probability paid
from the reserve, whose `C(bS, 2)` part pays the seed the loop makes known), and `step_all` the
step inequality for every query.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.SW.Proof.ITSR

open SphincsG SphincsG.SW SphincsG.SW.Proof SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### The loop, one attempt unfolded -/

/-- The slot test on a digest: a hit is returned, a miss continues with `cont`. -/
def gAfterY (R : core.Y) (ctr : ℕ) (y : Dig gp)
    (cont : StateT (GState core) ProbComp (Option (EHit gp core))) :
    StateT (GState core) ProbComp (Option (EHit gp core)) := do
  let g ← get
  match Instances.findSlot g.Prep (instOf y) with
  | some i => pure (some (ctr, i, R, y))
  | none => cont

/-- One attempt with randomizer `R`: hash, test. -/
def gAfterR (M : HmsgInput core) (R : core.Y) (ctr : ℕ)
    (cont : StateT (GState core) ProbComp (Option (EHit gp core))) :
    StateT (GState core) ProbComp (Option (EHit gp core)) := do
  let y ← gStep core (hIdx core R M)
  gAfterY core R ctr y cont

theorem gLoop_succ (M : HmsgInput core) (W : core.W) (ctr fuel : ℕ) :
    gLoop core M W ctr (fuel + 1) = (do
      let R ← gStep core (gIdx core W ctr)
      gAfterR core M R ctr (gLoop core M W (ctr + 1) fuel)) := by
  simp only [gLoop, gAttempt, gAfterR, gAfterY, bind_assoc, pure_bind]
  rfl

omit [SampleableType (Bytes gp.params.m)] in
theorem findSlot_eq (P : Prep gp) (I : Inst gp) :
    Instances.findSlot P I = ITSRGRC.Prepared.findSlot gp.params.B P I := rfl

/-- The potential after the loop: the result becomes the stored session. -/
noncomputable def post (b : Budget) (M : HmsgInput core) (W : core.W)
    (z : Option (EHit gp core) × GState core) : ℝ≥0∞ :=
  pot core b { z.2 with sess := some (M, W, z.1) }

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The slot test, bounded pointwise. -/
theorem gAfterY_bound (M : HmsgInput core) (R : core.Y) (W : core.W) (ctr : ℕ) (y : Dig gp)
    (cont : StateT (GState core) ProbComp _) (g : GState core) (b : Budget) (x : ℝ≥0∞)
    (hcont : expect (cont.run g) (post core b M W) ≤ x) :
    expect ((gAfterY core R ctr y cont).run g) (post core b M W) ≤
      (ITSRGRC.Prepared.findSlot gp.params.B g.Prep (instOf y)).elim x fun i =>
        pot core b { g with sess := some (M, W, some (ctr, i, R, y)) } := by
  unfold gAfterY
  simp only [StateT.run_bind, StateT.run_get, pure_bind, findSlot_eq]
  rcases h : ITSRGRC.Prepared.findSlot gp.params.B g.Prep (instOf y) with _ | i
  · simpa [h] using hcont
  · simp only [Option.elim_some, StateT.run_pure, expect_pure, post]
    exact le_rfl

/-! ### The attempt bound -/

omit [SampleableType (Bytes gp.params.m)] in
theorem sum_pLeaf_finset_sum {ι : Type} (T : Finset ι)
    (X : (Fin gp.params.toParams.k → LeafIdx gp) → ι → ℝ≥0∞) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ p ∈ T, X ℓ p =
      ∑ p ∈ T, ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * X ℓ p := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- **One attempt** with randomizer `R`. -/
theorem gAfterR_le (M : HmsgInput core) (R : core.Y) (W : core.W) (ctr f : ℕ) (b : Budget)
    (cont : StateT (GState core) ProbComp _) {g : GState core} (hf : g.flag = false)
    (hG : Cached core g.cache (g.Q ++ g.ghosts)) (hfin : (hmsgSet core g.cache).Finite)
    (hcont0 : expect (cont.run g) (post core b M W) ≤ potIn core W f b g)
    (hcont : g.cache (hIdx core R M) = none → ∀ y,
      expect (cont.run { g with cache := g.cache.cacheQuery (hIdx core R M) y }) (post core b M W) ≤
        potIn core W f b { g with cache := g.cache.cacheQuery (hIdx core R M) y }) :
    expect ((gAfterR core M R ctr cont).run g) (post core b M W) ≤
      Υ core W f b g hfin.toFinset +
        if (g.cache (hIdx core R M)).isSome then
          DG core g.Prep g.Q g.ghosts g.cache hfin.toFinset (wgtIn core f b) (nDraws gp b + 1)
            (Fat gp f b + 1) (R, M)
        else 0 := by
  obtain ⟨P, Q, c, flag, G, sess⟩ := g
  simp only at hf hG hfin hcont0 hcont ⊢
  subst hf
  have hw : wgt core b ≤ wgtIn core f b := by
    rw [← wgtIn_zero]; exact wgtIn_mono core (Nat.zero_le f) b
  have hF : Fcnt gp b ≤ Fat gp f b := by unfold Fcnt Fat; omega
  set E := hfin.toFinset with hEdef
  set w := wgtIn core f b with hwdef
  set n := nDraws gp b with hndef
  set F := Fat gp f b with hFdef
  set s : FState core := mk core P (Q ++ G) c with hsdef
  have hGP : ∀ p ∈ ghostPairs core Q G, p ∈ E := fun p hp => by
    rw [hEdef, Set.Finite.mem_toFinset]
    exact mem_hmsgSet_of_mem_pairs core ((cached_append core).1 hG).2 (Finset.mem_sdiff.1 hp).1
  have hres : res core b c ≤ resW core b c W := res_le_resW core b c W
  unfold gAfterR
  rw [StateT.run_bind, gStep_run]
  rcases hc : c (hIdx core R M) with _ | y'
  · -- a fresh pair
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, add_zero, expect_bind,
      expect_pure, uniform_range_hIdx]
    have hE : (R, M) ∉ E := by rw [hEdef, mem_toFinset_hmsgSet, hc]; simp
    -- the bound as a function of the digest's instance and leaves
    let Gg : Inst gp → (Fin gp.params.toParams.k → LeafIdx gp) → ℝ≥0∞ := fun I₀ ℓ =>
      ∑ p ∈ ghostPairs core Q G,
        (candT core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F p +
          candTx core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F I₀ ℓ p)
    let G' : Inst gp → (Fin gp.params.toParams.k → LeafIdx gp) → ℝ≥0∞ := fun I₀ ℓ =>
      (ITSRGRC.Prepared.findSlot gp.params.B P I₀).elim
        (newCandBound core s E w (n + 1) F I₀ ℓ + Gg I₀ ℓ)
        (fun i => ∑ I' : Inst gp, qInst gp * hitG core P Q G c i E w n F I₀ ℓ I')
    have hGf : ∀ y : Dig gp,
        expect ((gAfterY core R ctr y cont).run ⟨P, Q, c.cacheQuery (hIdx core R M) y, false, G, sess⟩)
          (post core b M W) ≤ G' (instOf y) (leafVec y) + resW core b c W := by
      intro y
      refine (gAfterY_bound core M R W ctr y cont _ b _ (hcont hc y)).trans ?_
      simp only [G', Gg]
      rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B P (instOf y) with _ | i
      · simp only [Option.elim_none]
        have hfin' : (hmsgSet core (c.cacheQuery (hIdx core R M) y)).Finite :=
          (finite_cacheQuery_hmsg core R M y).2 hfin
        rw [potIn_of_finite core W f b (g := ⟨P, Q, c.cacheQuery (hIdx core R M) y, false, G, sess⟩)
          hfin']
        simp only
        rw [toFinset_cacheQuery_hmsg core hfin hfin']
        have hresW : resW core b (c.cacheQuery (hIdx core R M) y) W = resW core b c W := by
          unfold resW
          rw [seedsW_cacheQuery_of_notGrind core _ (t := hIdx core R M) y (notGrind_hIdx core R M)]
        rw [hresW]
        refine add_le_add ?_ le_rfl
        unfold coreE ghostSum ghostT
        refine add_le_add (newCand_le core s R M y hE w (n + 1) F) ?_
        refine Finset.sum_le_sum fun p hp => ?_
        exact candT_cq_le core (mk core P (Qminus core (Q ++ G) p) c) R M y hE w (n + 1) F (hGP p hp)
      · simp only [Option.elim_some]
        have hgood : Good core ⟨P, Q, c.cacheQuery (hIdx core R M) y, false, G,
            some (M, W, some (ctr, i, R, y))⟩ := by
          show Cached core _ (Q ++ G ++ [(R, M, y)])
          rw [cached_append]
          exact ⟨Cached.mono core (QueryCache.le_cacheQuery _ hc) hG,
            (cached_singleton core).2 (QueryCache.cacheQuery_self _ _ _)⟩
        rw [pot_of_good core b rfl hgood]
        simp only [pot₁]
        refine (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
          (pot₀_hit_le core b P Q G c R M y i hc hG hfin w hw F hF I') zero_le).trans ?_
        simp only [mul_add, Finset.sum_add_distrib]
        rw [sum_qInst_const]
        exact add_le_add le_rfl hres
    refine (expect_mono fun y _ => hGf y).trans ?_
    rw [expect_add]
    refine le_trans (add_le_add (le_refl (expect ($ᵗ Dig gp) fun y => G' (instOf y) (leafVec y)))
      (expect_const_le _ (resW core b c W))) ?_
    rw [expect_uniform, sum_uniform_digest]
    unfold Υ
    simp only [← hwdef, ← hndef, ← hFdef]
    refine add_le_add ?_ le_rfl
    -- per instance
    have hper : ∀ I₀ : Inst gp,
        ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
          qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * G' I₀ ℓ ≤
          qInst gp * (innerB core s E w (n + 1) F I₀ + ∑ p ∈ ghostPairs core Q G,
            ghostB core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F I₀ p) := by
      intro I₀
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      simp only [G']
      rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B P I₀ with _ | i
      · simp only [Option.elim_none]
        simp only [mul_add, Finset.sum_add_distrib]
        simp only [Gg]
        rw [sum_newCandBound_inner, sum_pLeaf_finset_sum]
        refine add_le_add le_rfl (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
        exact sum_pLeaf_candTx core _ w (n + 1) F I₀ p
      · simp only [Option.elim_some]
        exact sum_hitG_le core P Q G c i E w n F I₀ (findSlot_some hslot)
    refine (Finset.sum_le_sum fun I₀ _ => hper I₀).trans ?_
    simp only [mul_add, Finset.sum_add_distrib]
    unfold coreE
    refine add_le_add ?_ ?_
    · have := sum_qInst_innerB core s (E := E) w (n + 1) F
      unfold mainE
      push_cast
      exact this
    · unfold ghostSum ghostT
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun p _ => sum_qInst_ghostB_le core _ E w (n + 1) F p
  · -- a landing
    simp only [Option.isSome_some, ite_true]
    have hE : (R, M) ∈ E := by rw [hEdef, mem_toFinset_hmsgSet, hc]; rfl
    refine (gAfterY_bound core M R W ctr y' cont _ b _ hcont0).trans ?_
    rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B P (instOf y') with _ | i
    · simp only [Option.elim_none]
      exact (potIn_le_Υ core W f b hfin).trans le_self_add
    · simp only [Option.elim_some]
      have hgood : Good core ⟨P, Q, c, false, G, some (M, W, some (ctr, i, R, y'))⟩ := by
        show Cached core c (Q ++ G ++ ([(R, M, y')] : List (core.Y × HmsgInput core × Dig gp)))
        rw [cached_append]
        exact ⟨hG, (cached_singleton core).2 hc⟩
      rw [pot_of_good core b rfl hgood]
      simp only [pot₁]
      refine (pot₀_landing_le core b P Q G c R M y' i hc hG hfin w hw (F + 1)
        (hF.trans (Nat.le_succ F))).trans ?_
      unfold Υ coreE ghostSum ghostT
      calc _ ≤ mainE core s E w (n + 1) (F + 1) +
          ∑ p ∈ ghostPairs core Q G,
            candT core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) (F + 1) p +
          DG core P Q G c E w (n + 1) (F + 1) (R, M) + resW core b c W :=
            add_le_add le_rfl hres
        _ = _ := by ring

/-! ### The binomial inequality -/

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Dc_cacheQuery_grind (s : FState core) (W : core.W) (ctr : ℕ) (R : core.Y)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (c' c : core.Y × HmsgInput core) :
    Dc core { s with cache := s.cache.cacheQuery (gIdx core W ctr) R } E w n F c' c =
      Dc core s E w n F c' c := by
  unfold Dc
  split_ifs
  · rfl
  · exact powSum_congr fun S _ => gC_congr core (s := s)
      (s' := { s with cache := s.cache.cacheQuery (gIdx core W ctr) R }) rfl rfl
      (fun R' M' => QueryCache.cacheQuery_of_ne _ _ (notHmsg_gIdx core W ctr R' M').symm) w n F c
      (insert c' S)

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem DG_cacheQuery_grind (P : Prep gp) (Q G : Trans gp core) (c : Cache core) (W : core.W)
    (ctr : ℕ) (R : core.Y) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ)
    (c' : core.Y × HmsgInput core) :
    DG core P Q G (c.cacheQuery (gIdx core W ctr) R) E w n F c' = DG core P Q G c E w n F c' := by
  unfold DG
  rw [D_cacheQuery_grind core (mk core P (Q ++ G) c) W ctr R E w n F c']
  exact congrArg _ (Finset.sum_congr rfl fun p _ =>
    Dc_cacheQuery_grind core (mk core P (Qminus core (Q ++ G) p) c) W ctr R E w n F c' p)

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Υ_cacheQuery_grind (W : core.W) (f : ℕ) (b : Budget) (g : GState core) (ctr : ℕ) (R : core.Y)
    (E : Finset (core.Y × HmsgInput core)) :
    Υ core W f b { g with cache := g.cache.cacheQuery (gIdx core W ctr) R } E = Υ core W f b g E := by
  unfold Υ resW
  simp only
  rw [seedsW_cacheQuery_grind, coreE_congr_cache core _ _ _
    (fun R' M' => QueryCache.cacheQuery_of_ne _ _ (notHmsg_gIdx core W ctr R' M').symm)]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The binomial inequality at the level of the potential**: `Υ` plus the landing increases is
the inner potential with one more attempt. -/
theorem Υ_add_le (W : core.W) (f : ℕ) (b : Budget) {g : GState core}
    (hfin : (hmsgSet core g.cache).Finite) :
    Υ core W f b g hfin.toFinset + (cardY core)⁻¹ *
        ∑ c' ∈ hfin.toFinset, DG core g.Prep g.Q g.ghosts g.cache hfin.toFinset (wgtIn core f b)
          (nDraws gp b + 1) (Fat gp f b + 1) c' ≤
      potIn core W (f + 1) b g := by
  rw [potIn_of_finite core W (f + 1) b hfin]
  have hF : Fat gp (f + 1) b = Fat gp f b + 1 := by unfold Fat; omega
  rw [hF, wgtIn_succ]
  unfold Υ coreE DG
  set E := hfin.toFinset
  set w := wgtIn core f b
  set n := nDraws gp b + 1
  set F := Fat gp f b + 1
  set ε := (cardY core)⁻¹
  set s : FState core := mk core g.Prep (g.Q ++ g.ghosts) g.cache
  rw [Finset.sum_add_distrib, mul_add]
  have hmain : mainE core s E w n F + ε * ∑ c' ∈ E, D core s E w n F c' ≤
      mainE core s E (w + ε) n F := by
    unfold mainE D
    rw [Finset.sum_add_distrib, mul_add]
    have h1 : candSumT core s E w n F + ε * ∑ c' ∈ E, ∑ c ∈ E.erase c',
        powSum w ((E.erase c).erase c') (fun S => gC core s w n F c (insert c' S)) ≤
        candSumT core s E (w + ε) n F := by
      unfold candSumT
      rw [sum_erase_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      unfold candT
      exact (powSum_add_le w ε (E.erase c) (gC core s w n F c)).trans
        (powSum_mono_g fun S _ => gC_mono core s le_self_add le_rfl le_rfl c S)
    have h2 : (F : ℝ≥0∞) * avgA core s E w n F + ε * ∑ c' ∈ E, (F : ℝ≥0∞) * (qInst gp *
        ∑ I, powSum w (E.erase c') (fun S => gI core s w n F I (insert c' S))) ≤
        (F : ℝ≥0∞) * avgA core s E (w + ε) n F := by
      unfold avgA
      have hre : ε * ∑ c' ∈ E, (F : ℝ≥0∞) * (qInst gp *
          ∑ I, powSum w (E.erase c') (fun S => gI core s w n F I (insert c' S))) =
          (F : ℝ≥0∞) * (qInst gp * ∑ I, ε *
            ∑ c' ∈ E, powSum w (E.erase c') (fun S => gI core s w n F I (insert c' S))) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun c' _ => by ring
      rw [hre, ← mul_add, ← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_)
        zero_le) zero_le
      unfold instA
      exact (powSum_add_le w ε E (gI core s w n F I)).trans
        (powSum_mono_g fun S _ => gI_mono core s le_self_add le_rfl le_rfl I S)
    calc _ = (candSumT core s E w n F + ε * ∑ c' ∈ E, ∑ c ∈ E.erase c',
            powSum w ((E.erase c).erase c') (fun S => gC core s w n F c (insert c' S))) +
          ((F : ℝ≥0∞) * avgA core s E w n F + ε * ∑ c' ∈ E, (F : ℝ≥0∞) * (qInst gp *
            ∑ I, powSum w (E.erase c') (fun S => gI core s w n F I (insert c' S)))) := by ring
      _ ≤ _ := add_le_add h1 h2
  have hghost : ghostSum core g.Prep g.Q g.ghosts g.cache E w n F + ε * ∑ c' ∈ E,
      ∑ p ∈ ghostPairs core g.Q g.ghosts,
        Dc core (mk core g.Prep (Qminus core (g.Q ++ g.ghosts) p) g.cache) E w n F c' p ≤
      ghostSum core g.Prep g.Q g.ghosts g.cache E (w + ε) n F := by
    unfold ghostSum ghostT
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ => ghost_binomial core _ E w ε n F p
  calc _ = (mainE core s E w n F + ε * ∑ c' ∈ E, D core s E w n F c') +
        (ghostSum core g.Prep g.Q g.ghosts g.cache E w n F + ε * ∑ c' ∈ E,
          ∑ p ∈ ghostPairs core g.Q g.ghosts,
            Dc core (mk core g.Prep (Qminus core (g.Q ++ g.ghosts) p) g.cache) E w n F c' p) +
        resW core b g.cache W := by ring
    _ ≤ _ := add_le_add (add_le_add hmain hghost) le_rfl

/-! ### The loop -/

section loop

variable [Fintype core.Y] [Fintype core.W]

omit [Fintype core.W] in
/-- **The grinding loop**: from an unflagged finite state whose seed `W` has no cached value at the
remaining counters, the expected potential of the stored result is at most the inner potential. -/
theorem gLoop_bound (M : HmsgInput core) (W : core.W) (b : Budget) :
    ∀ (fuel ctr : ℕ) (g : GState core), g.flag = false → Cached core g.cache (g.Q ++ g.ghosts) →
      (hmsgSet core g.cache).Finite →
      (∀ ctr', ctr ≤ ctr' → ctr' < ctr + fuel → g.cache (gIdx core W ctr') = none) →
      expect ((gLoop core M W ctr fuel).run g) (post core b M W) ≤ potIn core W fuel b g
  | 0, ctr, g, hf, hG, _, _ => by
      simp only [gLoop, StateT.run_pure, expect_pure, post]
      have hgood : Good core { g with sess := some (M, W, none) } := by
        show Cached core g.cache (g.Q ++ g.ghosts ++ [])
        rw [List.append_nil]; exact hG
      rw [pot_of_good core b (g := { g with sess := some (M, W, none) }) hf hgood,
        pot₁_of_miss core b rfl]
      exact pot₀_le_potIn_zero core W b g
  | fuel + 1, ctr, g, hf, hG, hfin, hinv => by
      rw [gLoop_succ, StateT.run_bind, gStep_run, hinv ctr le_rfl (by omega)]
      simp only [expect_bind, expect_pure, uniform_range_gIdx]
      change expect ($ᵗ core.Y) (fun R : core.Y => expect
        ((gAfterR core M R ctr (gLoop core M W (ctr + 1) fuel)).run
          { g with cache := g.cache.cacheQuery (gIdx core W ctr) R }) (post core b M W)) ≤ _
      rw [expect_uniform]
      set E := hfin.toFinset with hEdef
      have hR : ∀ R : core.Y,
          expect ((gAfterR core M R ctr (gLoop core M W (ctr + 1) fuel)).run
              { g with cache := g.cache.cacheQuery (gIdx core W ctr) R }) (post core b M W) ≤
            Υ core W fuel b g E +
              if (g.cache (hIdx core R M)).isSome then
                DG core g.Prep g.Q g.ghosts g.cache E (wgtIn core fuel b) (nDraws gp b + 1)
                  (Fat gp fuel b + 1) (R, M)
              else 0 := by
        intro R
        set g₁ : GState core := { g with cache := g.cache.cacheQuery (gIdx core W ctr) R } with hg₁
        have hle : g.cache ≤ g₁.cache := QueryCache.le_cacheQuery _ (hinv ctr le_rfl (by omega))
        have hfin₁ : (hmsgSet core g₁.cache).Finite :=
          (finite_cacheQuery_of_notHmsg core (t := gIdx core W ctr) R (notHmsg_gIdx core W ctr)).2 hfin
        have hE₁ : hfin₁.toFinset = E :=
          toFinset_cacheQuery_of_notHmsg core (notHmsg_gIdx core W ctr) hfin hfin₁
        have hG₁ : Cached core g₁.cache (g₁.Q ++ g₁.ghosts) := Cached.mono core hle hG
        have hinv₁ : ∀ ctr', ctr + 1 ≤ ctr' → ctr' < ctr + 1 + fuel →
            g₁.cache (gIdx core W ctr') = none := by
          intro ctr' h1 h2
          show (g.cache.cacheQuery (gIdx core W ctr) R) (gIdx core W ctr') = none
          rw [QueryCache.cacheQuery_of_ne _ _ fun h => by have := (gIdx_inj core).1 h; omega]
          exact hinv ctr' (by omega) (by omega)
        have hinv₂ : ∀ y ctr', ctr + 1 ≤ ctr' → ctr' < ctr + 1 + fuel →
            ({ g₁ with cache := g₁.cache.cacheQuery (hIdx core R M) y } : GState core).cache
              (gIdx core W ctr') = none := by
          intro y ctr' h1 h2
          show (g₁.cache.cacheQuery (hIdx core R M) y) (gIdx core W ctr') = none
          rw [QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr' R M)]
          exact hinv₁ ctr' h1 h2
        have h := gAfterR_le core M R W ctr fuel b (gLoop core M W (ctr + 1) fuel) (g := g₁) hf hG₁
          hfin₁ (gLoop_bound M W b fuel (ctr + 1) g₁ hf hG₁ hfin₁ hinv₁)
          (fun hn y => gLoop_bound M W b fuel (ctr + 1) _ hf
            (Cached.mono core (QueryCache.le_cacheQuery _ hn) hG₁)
            ((finite_cacheQuery_hmsg core R M y).2 hfin₁) (hinv₂ y))
        rw [hE₁, Υ_cacheQuery_grind] at h
        have hc : g₁.cache (hIdx core R M) = g.cache (hIdx core R M) :=
          QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr R M).symm
        rw [hc] at h
        refine h.trans (add_le_add le_rfl ?_)
        split_ifs
        · exact (DG_cacheQuery_grind core g.Prep g.Q g.ghosts g.cache W ctr R E _ _ _ (R, M)).le
        · exact le_rfl
      refine (Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hR R) zero_le).trans ?_
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, sum_cardY_inv, one_mul, ← Finset.mul_sum]
      have hE' : ∀ R, (g.cache (hIdx core R M)).isSome → (R, M) ∈ E := fun R h => by
        rw [hEdef, mem_toFinset_hmsgSet]; exact h
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_landing_le core g.cache M E hE' _) zero_le)).trans ?_
      have hcard : (Fintype.card core.Y : ℝ≥0∞)⁻¹ = (cardY core)⁻¹ := by
        rw [cardY, Nat.card_eq_fintype_card]
      rw [hcard]
      exact Υ_add_le core W fuel b hfin

/-! ### The `Start` step -/

/-- The inner potential at the start of a `Start` query with the seed counted once (independent
of the seed). -/
noncomputable def potInL (b : Budget) (g : GState core) (E : Finset (core.Y × HmsgInput core)) :
    ℝ≥0∞ :=
  coreE core g.Prep g.Q g.ghosts g.cache E (wgtIn core gp.params.L b) (nDraws gp b + 1)
      (b.hmsg + gp.params.L + gp.params.L * b.target) +
    ((b.target : ℝ≥0∞) * (seeds core g.cache + 1 + b.grind) / cardW core +
      (b.target.choose 2 : ℝ≥0∞) / cardW core)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem potIn_le_potInL (W : core.W) (b : Budget) {g : GState core}
    (hfin : (hmsgSet core g.cache).Finite) :
    potIn core W gp.params.L b g ≤ potInL core b g hfin.toFinset := by
  rw [potIn_of_finite core W _ b hfin]
  unfold potInL resW Fat
  refine add_le_add le_rfl (add_le_add (ENNReal.div_le_div_right
    (mul_le_mul_of_nonneg_left ?_ zero_le) _) le_rfl)
  exact add_le_add (seedsW_le core _ W) le_rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The known-seed reserve pays the known-seed probability, and the `C(bS, 2)` part the seed the
loop makes known. -/
theorem potInL_le (b : Budget) {g : GState core} (hfin : (hmsgSet core g.cache).Finite) :
    seeds core g.cache / cardW core + potInL core b g hfin.toFinset ≤
      pot₀ core (b + (0, 0, 0, 1)) g.Prep g.Q g.ghosts g.cache := by
  rw [pot₀_of_finite core _ _ _ _ hfin, wgt_add_target, nDraws_add_target, Fcnt_add_target]
  unfold potInL res
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [Budget.hmsg, Budget.grind, Budget.target, Prod.mk_add_mk, add_zero, Nat.cast_add,
    Nat.cast_one]
  set S := seeds core g.cache
  set X := coreE core g.Prep g.Q g.ghosts g.cache hfin.toFinset (wgtIn core gp.params.L (b1, b2, b3, b4))
    (nDraws gp (b1, b2, b3, b4) + 1) (b1 + gp.params.L + gp.params.L * b4)
  have hch : (((b4 + 1).choose 2 : ℕ) : ℝ≥0∞) = (b4 : ℝ≥0∞) + ((b4.choose 2 : ℕ) : ℝ≥0∞) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring
  have h3 : S / cardW core + ((b4 : ℝ≥0∞) * (S + 1 + b2) / cardW core +
      ((b4.choose 2 : ℕ) : ℝ≥0∞) / cardW core) ≤
      ((b4 : ℝ≥0∞) + 1) * (S + b2) / cardW core + (((b4 + 1).choose 2 : ℕ) : ℝ≥0∞) / cardW core := by
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div, hch]
    refine ENNReal.div_le_div_right ?_ _
    calc S + ((b4 : ℝ≥0∞) * (S + 1 + b2) + ((b4.choose 2 : ℕ) : ℝ≥0∞))
        = (b4 : ℝ≥0∞) * (S + b2) + S + b4 + ((b4.choose 2 : ℕ) : ℝ≥0∞) := by ring
      _ ≤ (b4 : ℝ≥0∞) * (S + b2) + (S + b2) + b4 + ((b4.choose 2 : ℕ) : ℝ≥0∞) := by
          gcongr
          exact le_self_add
      _ = _ := by ring
  calc S / cardW core + (X + ((b4 : ℝ≥0∞) * (S + 1 + b2) / cardW core +
        ((b4.choose 2 : ℕ) : ℝ≥0∞) / cardW core))
      = X + (S / cardW core + ((b4 : ℝ≥0∞) * (S + 1 + b2) / cardW core +
          ((b4.choose 2 : ℕ) : ℝ≥0∞) / cardW core)) := by ring
    _ ≤ _ := add_le_add le_rfl h3

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hmsgSet_mono {c c' : Cache core} (h : c ≤ c') : hmsgSet core c ⊆ hmsgSet core c' := by
  intro RM hRM
  rw [mem_hmsgSet, Option.isSome_iff_exists] at hRM ⊢
  obtain ⟨u, hu⟩ := hRM
  exact ⟨u, h hu⟩

omit [Fintype core.Y] [Fintype core.W] in
/-- A hit returned by the loop is cached with its digest. -/
theorem gLoop_hit_cached (M : HmsgInput core) (W : core.W) :
    ∀ (fuel ctr : ℕ) (g : GState core) (z), z ∈ support ((gLoop core M W ctr fuel).run g) →
      ∀ ctr' i R y, z.1 = some (ctr', i, R, y) → z.2.cache (hIdx core R M) = some y
  | 0, ctr, g, z, hz, ctr', i, R, y, hhit => by
      simp only [gLoop, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      simp at hhit
  | fuel + 1, ctr, g, z, hz, ctr', i, R, y, hhit => by
      rw [gLoop_succ, StateT.run_bind] at hz
      obtain ⟨⟨R₁, g₁⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      unfold gAfterR at hz
      rw [StateT.run_bind] at hz
      obtain ⟨⟨y₁, g₂⟩, hy, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      obtain ⟨c₂, hg₂, -, hc₂⟩ := gStep_support core _ g₁ _ hy
      simp only at hg₂ hc₂
      unfold gAfterY at hz
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz
      · rw [StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        simp only [Option.some.injEq, Prod.mk.injEq] at hhit
        obtain ⟨-, -, rfl, rfl⟩ := hhit
        rw [hg₂]
        exact hc₂
      · exact gLoop_hit_cached M W fuel (ctr + 1) g₂ z hz ctr' i R y hhit

omit [Fintype core.Y] [Fintype core.W] in
/-- The stored result of the loop satisfies the invariant. -/
theorem gLoop_post_good (M : HmsgInput core) (W : core.W) (fuel ctr : ℕ) {g : GState core}
    (hG : Cached core g.cache (g.Q ++ g.ghosts)) (z)
    (hz : z ∈ support ((gLoop core M W ctr fuel).run g)) :
    Good core { z.2 with sess := some (M, W, z.1) } := by
  obtain ⟨c', hz', hle⟩ := gLoop_support core M W fuel ctr g z hz
  show Cached core z.2.cache (z.2.Q ++ z.2.ghosts ++ sessGhost core (some (M, W, z.1)))
  rw [cached_append]
  refine ⟨?_, ?_⟩
  · rw [hz']
    exact Cached.mono core hle hG
  · rcases hhit : z.1 with _ | ⟨ctr', i, R, y⟩
    · simp [sessGhost, Cached]
    · simp only [sessGhost]
      rw [cached_singleton]
      exact gLoop_hit_cached core M W fuel ctr g z hz ctr' i R y hhit

/-- **`Start` queries.** -/
theorem step_start (M : HmsgInput core) (b : Budget) (g : GState core) :
    expect ((KG core (.inr (.inr (.inl M)))).run g) (fun z => pot core b z.2) ≤
      pot core (b + cost core (.inr (.inr (.inl M)))) g := by
  refine step_of_good core _ b g fun hf hg => ?_
  rw [cost_start]
  simp only [KG]
  rcases hs : g.sess with _ | x
  · rw [gStart_run_closed core M g hs]
    simp only [expect_bind, expect_pure]
    have hG : Cached core g.cache (g.Q ++ g.ghosts) := by
      have := hg
      unfold Good at this
      rw [hs] at this
      simpa [sessGhost] using this
    have hpost : ∀ W : core.W, ∀ p : Option (EHit gp core) × GState core,
        pot core b { p.2 with sess := some (M, W, p.1) } = post core b M W p := fun _ _ => rfl
    simp_rw [hpost]
    rw [pot_of_good core _ hf hg, pot₁_of_closed core _ hs]
    by_cases hfin : (hmsgSet core g.cache).Finite
    · rw [expect_uniform]
      have hW : ∀ W : core.W,
          expect ((gLoop core M W 0 gp.params.L).run
              (if KnownSeed core g.cache W then { g with flag := true } else g)) (post core b M W) ≤
            (if KnownSeed core g.cache W then (1 : ℝ≥0∞) else 0) + potInL core b g hfin.toFinset := by
        intro W
        split_ifs with hK
        · refine (expect_le_of_le fun z hz => ?_).trans (le_add_right le_rfl)
          obtain ⟨c', hz', -⟩ := gLoop_support core M W _ _ _ z hz
          unfold post
          rw [pot_flag core b (by rw [hz'])]
        · refine (gLoop_bound core M W b gp.params.L 0 g hf hG hfin fun ctr' _ h2 => ?_).trans
            ((potIn_le_potInL core W b hfin).trans (le_add_left le_rfl))
          exact Option.not_isSome_iff_eq_none.1 fun hsome => hK ⟨ctr', by omega, hsome⟩
      refine (Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (hW W) zero_le).trans ?_
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_cardW_inv, one_mul, sum_knownSeed]
      exact potInL_le core b hfin
    · -- infinitely many entries: the potential is `1` throughout
      rw [pot₀_of_infinite core _ _ _ _ hfin]
      refine expect_le_of_le fun W _ => expect_le_of_le fun z hz => ?_
      have hG' : Cached core (if KnownSeed core g.cache W then { g with flag := true } else g).cache
          ((if KnownSeed core g.cache W then { g with flag := true } else g).Q ++
            (if KnownSeed core g.cache W then { g with flag := true } else g).ghosts) := by
        split_ifs <;> exact hG
      have hgood := gLoop_post_good core M W _ _ hG' z hz
      obtain ⟨c', hz', hle⟩ := gLoop_support core M W _ _ _ z hz
      unfold post
      by_cases hfl : z.2.flag = true
      · rw [pot_flag core b (g := { z.2 with sess := some (M, W, z.1) }) hfl]
      · rw [pot_of_good core b (g := { z.2 with sess := some (M, W, z.1) }) (by simpa using hfl) hgood,
          pot₁_of_infinite]
        intro hfin'
        apply hfin
        refine hfin'.subset ?_
        show hmsgSet core g.cache ⊆ hmsgSet core z.2.cache
        rw [hz']
        refine hmsgSet_mono core (le_trans ?_ hle)
        split_ifs <;> exact le_rfl
  · rw [gStart_run_open core M g hs, expect_pure]
    exact pot_mono core _ _ _ (by obtain ⟨b1, b2, b3, b4⟩ := b; simp [Prod.le_def])

/-! ### All queries -/

/-- **The step inequality for every query.** -/
theorem step_all (t : (advSpec gp core).Domain) (b : Budget) (g : GState core) :
    expect ((KG core t).run g) (fun z => pot core b z.2) ≤ pot core (b + cost core t) g := by
  rcases t with (n | t) | (⟨⟩ | (M | ⟨⟩))
  · exact step_unif core n b g
  · rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
    · exact step_hash_other core _ (fun R M h => by simp [hIdx] at h)
        (fun W ctr h => by simp [gIdx] at h) b g
    · exact step_hmsg core R (pk, r, m) b g
    · exact step_grind core W ctr b g
  · exact step_reset core b g
  · exact step_start core M b g
  · exact step_finish core b g

end loop

end SphincsG.SW.Proof.ITSR
