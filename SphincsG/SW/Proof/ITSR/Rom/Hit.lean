import SphincsG.SW.Proof.ITSR.Rom.Steps

/-!
# The potential after a stored hit

The two ways the hash-only grinding loop stores a hit, bounded for the ghost potential with the
hit appended to the ghosts (the shape `pot₁_of_hit` averages over the refill):

* a **fresh hit** (`pot₀_hit_le`, `sum_hitG_le`): the hardware `hitVal` for the all-view, the new
  ghost's own term as `instAx` at the refilled state (paid by the instance term the hardware
  `innerB` leaves unused, `main_add_instA_le_innerB`), and every old ghost's post-hit term
  (`sum_candT_gCh`);
* a **landing hit** (`pot₀_landing_le`): if the landing pair is recorded already (a real target
  or a ghost) the all-view re-records it (`landing_rerecord_le`) and the ghost pairs are
  unchanged; otherwise the pair was a candidate and becomes a ghost, keeping its own term
  (`landing_main_ghost_le`). Either way every old ghost pays its own landing increase
  (`candT_hl_le`), collected in `DG`.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.SW.Proof.ITSR

open SphincsG SphincsG.SW SphincsG.SW.Proof SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### The inner potentials -/

/-- The seed reserve with the seed `W` counted as known. -/
noncomputable def resW (b : Budget) (c : Cache core) (W : core.W) : ℝ≥0∞ :=
  (b.target : ℝ≥0∞) * (seedsW core c W + b.grind) / cardW core +
    (b.target.choose 2 : ℝ≥0∞) / cardW core

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem res_le_resW (b : Budget) (c : Cache core) (W : core.W) : res core b c ≤ resW core b c W :=
  add_le_add (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left
    (add_le_add (seeds_le_seedsW core c W) le_rfl) zero_le) _) le_rfl

open Classical in
/-- **The potential inside the loop** with seed `W`, `fuel` attempts left and the post-query
budget `b`: the pieces at landing weight `w_fuel`, `n + 1` draws and `F_fuel` future
candidates, with the seed counted as known. -/
noncomputable def potIn (W : core.W) (fuel : ℕ) (b : Budget) (g : GState core) : ℝ≥0∞ :=
  if h : (hmsgSet core g.cache).Finite then
    coreE core g.Prep g.Q g.ghosts g.cache h.toFinset (wgtIn core fuel b) (nDraws gp b + 1)
      (Fat gp fuel b) + resW core b g.cache W
  else 1

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem potIn_of_finite (W : core.W) (fuel : ℕ) (b : Budget) {g : GState core}
    (h : (hmsgSet core g.cache).Finite) :
    potIn core W fuel b g = coreE core g.Prep g.Q g.ghosts g.cache h.toFinset (wgtIn core fuel b)
      (nDraws gp b + 1) (Fat gp fuel b) + resW core b g.cache W := by
  simp [potIn, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem potIn_of_infinite (W : core.W) (fuel : ℕ) (b : Budget) {g : GState core}
    (h : ¬ (hmsgSet core g.cache).Finite) : potIn core W fuel b g = 1 := by
  simp [potIn, h]

/-- The bound on one attempt: the pieces at landing weight `w_f` with `F_f + 1` future
candidates and `n + 1` draws, with the seed counted as known. -/
noncomputable def Υ (W : core.W) (f : ℕ) (b : Budget) (g : GState core)
    (E : Finset (core.Y × HmsgInput core)) : ℝ≥0∞ :=
  coreE core g.Prep g.Q g.ghosts g.cache E (wgtIn core f b) (nDraws gp b + 1) (Fat gp f b + 1) +
    resW core b g.cache W

/-- The total landing increase on the pair `c'`: the hardware `D` at the all-view plus every
ghost's own increase. -/
noncomputable def DG (P : Prep gp) (Q G : Trans gp core) (c : Cache core)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (c' : core.Y × HmsgInput core) :
    ℝ≥0∞ :=
  D core (mk core P (Q ++ G) c) E w n F c' +
    ∑ p ∈ ghostPairs core Q G, Dc core (mk core P (Qminus core (Q ++ G) p) c) E w n F c' p

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem potIn_le_Υ (W : core.W) (f : ℕ) (b : Budget) {g : GState core}
    (hfin : (hmsgSet core g.cache).Finite) : potIn core W f b g ≤ Υ core W f b g hfin.toFinset := by
  rw [potIn_of_finite core W f b hfin]
  unfold Υ
  exact add_le_add (coreE_mono core _ _ _ _ _ le_rfl le_rfl (Nat.le_succ _)) le_rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- At the end of the loop the potential is below the inner potential. -/
theorem pot₀_le_potIn_zero (W : core.W) (b : Budget) (g : GState core) :
    pot₀ core b g.Prep g.Q g.ghosts g.cache ≤ potIn core W 0 b g := by
  by_cases hfin : (hmsgSet core g.cache).Finite
  · rw [pot₀_of_finite core b _ _ _ hfin, potIn_of_finite core W 0 b hfin, wgtIn_zero]
    have hF : Fat gp 0 b = Fcnt gp b := by unfold Fat Fcnt; omega
    rw [hF]
    exact add_le_add (coreE_mono core _ _ _ _ _ le_rfl (Nat.le_succ _) le_rfl)
      (res_le_resW core b _ W)
  · rw [pot₀_of_infinite core b _ _ _ hfin, potIn_of_infinite core W 0 b hfin]

/-! ### Ghost pairs after a hit -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem ghostPairs_append_of_notMem (Q G : Trans gp core) (t : Tgt gp core)
    (hQ : Tgt.pair t ∉ pairs core Q) :
    ghostPairs core Q (G ++ [t]) = insert (Tgt.pair t) (ghostPairs core Q G) := by
  ext p
  simp only [ghostPairs, Finset.mem_sdiff, pairs_append, pairs_singleton, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact Or.inr ⟨h, hn⟩
    · exact Or.inl h
  · rintro (rfl | ⟨h, hn⟩)
    · exact ⟨Or.inr rfl, hQ⟩
    · exact ⟨Or.inl h, hn⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem ghostPairs_append_of_mem (Q G : Trans gp core) (t : Tgt gp core)
    (h : Tgt.pair t ∈ pairs core Q ∨ Tgt.pair t ∈ pairs core G) :
    ghostPairs core Q (G ++ [t]) = ghostPairs core Q G := by
  ext p
  simp only [ghostPairs, Finset.mem_sdiff, pairs_append, pairs_singleton, Finset.mem_union,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hG | rfl, hn⟩
    · exact ⟨hG, hn⟩
    · rcases h with h | h
      · exact absurd h hn
      · exact ⟨h, hn⟩
  · rintro ⟨hG, hn⟩
    exact ⟨Or.inl hG, hn⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem notMem_ghostPairs_of_notMem {Q G : Trans gp core} {p : core.Y × HmsgInput core}
    (h : p ∉ pairs core G) : p ∉ ghostPairs core Q G :=
  fun hp => h (Finset.mem_sdiff.1 hp).1

/-! ### A fresh hit -/

/-- The pieces after a fresh hit stored as a ghost: the hardware `hitVal`, the new ghost's term
(`instAx` at the refilled state) and the old ghosts' post-hit terms. -/
noncomputable def hitG (P : Prep gp) (Q G : Trans gp core) (c : Cache core) (i : Fin gp.params.B)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp)
    (ℓ : Fin gp.params.toParams.k → LeafIdx gp) (I' : Inst gp) : ℝ≥0∞ :=
  hitVal core (mk core P (Q ++ G) c) i I' E w n F I₀ ℓ +
    instAx core { mk core P (Q ++ G) c with Prep := P.set i I' } E w n F I₀ ℓ +
    ∑ p ∈ ghostPairs core Q G, powSum w (E.erase p)
      (gCh core (mk core P (Qminus core (Q ++ G) p) c) i I' w n F I₀ ℓ p)

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The potential after a fresh hit**, pointwise in the refill. -/
theorem pot₀_hit_le (b : Budget) (P : Prep gp) (Q G : Trans gp core) (c : Cache core) (R : core.Y)
    (M : HmsgInput core) (y : Dig gp) (i : Fin gp.params.B) (hRM : c (hIdx core R M) = none)
    (hG : Cached core c (Q ++ G)) (hfin : (hmsgSet core c).Finite) (w : ℝ≥0∞) (hw : wgt core b ≤ w)
    (F : ℕ) (hF : Fcnt gp b ≤ F) (I' : Inst gp) :
    pot₀ core b (P.set i I') Q (G ++ [(R, M, y)]) (c.cacheQuery (hIdx core R M) y) ≤
      hitG core P Q G c i hfin.toFinset w (nDraws gp b) F (instOf y) (leafVec y) I' +
        res core b c := by
  have hfin' : (hmsgSet core (c.cacheQuery (hIdx core R M) y)).Finite :=
    (finite_cacheQuery_hmsg core R M y).2 hfin
  have hE : (R, M) ∉ hfin.toFinset := by rw [mem_toFinset_hmsgSet, hRM]; simp
  set E := hfin.toFinset with hEdef
  set n := nDraws gp b
  set s : FState core := mk core P (Q ++ G) c with hsdef
  have hnotQall : (R, M) ∉ pairs core (Q ++ G) := notMem_pairs_of_cached core hG hRM
  have hnotQ : (R, M) ∉ pairs core Q := fun h => hnotQall (by rw [pairs_append]; exact Finset.mem_union_left _ h)
  have hnotG : (R, M) ∉ pairs core G := fun h => hnotQall (by rw [pairs_append]; exact Finset.mem_union_right _ h)
  have hGP : ∀ p ∈ ghostPairs core Q G, p ∈ E := fun p hp => by
    rw [hEdef, Set.Finite.mem_toFinset]
    exact mem_hmsgSet_of_mem_pairs core ((cached_append core).1 hG).2 (Finset.mem_sdiff.1 hp).1
  rw [pot₀_of_finite core b _ _ _ hfin', toFinset_cacheQuery_hmsg core hfin hfin']
  have hres : res core b (c.cacheQuery (hIdx core R M) y) = res core b c := by
    unfold res
    rw [seeds_cacheQuery_of_notGrind core _ (t := hIdx core R M) y (notGrind_hIdx core R M)]
  rw [hres]
  refine add_le_add ?_ le_rfl
  refine (coreE_mono core _ _ _ _ _ hw le_rfl hF).trans ?_
  have hGP' : ghostPairs core Q (G ++ [(R, M, y)]) = insert (R, M) (ghostPairs core Q G) :=
    ghostPairs_append_of_notMem core Q G (R, M, y) hnotQ
  have hnotin : (R, M) ∉ ghostPairs core Q G := notMem_ghostPairs_of_notMem core hnotG
  unfold coreE hitG ghostSum ghostT
  rw [hGP', Finset.sum_insert hnotin]
  simp only [← List.append_assoc]
  refine le_trans (le_of_eq (add_assoc _ _ _).symm) (add_le_add_three ?_ ?_ ?_)
  · -- the hardware pieces after the hit
    unfold mainE
    exact (hit_pieces core s R M y i I' hE w n F).le
  · -- the new ghost's own term
    have hQm : Qminus core (Q ++ G ++ [(R, M, y)]) (R, M) = Q ++ G := by
      rw [Qminus_append, Qminus_of_notMem_pairs core _ hnotQall]
      have h0 : Qminus core [(R, M, y)] (R, M) = [] := Qminus_singleton_self core (R, M, y)
      rw [h0, List.append_nil]
    rw [hQm]
    exact candT_cq_self_le core { s with Prep := P.set i I' } R M y hE w n F
  · -- the old ghosts
    refine Finset.sum_le_sum fun p hp => ?_
    have hpne : Tgt.pair (R, M, y) ≠ p := fun h => hE (by
      have := hGP p hp
      rw [← h] at this
      exact this)
    have hQm : Qminus core (Q ++ G ++ [(R, M, y)]) p = Qminus core (Q ++ G) p ++ [(R, M, y)] := by
      rw [Qminus_append, Qminus_singleton_of_ne core _ hpne]
    rw [hQm]
    exact (candT_hs core (mk core P (Qminus core (Q ++ G) p) c) R M y i I' hE w n F (hGP p hp)).le

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Averaging the post-hit pieces over the digest's leaves and the refill. -/
theorem sum_hitG_le (P : Prep gp) (Q G : Trans gp core) (c : Cache core) (i : Fin gp.params.B)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (I₀ : Inst gp) (hi : P[i] = I₀) :
    ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        ∑ I' : Inst gp, qInst gp * hitG core P Q G c i E w n F I₀ ℓ I' ≤
      innerB core (mk core P (Q ++ G) c) E w (n + 1) F I₀ +
        ∑ p ∈ ghostPairs core Q G,
          ghostB core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F I₀ p := by
  unfold hitG
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 := sum_hitVal core (mk core P (Q ++ G) c) i I₀ hi E w n F
  have h2 := sum_instAx_set_le core (mk core P (Q ++ G) c) i E w n F I₀
  have h3 : ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
      ∑ I' : Inst gp, qInst gp * ∑ p ∈ ghostPairs core Q G, powSum w (E.erase p)
        (gCh core (mk core P (Qminus core (Q ++ G) p) c) i I' w n F I₀ ℓ p) ≤
      ∑ p ∈ ghostPairs core Q G,
        ghostB core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F I₀ p := by
    have hswap : ∀ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
        (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * ∑ I' : Inst gp, qInst gp *
          ∑ p ∈ ghostPairs core Q G, powSum w (E.erase p)
            (gCh core (mk core P (Qminus core (Q ++ G) p) c) i I' w n F I₀ ℓ p) =
        ∑ p ∈ ghostPairs core Q G, (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * ∑ I' : Inst gp,
          qInst gp * powSum w (E.erase p)
            (gCh core (mk core P (Qminus core (Q ++ G) p) c) i I' w n F I₀ ℓ p) := by
      intro ℓ
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [sum_candT_gCh core (mk core P (Qminus core (Q ++ G) p) c) i I₀ hi E w n F p]
    exact le_self_add
  calc _ ≤ (candSumT core (mk core P (Q ++ G) c) E w (n + 1) F +
        (F : ℝ≥0∞) * avgA core (mk core P (Q ++ G) c) E w (n + 1) F) +
        instA core (mk core P (Q ++ G) c) E w (n + 1) F I₀ +
        ∑ p ∈ ghostPairs core Q G,
          ghostB core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F I₀ p :=
        add_le_add_three h1.le h2 h3
    _ ≤ _ := add_le_add (main_add_instA_le_innerB core _ E w (n + 1) F I₀) le_rfl

/-! ### A landing hit -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The potential after a landing hit**, averaged over the refill. -/
theorem pot₀_landing_le (b : Budget) (P : Prep gp) (Q G : Trans gp core) (c : Cache core)
    (R : core.Y) (M : HmsgInput core) (y' : Dig gp) (i : Fin gp.params.B)
    (hc' : c (hIdx core R M) = some y') (hG : Cached core c (Q ++ G))
    (hfin : (hmsgSet core c).Finite) (w : ℝ≥0∞) (hw : wgt core b ≤ w) (F : ℕ) (hF : Fcnt gp b ≤ F) :
    ∑ I' : Inst gp, qInst gp * pot₀ core b (P.set i I') Q (G ++ [(R, M, y')]) c ≤
      mainE core (mk core P (Q ++ G) c) hfin.toFinset w (nDraws gp b + 1) F +
        ∑ p ∈ ghostPairs core Q G, candT core (mk core P (Qminus core (Q ++ G) p) c) hfin.toFinset w
          (nDraws gp b + 1) F p +
        DG core P Q G c hfin.toFinset w (nDraws gp b + 1) F (R, M) + res core b c := by
  have hE : (R, M) ∈ hfin.toFinset := by rw [mem_toFinset_hmsgSet, hc']; rfl
  set E := hfin.toFinset with hEdef
  set n := nDraws gp b
  set s : FState core := mk core P (Q ++ G) c with hsdef
  have hGP : ∀ p ∈ ghostPairs core Q G, p ∈ E := fun p hp => by
    rw [hEdef, Set.Finite.mem_toFinset]
    exact mem_hmsgSet_of_mem_pairs core ((cached_append core).1 hG).2 (Finset.mem_sdiff.1 hp).1
  have hpt : ∀ I', pot₀ core b (P.set i I') Q (G ++ [(R, M, y')]) c ≤
      coreE core (P.set i I') Q (G ++ [(R, M, y')]) c E w n F + res core b c := by
    intro I'
    rw [pot₀_of_finite core b _ _ _ hfin]
    exact add_le_add (coreE_mono core _ _ _ _ _ hw le_rfl hF) le_rfl
  refine (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left (hpt I') zero_le).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_qInst_const]
  refine add_le_add ?_ le_rfl
  unfold DG
  -- the old ghosts' terms
  have hold : ∀ p ∈ ghostPairs core Q G, p ≠ (R, M) →
      ∑ I' : Inst gp, qInst gp *
        candT core (mk core (P.set i I') (Qminus core (Q ++ G ++ [(R, M, y')]) p) c) E w n F p ≤
        candT core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F p +
          Dc core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F (R, M) p := by
    intro p hp hne
    have hQm : Qminus core (Q ++ G ++ [(R, M, y')]) p = Qminus core (Q ++ G) p ++ [(R, M, y')] := by
      rw [Qminus_append, Qminus_singleton_of_ne core _ (Ne.symm hne)]
    rw [hQm]
    exact candT_hl_le core (mk core P (Qminus core (Q ++ G) p) c) R M y' i hc' hE w n F hne
  by_cases hmem : (R, M) ∈ pairs core (Q ++ G)
  · -- the pair is recorded already: a re-record for the all-view
    have hGP' : ghostPairs core Q (G ++ [(R, M, y')]) = ghostPairs core Q G := by
      refine ghostPairs_append_of_mem core Q G (R, M, y') ?_
      rw [pairs_append, Finset.mem_union] at hmem
      exact hmem
    have hQall : (R, M, y') ∈ Q ++ G := mem_of_mem_pairs_of_cached core hG hc' hmem
    have hnf : ¬ Fresh3 core (Q ++ G) (R, M) y' := fun h => h hQall
    have hmainA : ∑ I' : Inst gp, qInst gp *
        mainE core (mk core (P.set i I') (Q ++ G ++ [(R, M, y')]) c) E w n F ≤
        mainE core s E w (n + 1) F + D core s E w (n + 1) F (R, M) := by
      unfold mainE
      exact (landing_rerecord_le core s R M y' i hc' hnf E w n F).trans le_self_add
    have hghostA : ∑ I' : Inst gp, qInst gp * ∑ p ∈ ghostPairs core Q G,
        candT core (mk core (P.set i I') (Qminus core (Q ++ G ++ [(R, M, y')]) p) c) E w n F p ≤
        ∑ p ∈ ghostPairs core Q G,
          (candT core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F p +
            Dc core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F (R, M) p) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p hp => ?_
      by_cases hne : p = (R, M)
      · -- the landing pair is itself a ghost: only its slot is refilled
        subst hne
        have hQm : Qminus core (Q ++ G ++ [(R, M, y')]) (R, M) = Qminus core (Q ++ G) (R, M) := by
          rw [Qminus_append]
          have h0 : Qminus core [(R, M, y')] (R, M) = [] := Qminus_singleton_self core (R, M, y')
          rw [h0, List.append_nil]
        rw [hQm]
        exact (candT_set_le core (mk core P (Qminus core (Q ++ G) (R, M)) c) i E w n F (R, M)).trans
          le_self_add
      · exact hold p hp hne
    calc _ = ∑ I' : Inst gp, qInst gp *
          mainE core (mk core (P.set i I') (Q ++ G ++ [(R, M, y')]) c) E w n F +
          ∑ I' : Inst gp, qInst gp * ∑ p ∈ ghostPairs core Q G,
            candT core (mk core (P.set i I') (Qminus core (Q ++ G ++ [(R, M, y')]) p) c) E w n F p := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I' _ => ?_
          unfold coreE ghostSum ghostT
          rw [hGP', ← List.append_assoc, mul_add]
      _ ≤ (mainE core s E w (n + 1) F + D core s E w (n + 1) F (R, M)) +
          ∑ p ∈ ghostPairs core Q G,
            (candT core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F p +
              Dc core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F (R, M) p) :=
          add_le_add hmainA hghostA
      _ = _ := by rw [Finset.sum_add_distrib]; ring
  · -- the pair is a candidate: it becomes a ghost, keeping its own term
    have hnotQ : (R, M) ∉ pairs core Q := fun h => hmem (by rw [pairs_append]; exact Finset.mem_union_left _ h)
    have hnotG : (R, M) ∉ pairs core G := fun h => hmem (by rw [pairs_append]; exact Finset.mem_union_right _ h)
    have hGP' : ghostPairs core Q (G ++ [(R, M, y')]) = insert (R, M) (ghostPairs core Q G) :=
      ghostPairs_append_of_notMem core Q G (R, M, y') hnotQ
    have hnotin : (R, M) ∉ ghostPairs core Q G := notMem_ghostPairs_of_notMem core hnotG
    have hQm : Qminus core (Q ++ G ++ [(R, M, y')]) (R, M) = Q ++ G := by
      rw [Qminus_append, Qminus_of_notMem_pairs core _ hmem]
      have h0 : Qminus core [(R, M, y')] (R, M) = [] := Qminus_singleton_self core (R, M, y')
      rw [h0, List.append_nil]
    have hmainB : ∑ I' : Inst gp, qInst gp *
        (mainE core (mk core (P.set i I') (Q ++ G ++ [(R, M, y')]) c) E w n F +
          candT core (mk core (P.set i I') (Q ++ G) c) E w n F (R, M)) ≤
        mainE core s E w (n + 1) F + D core s E w (n + 1) F (R, M) :=
      landing_main_ghost_le core s R M y' i hc' hE w n F
    have hghostB : ∑ I' : Inst gp, qInst gp * ∑ p ∈ ghostPairs core Q G,
        candT core (mk core (P.set i I') (Qminus core (Q ++ G ++ [(R, M, y')]) p) c) E w n F p ≤
        ∑ p ∈ ghostPairs core Q G,
          (candT core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F p +
            Dc core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F (R, M) p) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p hp => ?_
      exact hold p hp fun h => hnotin (h ▸ hp)
    calc _ = ∑ I' : Inst gp, qInst gp *
          (mainE core (mk core (P.set i I') (Q ++ G ++ [(R, M, y')]) c) E w n F +
            candT core (mk core (P.set i I') (Q ++ G) c) E w n F (R, M)) +
          ∑ I' : Inst gp, qInst gp * ∑ p ∈ ghostPairs core Q G,
            candT core (mk core (P.set i I') (Qminus core (Q ++ G ++ [(R, M, y')]) p) c) E w n F p := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I' _ => ?_
          unfold coreE ghostSum ghostT
          rw [hGP', Finset.sum_insert hnotin, ← List.append_assoc, hQm]
          ring
      _ ≤ (mainE core s E w (n + 1) F + D core s E w (n + 1) F (R, M)) +
          ∑ p ∈ ghostPairs core Q G,
            (candT core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F p +
              Dc core (mk core P (Qminus core (Q ++ G) p) c) E w (n + 1) F (R, M) p) :=
          add_le_add hmainB hghostB
      _ = _ := by rw [Finset.sum_add_distrib]; ring

end SphincsG.SW.Proof.ITSR
