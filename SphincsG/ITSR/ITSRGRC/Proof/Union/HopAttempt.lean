import SphincsG.ITSR.ITSRGRC.Proof.Union.HopHmsg

/-!
# The kernel commutation: one grinding attempt (the inner identity)

One attempt of the seedless game on the kernel's state, summed over the uniform randomizer,
against the hidden-key attempt: the pieces of the identity on the state `d₀` after filling the
other messages. The hidden-key side is given in its decomposed form (hits through the exposure
of a hidden point or a fresh point, misses through the continuation), the seedless side reads the
key assignment. Besides the exposure and avoidance laws, the aggregation of a hidden miss over
the randomizer (`sum_hit_over_keys`) and the law of one more hidden point (`sum_assignF_snoc`)
are used.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-- The hit type. -/
abbrev HitT (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)

/-! ### The seedless attempt, lifted -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem liftL_run_bind {α β : Type} (x : StateT (FState core) ProbComp α)
    (f : α → StateT (FState core) ProbComp β) (s : BState core) :
    (liftL (x >>= f)).run s = (liftL x).run s >>= fun p => (liftL (f p.1)).run p.2 := by
  simp only [liftL_run, StateT.run_bind,map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_apply]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem liftL_run_lift {α : Type} (x : ProbComp α) (s : BState core) :
    (liftL (StateT.lift x : StateT (FState core) ProbComp α)).run s = x >>= fun a => pure (a, s) := by
  simp only [liftL_run, StateT.run_lift, map_bind, map_pure]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The seedless game's hit test on the seedless state. -/
theorem liftL_fAfterY_run_toB (M : HmsgInput core) (R : core.Y) (y : Dig gp)
    (c : StateT (FState core) ProbComp (HitT gp core)) (d₂ : HState core) (T : Finset core.W) :
    (liftL (fAfterY core M R y c)).run (toB d₂ T) =
      (ITSRGRC.Prepared.findSlot gp.params.B d₂.Prep (instOf y)).elim ((liftL c).run (toB d₂ T))
        (fun i => ($ᵗ Inst gp : ProbComp _) >>= fun I' =>
          pure (some (R, y, i, I'), toB (recPQ (R, M, y) i I' d₂) T)) := by
  unfold fAfterY
  rw [liftL_run]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have hP : (toB d₂ T).1.Prep = d₂.Prep := rfl
  rw [hP]
  rcases ITSRGRC.Prepared.findSlot gp.params.B d₂.Prep (instOf y) with _ | i
  · simp only [Option.elim_none, liftL_run]
  · simp only [Option.elim_some, liftM_run_StateT', StateT.run_bind, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, liftM_self, map_bind, map_pure]
    rfl

/-- One attempt of the seedless game on the seedless state. -/
noncomputable def attS (M : HmsgInput core) (R : core.Y) (c : StateT (FState core) ProbComp (HitT gp core))
    (s : BState core) : ProbComp (HitT gp core × BState core) :=
  (liftL (roStep core (hIdx core R M))).run s >>= fun ys => (liftL (fAfterY core M R ys.1 c)).run ys.2

omit [Fintype core.Y] [Fintype core.W] in
theorem liftL_fAfterR_run (M : HmsgInput core) (R : core.Y)
    (c : StateT (FState core) ProbComp (HitT gp core)) (s : BState core) :
    (liftL (fAfterR core M R c)).run s = attS M R c s := by
  unfold fAfterR attS
  rw [liftL_run_bind]

omit [Fintype core.Y] [Fintype core.W] in
theorem liftL_sLoop_succ_run (M : HmsgInput core) (fuel : ℕ) (s : BState core) :
    (liftL (sLoop core M (fuel + 1))).run s =
      ($ᵗ core.Y : ProbComp _) >>= fun R => attS M R (sLoop core M fuel) s := by
  show (liftL (StateT.lift ($ᵗ core.Y) >>= fun R => fAfterR core M R (sLoop core M fuel))).run s = _
  rw [liftL_run_bind, liftL_run_lift, bind_assoc]
  refine bind_congr fun R => ?_
  rw [pure_bind, liftL_fAfterR_run]

/-! ### The seedless attempt on the kernel's state -/

/-- The hit/miss value of the seedless attempt on a visible digest `y` at the state `s`. -/
noncomputable def hitVal (M : HmsgInput core) (R : core.Y) (y : Dig gp)
    (KSc : BState core → ProbComp (HitT gp core × BState core)) (d₂ : HState core) (T : Finset core.W)
    (p : HitT gp core × BState core) : ℝ≥0∞ :=
  (ITSRGRC.Prepared.findSlot gp.params.B d₂.Prep (instOf y)).elim (Pr{let x ← KSc (toB d₂ T)}[x = p])
    (fun i => ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
      Pr{let x ← (pure (some (R, y, i, I'), toB (recPQ (R, M, y) i I' d₂) T) : ProbComp _)}[x = p])

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem probOutput_fAfterY_toB (M : HmsgInput core) (R : core.Y) (y : Dig gp)
    (c : StateT (FState core) ProbComp (HitT gp core)) (d₂ : HState core) (T : Finset core.W)
    (p : HitT gp core × BState core) :
    Pr{let x ← (liftL (fAfterY core M R y c)).run (toB d₂ T)}[x = p] =
      hitVal M R y (fun s => (liftL c).run s) d₂ T p := by
  rw [liftL_fAfterY_run_toB]
  unfold hitVal
  rcases ITSRGRC.Prepared.findSlot gp.params.B d₂.Prep (instOf y) with _ | i
  · rfl
  · simp only [Option.elim_some]
    rw [OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
    simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]

omit [Fintype core.Y] [Fintype core.W] in
/-- The seedless attempt on the kernel's state, for a valid assignment. -/
theorem probOutput_attS_setKeysM (d₀ : HState core) (M : HmsgInput core) (R : core.Y)
    (hv : visDig d₀ R M = none) {h : ℕ} (hh : hlen d₀ M = h) (κ : Fin h → core.Y)
    (hinj : Function.Injective κ) (c : StateT (FState core) ProbComp (HitT gp core)) (T : Finset core.W)
    (p : HitT gp core × BState core) :
    Pr{let x ← attS M R c (toB (setKeysM d₀ M (extK κ)) T)}[x = p] =
      ∑ j : Fin h, (if κ j = R then 1 else 0) *
          hitVal M R (ptDig d₀ M j.val) (fun s => (liftL c).run s) (setKeysM d₀ M (extK κ)) T p +
        (if ∀ j, κ j ≠ R then 1 else 0) * ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
          hitVal M R y (fun s => (liftL c).run s) (cqH (setKeysM d₀ M (extK κ)) R M y) T p := by
  unfold attS
  rw [liftL_roStep_run_toB]
  by_cases hex : ∃ j, κ j = R
  · obtain ⟨j, hj⟩ := hex
    have hjlt : j.val < (hiddenIdx d₀.pts M).length := by rw [← hlen_eq, hh]; exact j.isLt
    have hij : (hiddenIdx d₀.pts M)[j.val]? = some ((hiddenIdx d₀.pts M)[j.val]'hjlt) :=
      List.getElem?_eq_getElem hjlt
    obtain ⟨q, hq, -, -⟩ := hiddenIdx_point d₀.pts M hij
    have hvis := visDig_setKeysM_of_eq d₀ M κ hinj R hv j hij hj
    rw [hq] at hvis
    simp only [Option.map_some] at hvis
    rw [hvis]
    have hpt : ptDig d₀ M j.val = q.y := by
      unfold ptDig
      rw [hidAt_of_some hij, hq]
      rfl
    rw [Finset.sum_eq_single j (fun j' _ hj' => by
        rw [ite_eq_right (fun h' => hj' (hinj (h'.trans hj.symm))), zero_mul])
      (fun h' => absurd (Finset.mem_univ _) h')]
    rw [ite_eq_left hj, one_mul, ite_eq_right (fun hall => hall j hj), zero_mul, add_zero, hpt, pure_bind,
      probOutput_fAfterY_toB]
  · push Not at hex
    rw [visDig_setKeysM_of_notMem d₀ M κ R hv hex]
    rw [Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hex j), zero_mul], zero_add, ite_eq_left hex, one_mul,
      bind_assoc, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [SampleableType.prEvent_uniformSample_eq_singleton, pure_bind, probOutput_fAfterY_toB]

/-! ### Aggregating a hit over the randomizer -/

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- A valid assignment hits each slot of `A` with exactly one item. -/
theorem sum_indicator_eq_of_valid {A : Finset core.Y} {h : ℕ} {κ : Fin h → core.Y} (hκ : Valid A κ)
    (j : Fin h) : ∑ R ∈ A, (if κ j = R then (1 : ℝ≥0∞) else 0) = 1 := by
  rw [Finset.sum_eq_single (κ j) (fun R _ hR => ite_eq_right (Ne.symm hR)) (fun h' => absurd (hκ.2 j) h'),
    ite_eq_left rfl]

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem card_eq_sum_inv_mul (A : Finset core.Y) (c : ℝ≥0∞) : ∑ _R ∈ A, c = A.card * c := by
  rw [Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- `fillMsg` after appending a fresh hidden point: one more item for the same keys. -/
theorem fillMsg_appendPt_none (d₀ : HState core) (M : HmsgInput core) (y : Dig gp) {A : Finset core.Y}
    (hA : unusedKeys d₀ M = A) {h : ℕ} (hh : hlen d₀ M = h) :
    fillMsg M (appendPt M y none d₀) =
      assignF A (h + 1) >>= fun κ'' => pure (appendPt M y (some (κ'' (Fin.last h)))
        (setKeysM d₀ M (extK (Fin.init κ'')))) := by
  rw [fillMsg_eq (appendPt M y none d₀) M (A' := A) (h' := h + 1)
    ((unusedKeys_appendPt_none d₀ M y).trans hA)
    (by show (hiddenIdx (appendPt M y none d₀).pts M).length = h + 1
        rw [hiddenIdx_appendPt_none, List.length_append, List.length_singleton, ← hlen_eq, hh])]
  refine bind_congr fun κ'' => ?_
  rw [setKeysM_appendPt_none d₀ M y hh κ'']

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Assigning keys commutes with appending a point with a known key. -/
theorem setKeysM_appendPt_some (d₀ : HState core) (M : HmsgInput core) (y : Dig gp) (R : core.Y)
    (κ : ℕ → Option core.Y) :
    setKeysM (appendPt M y (some R) d₀) M κ = appendPt M y (some R) (setKeysM d₀ M κ) := by
  unfold setKeysM
  rw [hiddenIdx_appendPt_some]
  unfold appendPt
  simp only
  rw [setKeys_append d₀.pts _ (fun i hi => hiddenIdx_lt d₀.pts M hi) κ]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem fillMsg_appendPt_some (d₀ : HState core) (M : HmsgInput core) (y : Dig gp) (R : core.Y)
    (hv : visDig d₀ R M = none) {A : Finset core.Y} (hA : unusedKeys d₀ M = A) {h : ℕ}
    (hh : hlen d₀ M = h) :
    fillMsg M (appendPt M y (some R) d₀) =
      assignF (A.erase R) h >>= fun κ' => pure (appendPt M y (some R) (setKeysM d₀ M (extK κ'))) := by
  rw [fillMsg_eq (appendPt M y (some R) d₀) M (A' := A.erase R) (h' := h)
    ((unusedKeys_appendPt_some d₀ M y R hv).trans (by rw [hA]))
    (by show (hiddenIdx (appendPt M y (some R) d₀).pts M).length = h
        rw [hiddenIdx_appendPt_some, ← hlen_eq, hh])]
  refine bind_congr fun κ' => ?_
  rw [setKeysM_appendPt_some]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The seedless state of a new point with a known key is the state with the pair cached. -/
theorem toB_appendPt_some (d₂ : HState core) (M : HmsgInput core) (y : Dig gp) (R : core.Y)
    (hv : visDig d₂ R M = none) (T : Finset core.W) :
    toB (appendPt M y (some R) d₂) T = toB (cqH d₂ R M y) T := by
  simp only [toB, appendPt, cqH]
  rw [cacheS_append_some d₂ M y R hv, cacheS_cqH]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem toB_recPQ_appendPt_some (d₂ : HState core) (M : HmsgInput core) (y : Dig gp) (R : core.Y)
    (hv : visDig d₂ R M = none) (t) (i) (I') (T : Finset core.W) :
    toB (recPQ t i I' (appendPt M y (some R) d₂)) T = toB (recPQ t i I' (cqH d₂ R M y)) T := by
  have h := toB_appendPt_some d₂ M y R hv T
  simp only [toB, recPQ, appendPt, cqH] at h ⊢
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, -⟩ := h
  have hc : cacheS { d₂ with pts := d₂.pts ++ [⟨M, y, some R⟩] } =
      cacheS { d₂ with cache := d₂.cache.cacheQuery (hIdx core R M) y } := by
    have := congrArg FState.cache h1
    simpa using this
  rw [show cacheS { d₂ with Prep := d₂.Prep.set i I', Q := d₂.Q ++ [t], pts := d₂.pts ++ [⟨M, y, some R⟩] } =
    cacheS { d₂ with pts := d₂.pts ++ [⟨M, y, some R⟩] } from rfl, hc]
  rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem recPQ_setKeysM (t) (i) (I') (d₂ : HState core) (M : HmsgInput core) (κ : ℕ → Option core.Y) :
    recPQ t i I' (setKeysM d₂ M κ) = setKeysM (recPQ t i I' d₂) M κ := rfl

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem recPQ_cqH (t) (i) (I') (d₂ : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp) :
    recPQ t i I' (cqH d₂ R M y) = cqH (recPQ t i I' d₂) R M y := rfl

/-! ### The four pieces -/

section pieces

variable (d₀ : HState core) (M : HmsgInput core) {A : Finset core.Y} (hA : unusedKeys d₀ M = A)
  (T : Finset core.W) (p : HitT gp core × BState core)

include hA

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem visDig_none_of_mem {R : core.Y} (hR : R ∈ A) : visDig d₀ R M = none := by
  rw [← hA] at hR
  simp only [unusedKeys, usedKeys, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
    Option.isSome_iff_ne_none, not_not] at hR
  exact hR

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A hidden hit, for a fixed randomizer. -/
theorem piece_hidden_hit {h' : ℕ} (hh : hlen d₀ M = h' + 1) (hhA : h' + 1 ≤ A.card) (R : core.Y) (hR : R ∈ A)
    (j : Fin (h' + 1)) (i : Fin gp.params.B) :
    ∑ κ : Fin (h' + 1) → core.Y, Pr{let x ← assignF A (h' + 1)}[x = κ] * ((if κ j = R then 1 else 0) *
        ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (pure (some (R, ptDig d₀ M j.val, i, I'),
            toB (recPQ (R, M, ptDig d₀ M j.val) i I' (setKeysM d₀ M (extK κ))) T) : ProbComp _)}[x = p]) =
      (A.card : ℝ≥0∞)⁻¹ * ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
        Pr{let x ← (fillMsg M (expose M j.val R d₀) >>= fun d₂ =>
          pure (some (R, ptDig d₀ M j.val, i, I'), toB (recPQ (R, M, ptDig d₀ M j.val) i I' d₂) T))}[x = p] := by
  have hv := visDig_none_of_mem d₀ M hA hR
  have hjlt : j.val < (hiddenIdx d₀.pts M).length := by rw [← hlen_eq, hh]; exact j.isLt
  have hij : (hiddenIdx d₀.pts M)[j.val]? = some ((hiddenIdx d₀.pts M)[j.val]'hjlt) :=
    List.getElem?_eq_getElem hjlt
  have hexp := sum_assignF_expose A h' hhA j R hR
    (fun κ' => ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
      Pr{let x ← (pure (some (R, ptDig d₀ M j.val, i, I'),
        toB (recPQ (R, M, ptDig d₀ M j.val) i I' (setKeysM (expose M j.val R d₀) M (extK κ'))) T) : ProbComp _)}[x = p])
  have hL : ∀ κ : Fin (h' + 1) → core.Y, Pr{let x ← assignF A (h' + 1)}[x = κ] * ((if κ j = R then 1 else 0) *
      ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
        Pr{let x ← (pure (some (R, ptDig d₀ M j.val, i, I'),
          toB (recPQ (R, M, ptDig d₀ M j.val) i I' (setKeysM d₀ M (extK κ))) T) : ProbComp _)}[x = p]) =
      Pr{let x ← assignF A (h' + 1)}[x = κ] * (if κ j = R then
        ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (pure (some (R, ptDig d₀ M j.val, i, I'),
            toB (recPQ (R, M, ptDig d₀ M j.val) i I' (setKeysM (expose M j.val R d₀) M
              (extK (Fin.removeNth j κ)))) T) : ProbComp _)}[x = p] else 0) := by
    intro κ
    by_cases hj : κ j = R
    · rw [ite_eq_left hj, ite_eq_left hj, one_mul, setKeysM_expose d₀ M hh κ j hij R hj]
    · rw [ite_eq_right hj, ite_eq_right hj, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl fun κ _ => hL κ, hexp]
  congr 1
  rw [fillMsg_eq (expose M j.val R d₀) M (A' := A.erase R) (h' := h')
    (unusedKeys_expose d₀ M hij R hv |>.trans (by rw [hA]))
    (by have := hlen_expose d₀ M hij R; omega)]
  simp only [bind_assoc, pure_bind]
  simp_rw [OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ' _ => Finset.sum_congr rfl fun I' _ => by ring

omit hA [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A hidden miss, aggregated over the randomizer. -/
theorem piece_hidden_miss {h : ℕ} (hhA : h ≤ A.card) (j : Fin h) (G : (Fin h → core.Y) → ℝ≥0∞) :
    ∑ R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
        ∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * ((if κ j = R then 1 else 0) * G κ) =
      ∑ _R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
        ((A.card : ℝ≥0∞)⁻¹ * ∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * G κ) := by
  have hpos : 0 < A.card := by have := j.isLt; omega
  have hR : ∑ R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
      ((A.card : ℝ≥0∞)⁻¹ * ∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * G κ) =
      (Fintype.card core.Y : ℝ≥0∞)⁻¹ * ∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * G κ := by
    rw [card_eq_sum_inv_mul]
    calc (A.card : ℝ≥0∞) * ((Fintype.card core.Y : ℝ≥0∞)⁻¹ *
          ((A.card : ℝ≥0∞)⁻¹ * ∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * G κ))
        = ((A.card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * ((Fintype.card core.Y : ℝ≥0∞)⁻¹ *
          ∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * G κ) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _), one_mul]
  rw [hR]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  by_cases hval : Valid A κ
  · have : ∀ R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ * (Pr{let x ← assignF A h}[x = κ] * ((if κ j = R then 1 else 0) * G κ)) =
        (if κ j = R then 1 else 0) * ((Fintype.card core.Y : ℝ≥0∞)⁻¹ * (Pr{let x ← assignF A h}[x = κ] * G κ)) := by
      intro R _; ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sum_indicator_eq_of_valid hval j, one_mul]
  · rw [probOutput_assignF A h hhA κ, ite_eq_right hval]
    simp

omit [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A fresh hit, for a fixed randomizer. -/
theorem piece_fresh_hit {h : ℕ} (hh : hlen d₀ M = h) (hhA : h ≤ A.card) (R : core.Y) (hR : R ∈ A)
    (y : Dig gp) (i : Fin gp.params.B) :
    ∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * ((if ∀ j, κ j ≠ R then 1 else 0) *
        ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (pure (some (R, y, i, I'),
            toB (recPQ (R, M, y) i I' (cqH (setKeysM d₀ M (extK κ)) R M y)) T) : ProbComp _)}[x = p]) =
      (1 - (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
        Pr{let x ← (fillMsg M (appendPt M y (some R) d₀) >>= fun d₂ =>
          pure (some (R, y, i, I'), toB (recPQ (R, M, y) i I' d₂) T))}[x = p] := by
  have hv := visDig_none_of_mem d₀ M hA hR
  have hpos : 0 < A.card := Finset.card_pos.2 ⟨R, hR⟩
  rw [one_sub_mul_inv h A.card hhA hpos]
  have hav := sum_assignF_avoid A h hhA R hR
    (fun κ' => ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
      Pr{let x ← (pure (some (R, y, i, I'),
        toB (recPQ (R, M, y) i I' (cqH (setKeysM d₀ M (extK κ')) R M y)) T) : ProbComp _)}[x = p])
  have hL : ∀ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * ((if ∀ j, κ j ≠ R then 1 else 0) *
      ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
        Pr{let x ← (pure (some (R, y, i, I'),
          toB (recPQ (R, M, y) i I' (cqH (setKeysM d₀ M (extK κ)) R M y)) T) : ProbComp _)}[x = p]) =
      Pr{let x ← assignF A h}[x = κ] * (if R ∈ used κ then 0 else
        ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (pure (some (R, y, i, I'),
            toB (recPQ (R, M, y) i I' (cqH (setKeysM d₀ M (extK κ)) R M y)) T) : ProbComp _)}[x = p]) := by
    intro κ
    by_cases hex : ∃ j, κ j = R
    · rw [ite_eq_left ((mem_used κ R).2 hex), ite_eq_right (fun hall => by obtain ⟨j, hj⟩ := hex; exact hall j hj)]
      simp
    · rw [ite_eq_right (fun h' => hex ((mem_used κ R).1 h')), ite_eq_left (fun j hj => hex ⟨j, hj⟩), one_mul]
  rw [Finset.sum_congr rfl fun κ _ => hL κ, hav]
  rcases eq_or_lt_of_le hhA with heq | hlt
  · subst heq
    simp
  congr 1
  rw [fillMsg_appendPt_some d₀ M y R hv hA hh]
  simp only [bind_assoc, pure_bind]
  simp_rw [OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun κ' _ => ?_
  by_cases hval : Valid (A.erase R) κ'
  · have hv' : visDig (setKeysM d₀ M (extK κ')) R M = none :=
      visDig_setKeysM_of_notMem d₀ M κ' R hv fun j hj => Finset.ne_of_mem_erase (hval.2 j) hj
    rw [toB_recPQ_appendPt_some _ M y R hv']
    ring
  · rw [probOutput_assignF (A.erase R) h (by rw [Finset.card_erase_of_mem hR]; omega) κ', ite_eq_right hval]
    simp

omit [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A fresh miss, aggregated over the randomizer. -/
theorem piece_fresh_miss {h : ℕ} (hh : hlen d₀ M = h) (hhA : h ≤ A.card) (y : Dig gp)
    (KSc : BState core → ProbComp (HitT gp core × BState core)) :
    ∑ R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
        ∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * ((if ∀ j, κ j ≠ R then 1 else 0) *
          Pr{let x ← KSc (toB (cqH (setKeysM d₀ M (extK κ)) R M y) T)}[x = p]) =
      ∑ _R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ * ((1 - (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) *
        Pr{let x ← fillMsg M (appendPt M y none d₀) >>= fun d₁ => KSc (toB d₁ T)}[x = p]) := by
  rcases Finset.eq_empty_or_nonempty A with hAe | hAne
  · subst hAe; simp
  have hpos : 0 < A.card := Finset.card_pos.2 hAne
  rw [one_sub_mul_inv h A.card hhA hpos]
  -- the right side as one term
  have hR : ∑ R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ * ((((A.card - h : ℕ) : ℝ≥0∞) / A.card) *
      Pr{let x ← fillMsg M (appendPt M y none d₀) >>= fun d₁ => KSc (toB d₁ T)}[x = p]) =
      (((A.card - h : ℕ) : ℝ≥0∞) / Fintype.card core.Y) *
        Pr{let x ← fillMsg M (appendPt M y none d₀) >>= fun d₁ => KSc (toB d₁ T)}[x = p] := by
    rw [card_eq_sum_inv_mul, div_eq_mul_inv, div_eq_mul_inv]
    calc (A.card : ℝ≥0∞) * ((Fintype.card core.Y : ℝ≥0∞)⁻¹ * ((((A.card - h : ℕ) : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) *
          Pr{let x ← fillMsg M (appendPt M y none d₀) >>= fun d₁ => KSc (toB d₁ T)}[x = p]))
        = ((A.card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * ((((A.card - h : ℕ) : ℝ≥0∞) * (Fintype.card core.Y : ℝ≥0∞)⁻¹) *
          Pr{let x ← fillMsg M (appendPt M y none d₀) >>= fun d₁ => KSc (toB d₁ T)}[x = p]) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _), one_mul]
  rw [hR]
  -- the left side as a sum over assignments and randomizers
  have hL : ∑ R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
      ∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * ((if ∀ j, κ j ≠ R then 1 else 0) *
        Pr{let x ← KSc (toB (cqH (setKeysM d₀ M (extK κ)) R M y) T)}[x = p]) =
      ∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * ∑ R : core.Y, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
        (if R ∈ A ∧ R ∉ used κ then Pr{let x ← KSc (toB (cqH (setKeysM d₀ M (extK κ)) R M y) T)}[x = p] else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun R => ¬ R ∈ A) (fun R hR => by
      rw [Finset.mem_filter] at hR
      rw [ite_eq_right (fun h' => hR.2 h'.1), mul_zero, mul_zero]), add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun R hR => ?_
    by_cases hu : R ∈ used κ
    · rw [ite_eq_right (show ¬ (R ∈ A ∧ R ∉ used κ) from fun h' => h'.2 hu),
        ite_eq_right (show ¬ ∀ j, κ j ≠ R from fun hall => by
          obtain ⟨j, hj⟩ := (mem_used κ R).1 hu; exact hall j hj)]
      simp
    · rw [ite_eq_left (show R ∈ A ∧ R ∉ used κ from ⟨hR, hu⟩),
        ite_eq_left (show ∀ j, κ j ≠ R from fun j hj => hu ((mem_used κ R).2 ⟨j, hj⟩)), one_mul]
      ring
  rw [hL]
  rcases eq_or_lt_of_le hhA with heq | hlt
  · -- every key is taken: both sides vanish
    subst heq
    simp only [Nat.sub_self, Nat.cast_zero, ENNReal.zero_div, zero_mul]
    refine Finset.sum_eq_zero fun κ _ => ?_
    by_cases hval : Valid A κ
    · rw [Finset.sum_eq_zero fun R _ => by
        rw [ite_eq_right (fun h' => h'.2 (by rw [used_eq_of_valid_card hval]; exact h'.1)), mul_zero], mul_zero]
    · rw [probOutput_assignF A _ le_rfl κ, ite_eq_right hval, zero_mul]
  · have hsn := sum_assignF_snoc A h hlt
      (fun κ'' => Pr{let x ← KSc (toB (cqH (setKeysM d₀ M (extK (Fin.init κ''))) (κ'' (Fin.last h)) M y) T)}[x = p])
    simp only [Fin.init_snoc, Fin.snoc_last] at hsn
    rw [hsn]
    congr 1
    rw [fillMsg_appendPt_none d₀ M y hA hh]
    simp only [bind_assoc, pure_bind]
    rw [OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun κ'' _ => ?_
    by_cases hval : Valid A κ''
    · have hv' : visDig (setKeysM d₀ M (extK (Fin.init κ''))) (κ'' (Fin.last h)) M = none :=
        visDig_setKeysM_of_notMem d₀ M _ _ (visDig_none_of_mem d₀ M hA (hval.2 _)) fun j hj => by
          have := hval.1 (show κ'' j.castSucc = κ'' (Fin.last h) from hj)
          have h2 := congrArg Fin.val this
          simp only [Fin.val_castSucc, Fin.val_last] at h2
          have := j.isLt
          omega
      rw [toB_appendPt_some _ M y _ hv']
    · rw [probOutput_assignF A (h + 1) hlt κ'', ite_eq_right hval]
      simp

end pieces

/-! ### The inner identity -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The hit/miss value, with the prepared list made explicit. -/
theorem hitVal_eq (M : HmsgInput core) (R : core.Y) (y : Dig gp)
    (KSc : BState core → ProbComp (HitT gp core × BState core)) (d₂ : HState core)
    (P : ITSRGRC.Prepared (Inst gp) gp.params.B) (hP : d₂.Prep = P) (T : Finset core.W)
    (p : HitT gp core × BState core) :
    hitVal M R y KSc d₂ T p =
      (ITSRGRC.Prepared.findSlot gp.params.B P (instOf y)).elim (Pr{let x ← KSc (toB d₂ T)}[x = p])
        (fun i => ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (pure (some (R, y, i, I'), toB (recPQ (R, M, y) i I' d₂) T) : ProbComp _)}[x = p]) := by
  unfold hitVal; rw [hP]

omit [Fintype core.W] in
/-- **The inner identity of one attempt**, on the state after filling the other messages. -/
theorem inner_attempt (d₀ : HState core) (hI : PInv d₀) (M : HmsgInput core) {A : Finset core.Y}
    (hA : unusedKeys d₀ M = A) {h : ℕ} (hh : hlen d₀ M = h)
    (c : StateT (FState core) ProbComp (HitT gp core)) (T : Finset core.W)
    (p : HitT gp core × BState core) :
    ∑ R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
        Pr{let x ← fillMsg M d₀ >>= fun d₁ => attS M R c (toB d₁ T)}[x = p] =
      ∑ R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
        (∑ j : Fin h, (A.card : ℝ≥0∞)⁻¹ *
            (ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf (ptDig d₀ M j.val))).elim
              (Pr{let x ← fillMsg M d₀ >>= fun d₁ => (liftL c).run (toB d₁ T)}[x = p])
              (fun i => ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
                Pr{let x ← (fillMsg M (expose M j.val R d₀) >>= fun d₂ =>
                  pure (some (R, ptDig d₀ M j.val, i, I'),
                    toB (recPQ (R, M, ptDig d₀ M j.val) i I' d₂) T))}[x = p]) +
          (1 - (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
            (ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf y)).elim
              (Pr{let x ← fillMsg M (appendPt M y none d₀) >>= fun d₁ => (liftL c).run (toB d₁ T)}[x = p])
              (fun i => ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
                Pr{let x ← (fillMsg M (appendPt M y (some R) d₀) >>= fun d₂ =>
                  pure (some (R, y, i, I'), toB (recPQ (R, M, y) i I' d₂) T))}[x = p])) := by
  have hhA : h ≤ A.card := by rw [← hA, ← hh]; exact hI.hid_le M
  set KSc : BState core → ProbComp (HitT gp core × BState core) := fun s => (liftL c).run s with hKSc
  set cY : ℝ≥0∞ := (Fintype.card core.Y : ℝ≥0∞)⁻¹ with hcY
  set cD : ℝ≥0∞ := (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ with hcD
  set cI : ℝ≥0∞ := (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ with hcI
  -- the seedless side per randomizer, with the sums reordered
  have hLR : ∀ R ∈ A, Pr{let x ← fillMsg M d₀ >>= fun d₁ => attS M R c (toB d₁ T)}[x = p] =
      ∑ j : Fin h, (∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * ((if κ j = R then 1 else 0) *
            (ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf (ptDig d₀ M j.val))).elim
              (Pr{let x ← KSc (toB (setKeysM d₀ M (extK κ)) T)}[x = p])
              (fun i => ∑ I' : Inst gp, cI *
                Pr{let x ← (pure (some (R, ptDig d₀ M j.val, i, I'),
                  toB (recPQ (R, M, ptDig d₀ M j.val) i I' (setKeysM d₀ M (extK κ))) T) : ProbComp _)}[x = p]))) +
        ∑ y : Dig gp, cD * (∑ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * ((if ∀ j, κ j ≠ R then 1 else 0) *
            (ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf y)).elim
              (Pr{let x ← KSc (toB (cqH (setKeysM d₀ M (extK κ)) R M y) T)}[x = p])
              (fun i => ∑ I' : Inst gp, cI *
                Pr{let x ← (pure (some (R, y, i, I'),
                  toB (recPQ (R, M, y) i I' (cqH (setKeysM d₀ M (extK κ)) R M y)) T) : ProbComp _)}[x = p]))) := by
    intro R hR
    have hv := visDig_none_of_mem d₀ M hA hR
    rw [fillMsg_eq d₀ M hA hh, bind_assoc]
    simp only [pure_bind]
    rw [OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
    have hκ : ∀ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] *
        Pr{let x ← attS M R c (toB (setKeysM d₀ M (extK κ)) T)}[x = p] =
        Pr{let x ← assignF A h}[x = κ] * (∑ j : Fin h, (if κ j = R then 1 else 0) *
            (ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf (ptDig d₀ M j.val))).elim
              (Pr{let x ← KSc (toB (setKeysM d₀ M (extK κ)) T)}[x = p])
              (fun i => ∑ I' : Inst gp, cI *
                Pr{let x ← (pure (some (R, ptDig d₀ M j.val, i, I'),
                  toB (recPQ (R, M, ptDig d₀ M j.val) i I' (setKeysM d₀ M (extK κ))) T) : ProbComp _)}[x = p]) +
          (if ∀ j, κ j ≠ R then 1 else 0) * ∑ y : Dig gp, cD *
            (ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf y)).elim
              (Pr{let x ← KSc (toB (cqH (setKeysM d₀ M (extK κ)) R M y) T)}[x = p])
              (fun i => ∑ I' : Inst gp, cI *
                Pr{let x ← (pure (some (R, y, i, I'),
                  toB (recPQ (R, M, y) i I' (cqH (setKeysM d₀ M (extK κ)) R M y)) T) : ProbComp _)}[x = p])) := by
      intro κ
      by_cases hval : Valid A κ
      · rw [probOutput_attS_setKeysM d₀ M R hv hh κ hval.1 c T p]
        rfl
      · rw [probOutput_assignF A h hhA κ, ite_eq_right hval, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun κ _ => hκ κ]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun κ _ => by ring
  -- the hidden-key side per randomizer, with the fresh factor moved inside
  have hRR : ∀ R : core.Y,
      (∑ j : Fin h, (A.card : ℝ≥0∞)⁻¹ *
          (ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf (ptDig d₀ M j.val))).elim
            (Pr{let x ← fillMsg M d₀ >>= fun d₁ => KSc (toB d₁ T)}[x = p])
            (fun i => ∑ I' : Inst gp, cI *
              Pr{let x ← (fillMsg M (expose M j.val R d₀) >>= fun d₂ =>
                pure (some (R, ptDig d₀ M j.val, i, I'), toB (recPQ (R, M, ptDig d₀ M j.val) i I' d₂) T))}[x = p]) +
        (1 - (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * ∑ y : Dig gp, cD *
          (ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf y)).elim
            (Pr{let x ← fillMsg M (appendPt M y none d₀) >>= fun d₁ => KSc (toB d₁ T)}[x = p])
            (fun i => ∑ I' : Inst gp, cI *
              Pr{let x ← (fillMsg M (appendPt M y (some R) d₀) >>= fun d₂ =>
                pure (some (R, y, i, I'), toB (recPQ (R, M, y) i I' d₂) T))}[x = p])) =
      ∑ j : Fin h, (A.card : ℝ≥0∞)⁻¹ *
          (ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf (ptDig d₀ M j.val))).elim
            (Pr{let x ← fillMsg M d₀ >>= fun d₁ => KSc (toB d₁ T)}[x = p])
            (fun i => ∑ I' : Inst gp, cI *
              Pr{let x ← (fillMsg M (expose M j.val R d₀) >>= fun d₂ =>
                pure (some (R, ptDig d₀ M j.val, i, I'), toB (recPQ (R, M, ptDig d₀ M j.val) i I' d₂) T))}[x = p]) +
        ∑ y : Dig gp, cD * ((1 - (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) *
          (ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf y)).elim
            (Pr{let x ← fillMsg M (appendPt M y none d₀) >>= fun d₁ => KSc (toB d₁ T)}[x = p])
            (fun i => ∑ I' : Inst gp, cI *
              Pr{let x ← (fillMsg M (appendPt M y (some R) d₀) >>= fun d₂ =>
                pure (some (R, y, i, I'), toB (recPQ (R, M, y) i I' d₂) T))}[x = p])) := by
    intro R
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl fun R hR => by rw [hLR R hR]]
  conv_rhs => rw [Finset.sum_congr rfl fun R _ => by rw [hRR R]]
  simp only [mul_add, Finset.sum_add_distrib]
  have hswapj : ∀ (X : core.Y → Fin h → ℝ≥0∞), ∑ R ∈ A, cY * ∑ j, X R j = ∑ j, ∑ R ∈ A, cY * X R j := by
    intro X
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hswapy : ∀ (Y : core.Y → Dig gp → ℝ≥0∞), ∑ R ∈ A, cY * ∑ y, Y R y = ∑ y, ∑ R ∈ A, cY * Y R y := by
    intro Y
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswapj, hswapj, hswapy, hswapy]
  congr 1
  · -- the hidden points
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf (ptDig d₀ M j.val)) with _ | i
    · simp only [Option.elim_none]
      rw [piece_hidden_miss hhA j (fun κ => Pr{let x ← KSc (toB (setKeysM d₀ M (extK κ)) T)}[x = p])]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [fillMsg_eq d₀ M hA hh, bind_assoc]
      simp only [pure_bind]
      rw [OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
    · simp only [Option.elim_some]
      refine Finset.sum_congr rfl fun R hR => ?_
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by have := j.isLt; omega⟩
      rw [piece_hidden_hit d₀ M hA T p hh hhA R hR j i]
  · -- the fresh digests
    refine Finset.sum_congr rfl fun y _ => ?_
    have hpull : ∀ (Z : core.Y → ℝ≥0∞), ∑ R ∈ A, cY * (cD * Z R) = cD * ∑ R ∈ A, cY * Z R := by
      intro Z
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun R _ => by ring
    rw [hpull, hpull]
    congr 1
    rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B d₀.Prep (instOf y) with _ | i
    · simp only [Option.elim_none]
      exact piece_fresh_miss d₀ M hA T p hh hhA y KSc
    · simp only [Option.elim_some]
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [piece_fresh_hit d₀ M hA T p hh hhA R hR y i]

end SphincsG.ITSR.ITSRGRC.Proof.Union
