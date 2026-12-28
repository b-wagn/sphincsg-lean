import SphincsG.ITSR.ITSRGRC.Proof.Union.HopAttempt

/-!
# The kernel commutation: the grinding loop

The hidden-key attempt, run; one attempt commutes with the kernel given that the continuations
do (`attempt_kernel`), and the loop commutes by induction on the fuel (`loop_kernel`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### The hidden-key attempt, run -/

/-- The attempt's continuation after the lookup. -/
noncomputable def attK (M : HmsgInput core) (R : core.Y)
    (contH : StateT (HState core) ProbComp (HitT gp core)) :
    Lookup gp core × HState core → ProbComp (HitT gp core × HState core)
  | (r, d') =>
    match ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf (Lookup.dig core r)) with
    | some i => (recordH core M R r i).run d'
    | none =>
      match r with
      | .fresh y => contH.run { d' with pts := d'.pts ++ [(⟨M, y, none⟩ : HPt gp core)] }
      | .visible _ => contH.run d'
      | .hidden _ _ => contH.run d'

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem attemptH_run' (M : HmsgInput core) (contH : StateT (HState core) ProbComp (HitT gp core))
    (d : HState core) :
    (attemptH core M contH).run d =
      ($ᵗ core.Y : ProbComp _) >>= fun R => (lookupH core R M).run d >>= attK M R contH := by
  unfold attemptH
  simp only [StateT.run_bind,liftM_run_StateT', bind_assoc, pure_bind, liftM_self]
  refine bind_congr fun R => bind_congr fun rd => ?_
  obtain ⟨r, d'⟩ := rd
  simp only [StateT.run_get, pure_bind]
  rcases r with y | ⟨i, y⟩ | y
  · rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y) with _ | i' <;>
      simp [attK, Lookup.dig, hs]
  · rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y) with _ | i' <;>
      simp [attK, Lookup.dig, hs]
  · rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y) with _ | i' <;>
      simp [attK, Lookup.dig, hs, StateT.run_bind, StateT.run_set]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem recordH_run_visible (M : HmsgInput core) (R : core.Y) (y : Dig gp) (i : Fin gp.params.B)
    (d : HState core) :
    (recordH core M R (.visible y) i).run d =
      ($ᵗ Inst gp : ProbComp _) >>= fun I' => pure (some (R, y, i, I'), recPQ (R, M, y) i I' d) := by
  unfold recordH
  simp only [StateT.run_bind,liftM_run_StateT', StateT.run_modify, StateT.run_pure,
    bind_assoc, pure_bind, liftM_self]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem recordH_run_hidden (M : HmsgInput core) (R : core.Y) (j : ℕ) (y : Dig gp) (i : Fin gp.params.B)
    (d : HState core) :
    (recordH core M R (.hidden j y) i).run d =
      ($ᵗ Inst gp : ProbComp _) >>= fun I' =>
        pure (some (R, y, i, I'), recPQ (R, M, y) i I' { d with pts := setKey d.pts j R }) := by
  unfold recordH
  simp only [StateT.run_bind,liftM_run_StateT', StateT.run_modify, StateT.run_pure,
    bind_assoc, pure_bind, liftM_self]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem recordH_run_fresh (M : HmsgInput core) (R : core.Y) (y : Dig gp) (i : Fin gp.params.B)
    (d : HState core) :
    (recordH core M R (.fresh y) i).run d =
      ($ᵗ Inst gp : ProbComp _) >>= fun I' =>
        pure (some (R, y, i, I'), recPQ (R, M, y) i I' (appendPt M y (some R) d)) := by
  unfold recordH
  simp only [StateT.run_bind,liftM_run_StateT', StateT.run_modify, StateT.run_pure,
    bind_assoc, pure_bind, liftM_self]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem attK_visible (M : HmsgInput core) (R : core.Y) (contH : StateT (HState core) ProbComp (HitT gp core))
    (y : Dig gp) (d' : HState core) :
    attK M R contH (.visible y, d') =
      (ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y)).elim (contH.run d')
        (fun i => (recordH core M R (.visible y) i).run d') := by
  rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y) with _ | i <;>
    simp [attK, Lookup.dig, hs]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem attK_hidden (M : HmsgInput core) (R : core.Y) (contH : StateT (HState core) ProbComp (HitT gp core))
    (j : ℕ) (y : Dig gp) (d' : HState core) :
    attK M R contH (.hidden j y, d') =
      (ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y)).elim (contH.run d')
        (fun i => (recordH core M R (.hidden j y) i).run d') := by
  rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y) with _ | i <;>
    simp [attK, Lookup.dig, hs]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem attK_fresh (M : HmsgInput core) (R : core.Y) (contH : StateT (HState core) ProbComp (HitT gp core))
    (y : Dig gp) (d' : HState core) :
    attK M R contH (.fresh y, d') =
      (ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y)).elim (contH.run (appendPt M y none d'))
        (fun i => (recordH core M R (.fresh y) i).run d') := by
  rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d'.Prep (instOf y) with _ | i <;>
    simp [attK, Lookup.dig, hs, appendPt]

/-! ### The hidden-key side of one attempt, decomposed -/

/-- The inner right-hand side of one attempt: `dP` supplies the prepared list and the hidden
digests, `d₀` the state to fill. -/
noncomputable def innerR (d₀ dP : HState core) (M : HmsgInput core) (A : Finset core.Y) (h : ℕ)
    (c : StateT (FState core) ProbComp (HitT gp core)) (T : Finset core.W)
    (p : HitT gp core × BState core) (R : core.Y) : ℝ≥0∞ :=
  ∑ j : Fin h, (A.card : ℝ≥0∞)⁻¹ *
      (ITSRGRC.Prepared.findSlot gp.params.B dP.Prep (instOf (ptDig dP M j.val))).elim
        (Pr{let x ← fillMsg M d₀ >>= fun d₁ => (liftL c).run (toB d₁ T)}[x = p])
        (fun i => ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (fillMsg M (expose M j.val R d₀) >>= fun d₂ =>
            pure (some (R, ptDig dP M j.val, i, I'), toB (recPQ (R, M, ptDig dP M j.val) i I' d₂) T))}[x = p]) +
    (1 - (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
      (ITSRGRC.Prepared.findSlot gp.params.B dP.Prep (instOf y)).elim
        (Pr{let x ← fillMsg M (appendPt M y none d₀) >>= fun d₁ => (liftL c).run (toB d₁ T)}[x = p])
        (fun i => ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (fillMsg M (appendPt M y (some R) d₀) >>= fun d₂ =>
            pure (some (R, y, i, I'), toB (recPQ (R, M, y) i I' d₂) T))}[x = p])

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem innerR_congr {M : HmsgInput core} {d d₀ : HState core} (hS : SameM M d d₀) (hF : SameFields d d₀)
    (A : Finset core.Y) (h : ℕ) (c) (T : Finset core.W) (p : HitT gp core × BState core) (R : core.Y) :
    innerR d₀ d M A h c T p R = innerR d₀ d₀ M A h c T p R := by
  unfold innerR
  simp_rw [ptDig_sameM hS, hF.Prep]

omit [Fintype core.W] in
/-- The inner identity, restated with `innerR`. -/
theorem inner_attempt' (d₀ : HState core) (hI : PInv d₀) (M : HmsgInput core) {A : Finset core.Y}
    (hA : unusedKeys d₀ M = A) {h : ℕ} (hh : hlen d₀ M = h)
    (c : StateT (FState core) ProbComp (HitT gp core)) (T : Finset core.W)
    (p : HitT gp core × BState core) :
    ∑ R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
        Pr{let x ← fillMsg M d₀ >>= fun d₁ => attS M R c (toB d₁ T)}[x = p] =
      ∑ R ∈ A, (Fintype.card core.Y : ℝ≥0∞)⁻¹ * innerR d₀ d₀ M A h c T p R :=
  inner_attempt d₀ hI M hA hh c T p

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Pulling a sum out of `Option.elim`. -/
theorem elim_tsum {α : Type} (o : Option α) (w f : HState core → ℝ≥0∞) (cI : ℝ≥0∞)
    (g : α → Inst gp → HState core → ℝ≥0∞) :
    o.elim (∑' d₀, w d₀ * f d₀) (fun i => ∑ I' : Inst gp, cI * ∑' d₀, w d₀ * g i I' d₀) =
      ∑' d₀, w d₀ * o.elim (f d₀) (fun i => ∑ I' : Inst gp, cI * g i I' d₀) := by
  rcases o with _ | i
  · rfl
  · simp only [Option.elim_some]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_congr fun d₀ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun I' _ => by ring

/-- The continuation of the kernel after a step. -/
noncomputable def kT (T : Finset core.W) : HitT gp core × HState core → ProbComp (HitT gp core × BState core) :=
  fun z => fillHidden z.2 >>= fun d₂ => pure (z.1, toB d₂ T)

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem probOutput_kT_eq_thenRes (T : Finset core.W) (x : ProbComp (HitT gp core × HState core))
    (p : HitT gp core × BState core) :
    Pr{let y ← x >>= kT T}[y = p] = Pr{let y ← thenRes (ResT T) x}[y = p] := by
  rw [thenRes_ResT_eq]; rfl

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A hit, followed by the kernel: the refill commutes with the fill. -/
theorem probOutput_hit_kT (T : Finset core.W) (u : HState core → HState core) (M : HmsgInput core)
    (R : core.Y) (y : Dig gp) (i : Fin gp.params.B) (d : HState core)
    (p : HitT gp core × BState core) :
    Pr{let x ← ((($ᵗ Inst gp : ProbComp _) >>= fun I' => pure (some (R, y, i, I'), recPQ (R, M, y) i I' (u d))) >>=
        kT T)}[x = p] =
      ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
        Pr{let x ← fillHidden (u d) >>= fun d₂ => pure (some (R, y, i, I'), toB (recPQ (R, M, y) i I' d₂) T)}[x = p] := by
  rw [bind_assoc, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, pure_bind]
  congr 1
  show Pr{let x ← fillHidden (recPQ (R, M, y) i I' (u d)) >>= fun d₂ => pure (some (R, y, i, I'), toB d₂ T)}[x = p] = _
  exact probOutput_fillHidden_glocal_bind (glocal_recPQ (R, M, y) i I') (u d) _ p

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
/-- **The hidden-key attempt on an invisible randomizer, decomposed.** -/
theorem hidden_attempt_decomp (T : Finset core.W) (d : HState core) (hI : PInv d) (M : HmsgInput core)
    (R : core.Y) (hR : R ∈ unusedKeys d M) (c : StateT (FState core) ProbComp (HitT gp core))
    (contH : StateT (HState core) ProbComp (HitT gp core))
    (ih : ∀ d', PInv d' → ∀ p, Pr{let x ← ResT T d' >>= fun s => (liftL c).run s}[x = p] =
      Pr{let x ← thenRes (ResT T) (contH.run d')}[x = p])
    (p : HitT gp core × BState core) :
    Pr{let x ← ((lookupH core R M).run d >>= attK M R contH) >>= kT T}[x = p] =
      ∑' d₀, Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] *
        innerR d₀ d M (unusedKeys d M) (hiddenIdx d.pts M).length c T p R := by
  have hv : visDig d R M = none := by
    simpa [unusedKeys, usedKeys] using hR
  have hhA : (hiddenIdx d.pts M).length ≤ (unusedKeys d M).card := hI.hid_le M
  rw [bind_assoc, probOutput_bind_eq_expect, expect_lookupH d R M hv hhA]
  set A := unusedKeys d M with hA
  set h := (hiddenIdx d.pts M).length with hh
  set w : HState core → ℝ≥0∞ := fun d₀ => Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] with hw
  -- the hidden points
  have hexp : ∀ j : Fin (hiddenIdx d.pts M).length,
      Pr{let x ← (attK M R contH (.hidden ((hiddenIdx d.pts M).get j)
          (Option.elim (d.pts[(hiddenIdx d.pts M).get j]?) default HPt.y), d) >>= kT T)}[x = p] =
        (ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf (ptDig d M j.val))).elim
          (∑' d₀, w d₀ * Pr{let x ← fillMsg M d₀ >>= fun d₁ => (liftL c).run (toB d₁ T)}[x = p])
          (fun i => ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
            ∑' d₀, w d₀ * Pr{let x ← (fillMsg M (expose M j.val R d₀) >>= fun d₂ =>
              pure (some (R, ptDig d M j.val, i, I'), toB (recPQ (R, M, ptDig d M j.val) i I' d₂) T))}[x = p]) := by
    intro j
    rw [attK_hidden, ← ptDig_eq_get]
    rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf (ptDig d M j.val)) with _ | i
    · simp only [Option.elim_none]
      rw [probOutput_kT_eq_thenRes, ← ih d hI p, ResT_bind]
      exact probOutput_fillHidden_decomp_bind (MLocal.id M) d _ p
    · simp only [Option.elim_some]
      rw [recordH_run_hidden, ← expose_eq_setKey_get, probOutput_hit_kT T (expose M j.val R) M R _ i d p]
      refine Finset.sum_congr rfl fun I' _ => ?_
      congr 1
      exact probOutput_fillHidden_decomp_bind (mlocal_expose M j.val R) d _ p
  -- the fresh digests
  have hfr : ∀ y : Dig gp,
      Pr{let x ← attK M R contH (.fresh y, d) >>= kT T}[x = p] =
        (ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf y)).elim
          (Pr{let x ← thenRes (ResT T) (contH.run (appendPt M y none d))}[x = p])
          (fun i => ∑ I' : Inst gp, (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ *
            ∑' d₀, w d₀ * Pr{let x ← (fillMsg M (appendPt M y (some R) d₀) >>= fun d₂ =>
              pure (some (R, y, i, I'), toB (recPQ (R, M, y) i I' d₂) T))}[x = p]) := by
    intro y
    rw [attK_fresh]
    rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf y) with _ | i
    · simp only [Option.elim_none]
      rw [probOutput_kT_eq_thenRes]
    · simp only [Option.elim_some]
      rw [recordH_run_fresh, probOutput_hit_kT T (appendPt M y (some R)) M R y i d p]
      refine Finset.sum_congr rfl fun I' _ => ?_
      congr 1
      exact probOutput_fillHidden_decomp_bind (mlocal_appendPt M y (some R)) d _ p
  erw [Finset.sum_congr rfl fun j _ => congrArg (fun x => ((unusedKeys d M).card : ℝ≥0∞)⁻¹ * x) (hexp j)]
  rw [expect_uniform]
  erw [Finset.sum_congr rfl fun (y : Dig gp) _ =>
    congrArg (fun x => (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ * x) (hfr y)]
  simp_rw [elim_tsum]
  rcases eq_or_lt_of_le hhA with heq | hlt
  · -- every key is taken: the fresh part vanishes
    have hz : (1 - (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) = 0 := by
      rw [heq, ENNReal.mul_inv_cancel (by
        have : 0 < A.card := by have := Finset.card_pos.2 ⟨R, hR⟩; exact this
        exact_mod_cast this.ne') (ENNReal.natCast_ne_top _), tsub_self]
    rw [hz, zero_mul, add_zero]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_congr fun d₀ => ?_
    unfold innerR
    rw [hz, zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · -- the fresh miss continues from a state with the invariant
    have hmiss : ∀ y : Dig gp, Pr{let x ← thenRes (ResT T) (contH.run (appendPt M y none d))}[x = p] =
        ∑' d₀, w d₀ * Pr{let x ← fillMsg M (appendPt M y none d₀) >>= fun d₁ => (liftL c).run (toB d₁ T)}[x = p] := by
      intro y
      rw [← ih (appendPt M y none d) (pinv_miss_fresh hI hv hlt y) p, ResT_bind]
      exact probOutput_fillHidden_decomp_bind (mlocal_appendPt M y none) d _ p
    simp_rw [hmiss, elim_tsum]
    simp only [Finset.mul_sum]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← tsum_add]
    refine tsum_congr fun d₀ => ?_
    unfold innerR
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun y _ => by ring

/-! ### One attempt and the loop -/

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem probOutput_thenRes_bind_unif {α : Type} (T : Finset core.W) (f : core.Y → ProbComp (α × HState core))
    (p : α × BState core) :
    Pr{let x ← thenRes (ResT T) (($ᵗ core.Y : ProbComp _) >>= f)}[x = p] =
      ∑ R : core.Y, (Fintype.card core.Y : ℝ≥0∞)⁻¹ * Pr{let x ← thenRes (ResT T) (f R)}[x = p] := by
  unfold thenRes
  rw [bind_assoc, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem probOutput_ResT_bind_unif {α : Type} (T : Finset core.W) (d : HState core)
    (f : core.Y → BState core → ProbComp (α × BState core)) (p : α × BState core) :
    Pr{let x ← ResT T d >>= fun s => ($ᵗ core.Y : ProbComp _) >>= fun R => f R s}[x = p] =
      ∑ R : core.Y, (Fintype.card core.Y : ℝ≥0∞)⁻¹ * Pr{let x ← ResT T d >>= f R}[x = p] := by
  rw [probOutput_bind_comm, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]

omit [Fintype core.W] in
/-- **One attempt commutes with the kernel**, given that the continuations do. -/
theorem attempt_kernel (T : Finset core.W) (d : HState core) (hI : PInv d) (M : HmsgInput core)
    (c : StateT (FState core) ProbComp (HitT gp core)) (contH : StateT (HState core) ProbComp (HitT gp core))
    (ih : ∀ d', PInv d' → ∀ p, Pr{let x ← ResT T d' >>= fun s => (liftL c).run s}[x = p] =
      Pr{let x ← thenRes (ResT T) (contH.run d')}[x = p])
    (p : HitT gp core × BState core) :
    Pr{let x ← ResT T d >>= fun s => ($ᵗ core.Y : ProbComp _) >>= fun R => attS M R c s}[x = p] =
      Pr{let x ← thenRes (ResT T) ((attemptH core M contH).run d)}[x = p] := by
  rw [attemptH_run', probOutput_thenRes_bind_unif, probOutput_ResT_bind_unif]
  have hsplit : ∀ f : core.Y → ℝ≥0∞, ∑ R, f R =
      ∑ R ∈ unusedKeys d M, f R + ∑ R ∈ Finset.univ.filter (fun R => R ∉ unusedKeys d M), f R := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ unusedKeys d M),
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsplit, hsplit]
  congr 1
  · -- invisible randomizers
    have hH : ∀ R ∈ unusedKeys d M, Pr{let x ← thenRes (ResT T) ((lookupH core R M).run d >>= attK M R contH)}[x = p] =
        ∑' d₀, Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] *
          innerR d₀ d M (unusedKeys d M) (hiddenIdx d.pts M).length c T p R := by
      intro R hR
      rw [← probOutput_kT_eq_thenRes]
      exact hidden_attempt_decomp T d hI M R hR c contH ih p
    have hL : ∀ R, Pr{let x ← ResT T d >>= attS M R c}[x = p] =
        ∑' d₀, Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] *
          Pr{let x ← fillMsg M d₀ >>= fun d₁ => attS M R c (toB d₁ T)}[x = p] := by
      intro R
      rw [ResT_bind]
      exact probOutput_fillHidden_decomp_bind (MLocal.id M) d _ p
    conv_lhs => rw [Finset.sum_congr rfl fun R _ => by rw [hL R]]
    conv_rhs => rw [Finset.sum_congr rfl fun R hR => by rw [hH R hR]]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_congr fun d₀ => ?_
    by_cases hd₀ : d₀ ∈ support (fillAll ((hmsgs d).erase M) d)
    · have hS := support_fillAll_M M _ (List.Nodup.not_mem_erase (hmsgs_nodup d)) d d₀ hd₀
      have hF := support_fillAll_fields _ d d₀ hd₀
      have hI₀ := pinv_fillAll _ d hI d₀ hd₀
      have hmul : ∀ (f g : core.Y → ℝ≥0∞), (∑ R ∈ unusedKeys d M, (Fintype.card core.Y : ℝ≥0∞)⁻¹ * f R =
          ∑ R ∈ unusedKeys d M, (Fintype.card core.Y : ℝ≥0∞)⁻¹ * g R) →
          ∑ R ∈ unusedKeys d M, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
              (Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] * f R) =
            ∑ R ∈ unusedKeys d M, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
              (Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] * g R) := by
        intro f g hfg
        have : ∀ X : core.Y → ℝ≥0∞, ∑ R ∈ unusedKeys d M, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
            (Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] * X R) =
            Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] *
              ∑ R ∈ unusedKeys d M, (Fintype.card core.Y : ℝ≥0∞)⁻¹ * X R := by
          intro X
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun R _ => by ring
        rw [this, this, hfg]
      refine hmul _ _ ?_
      rw [inner_attempt' d₀ hI₀ M (A := unusedKeys d M) hS.unused (h := (hiddenIdx d.pts M).length) hS.hlen c T p]
      exact Finset.sum_congr rfl fun R _ => by rw [innerR_congr hS hF]
    · rw [prEvent_eq_zero_of_not_mem_support _ hd₀]
      simp
  · -- visible randomizers
    refine Finset.sum_congr rfl fun R hR => ?_
    congr 1
    rw [Finset.mem_filter] at hR
    have hvis : (visDig d R M).isSome := by
      have := hR.2
      simp only [unusedKeys, usedKeys, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
        not_not] at this
      exact this
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hvis
    rw [lookupH_run_vis d R M hy, pure_bind, attK_visible]
    rcases hs : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf y) with _ | i
    · simp only [Option.elim_none]
      rw [← ih d hI p, ResT_bind, ResT_bind]
      refine probOutput_bind_congr_support _ _ _ p fun d₁ hd₁ => ?_
      rw [← liftL_fAfterR_run]
      unfold fAfterR
      rw [liftL_run_bind, liftL_roStep_run_toB, support_fillAll_vis _ d hI d₁ hd₁ R M y hy, pure_bind,
        liftL_fAfterY_run_toB, (support_fillAll_fields _ d d₁ hd₁).Prep, hs]
      rfl
    · simp only [Option.elim_some]
      rw [recordH_run_visible]
      refine kernel_glocal' T d ($ᵗ Inst gp) (fun I' => some (R, y, i, I')) (fun I' => recPQ (R, M, y) i I')
        (fun I' => glocal_recPQ (R, M, y) i I') _ _ (fun d₁ hd₁ => ?_) rfl _
      rw [← liftL_fAfterR_run]
      unfold fAfterR
      rw [liftL_run_bind, liftL_roStep_run_toB, support_fillAll_vis _ d hI d₁ hd₁ R M y hy, pure_bind,
        liftL_fAfterY_run_toB, (support_fillAll_fields _ d d₁ hd₁).Prep, hs]
      rfl

omit [Fintype core.W] in
/-- **The grinding loop commutes with the kernel.** -/
theorem loop_kernel (T : Finset core.W) (M : HmsgInput core) :
    ∀ (fuel : ℕ) (d : HState core), PInv d → ∀ p : HitT gp core × BState core,
      Pr{let x ← ResT T d >>= fun s => (liftL (sLoop core M fuel)).run s}[x = p] =
        Pr{let x ← thenRes (ResT T) ((loopH core M fuel).run d)}[x = p]
  | 0, d, _, p => by
      refine kernel_glocal' T d (pure () : ProbComp Unit) (fun _ => none) (fun _ d => d)
        (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩) _ _ (fun d₁ _ => ?_) ?_ _
      · show (liftL (pure none)).run (toB d₁ T) = _
        simp [liftL_run]
      · show (pure none : StateT (HState core) ProbComp (HitT gp core)).run d = _
        simp
  | fuel + 1, d, hI, p => by
      have h := attempt_kernel T d hI M (sLoop core M fuel) (loopH core M fuel)
        (fun d' hI' p' => loop_kernel T M fuel d' hI' p') p
      rw [show loopH core M (fuel + 1) = attemptH core M (loopH core M fuel) from rfl, ← h]
      exact probOutput_bind_congr_support _ _ _ p fun s _ => by rw [liftL_sLoop_succ_run]

end SphincsG.ITSR.ITSRGRC.Proof.Union
