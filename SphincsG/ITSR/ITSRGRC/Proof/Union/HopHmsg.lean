import SphincsG.ITSR.ITSRGRC.Proof.Union.HopEasy

/-!
# The kernel commutation: the adversary's `H_msg` query

For a visible pair both games return its digest. For an invisible pair the hidden-key game
exposes a hidden point of the message (probability `1/n` each) or draws a fresh digest; the
seedless game on the kernel's state reads the key assignment. The two laws agree by the exposure
and avoidance laws of uniform injections (`sum_assignF_expose`, `sum_assignF_avoid`).
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### Pieces -/

theorem one_sub_mul_inv (h n : ℕ) (_hh : h ≤ n) (hn : 0 < n) :
    (1 : ℝ≥0∞) - (h : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = ((n - h : ℕ) : ℝ≥0∞) / n := by
  rw [ENNReal.natCast_sub, div_eq_mul_inv,
    ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.2 (by exact_mod_cast hn.ne')),
    ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)]

theorem probOutput_bind_eq_expect {α β : Type} (x : ProbComp α) (k : α → ProbComp β) (p : β) :
    Pr{let y ← x >>= k}[y = p] = expect x (fun a => Pr{let x ← k a}[x = p]) := by
  unfold expect; exact OracleComp.prEvent_bind_eq_tsum _ _ _

/-- The digest of the `j`-th hidden point of `M`. -/
def ptDig (d : HState core) (M : HmsgInput core) (j : ℕ) : Dig gp :=
  Option.elim (d.pts[hidAt d M j]?) default HPt.y

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ptDig_eq_get (d : HState core) (M : HmsgInput core) (j : Fin (hiddenIdx d.pts M).length) :
    ptDig d M j.val = Option.elim (d.pts[(hiddenIdx d.pts M).get j]?) default HPt.y := by
  unfold ptDig
  rw [hidAt_of_some (List.getElem?_eq_getElem j.isLt), List.get_eq_getElem]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ptDig_sameM {M : HmsgInput core} {d d₀ : HState core} (h : SameM M d d₀) (j : ℕ) :
    ptDig d₀ M j = ptDig d M j := by
  unfold ptDig hidAt
  rw [h.hidden]
  rcases hj : (hiddenIdx d.pts M)[j]? with _ | i
  · simp only [Option.getD_none]
    have h1 : d.pts[d.pts.length]? = none := List.getElem?_eq_none_iff.2 le_rfl
    have h2 : d₀.pts[d₀.pts.length]? = none := List.getElem?_eq_none_iff.2 le_rfl
    rw [h1, h2]
  · simp only [Option.getD_some]
    rw [h.pts i (List.mem_iff_getElem?.2 ⟨j, hj⟩)]

omit [Fintype core.Y] [Fintype core.W] in
/-- The seedless game's `H_msg` step on the seedless state. -/
theorem liftL_roStep_run_toB (d₁ : HState core) (R : core.Y) (M : HmsgInput core) (T : Finset core.W) :
    (liftL (roStep core (hIdx core R M))).run (toB d₁ T) =
      match visDig d₁ R M with
      | some y => pure (y, toB d₁ T)
      | none => ($ᵗ Dig gp : ProbComp _) >>= fun y => pure (y, toB (cqH d₁ R M y) T) := by
  rw [liftL_run, roStep_run]
  have hc : (toB d₁ T).1.cache (hIdx core R M) = visDig d₁ R M := rfl
  rw [hc]
  rcases hv : visDig d₁ R M with _ | y
  · simp only [map_bind, map_pure]
    refine bind_congr fun y => ?_
    rw [toB_cqH]
  · simp only [map_pure]

/-- The `H_msg` continuation of the hidden-key game after a lookup. -/
noncomputable def hmsgK (R : core.Y) (M : HmsgInput core) :
    Lookup gp core × HState core → ProbComp (Dig gp × HState core)
  | (.visible y, d') => pure (y, d')
  | (.hidden i y, d') => pure (y, { d' with pts := setKey d'.pts i R })
  | (.fresh y, d') => pure (y, cqH d' R M y)

omit [Fintype core.W] in
theorem hmsgH_run' (R : core.Y) (M : HmsgInput core) (d : HState core) :
    (hmsgH core R M).run d = (lookupH core R M).run d >>= hmsgK R M := by
  unfold hmsgH
  rw [StateT.run_bind]
  refine bind_congr fun rd => ?_
  obtain ⟨r, d'⟩ := rd
  cases r <;> simp [hmsgK,StateT.run_modify, StateT.run_pure]

omit [Fintype core.Y] [Fintype core.W] in
theorem KS_hmsg_run (R : core.Y) (pk) (root) (m) {s : BState core} (hs : s.2.bad = false) :
    (KS core (.inl (.inr (.inl (.hmsg R pk root m))))).run s =
      (liftL (roStep core (hIdx core R (pk, root, m)))).run s := by
  rw [KS_run_good core _ hs]; rfl

theorem KH_hmsg_run (R : core.Y) (pk) (root) (m) {d : HState core} (hd : d.bad = false) :
    (KH core (.inl (.inr (.inl (.hmsg R pk root m))))).run d = (hmsgH core R (pk, root, m)).run d := by
  rw [KH_run_good core _ hd]; rfl

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- `fillMsg` with the parameters rewritten. -/
theorem fillMsg_eq (d' : HState core) (M : HmsgInput core) {A' : Finset core.Y} {h' : ℕ}
    (hA : unusedKeys d' M = A') (hh : hlen d' M = h') :
    fillMsg M d' = assignF A' h' >>= fun κ => pure (setKeysM d' M (extK κ)) := by
  subst hA; subst hh; rfl

omit [SampleableType core.Y] [Fintype core.Y] [Fintype core.W] in
/-- The seedless game's `H_msg` read on the kernel's state, for a valid assignment. -/
theorem probOutput_read_setKeysM (d₀ : HState core) (R : core.Y) (M : HmsgInput core)
    (hv : visDig d₀ R M = none) {h : ℕ} (hh : hlen d₀ M = h) (κ : Fin h → core.Y)
    (hinj : Function.Injective κ) (T : Finset core.W) (p : Dig gp × BState core) :
    Pr{let x ← (match visDig (setKeysM d₀ M (extK κ)) R M with
        | some y => pure (y, toB (setKeysM d₀ M (extK κ)) T)
        | none => ($ᵗ Dig gp : ProbComp _) >>= fun y => pure (y, toB (cqH (setKeysM d₀ M (extK κ)) R M y) T))}[x = p] =
      ∑ j : Fin h, (if κ j = R then 1 else 0) *
          Pr{let x ← (pure (ptDig d₀ M j.val, toB (setKeysM d₀ M (extK κ)) T) : ProbComp _)}[x = p] +
        (if ∀ j, κ j ≠ R then 1 else 0) * ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (pure (y, toB (cqH (setKeysM d₀ M (extK κ)) R M y) T) : ProbComp _)}[x = p] := by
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
    rw [ite_eq_left hj, one_mul, ite_eq_right (fun hall => hall j hj), zero_mul, add_zero, hpt]
  · push Not at hex
    rw [visDig_setKeysM_of_notMem d₀ M κ R hv hex]
    rw [Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hex j), zero_mul], zero_add, ite_eq_left hex, one_mul,
      OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
    simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]

omit [Fintype core.W] in
/-- **The inner computation of the `H_msg` case**, on the state after filling the other
messages. -/
theorem inner_hmsg (d₀ : HState core) (hI : PInv d₀) (R : core.Y) (M : HmsgInput core)
    (hv : visDig d₀ R M = none) {A : Finset core.Y} (hA : unusedKeys d₀ M = A) {h : ℕ}
    (hh : hlen d₀ M = h) (T : Finset core.W) (p : Dig gp × BState core) :
    Pr{let x ← fillMsg M d₀ >>= fun d₁ => (liftL (roStep core (hIdx core R M))).run (toB d₁ T)}[x = p] =
      ∑ j : Fin h, (A.card : ℝ≥0∞)⁻¹ *
          Pr{let x ← fillMsg M (expose M j.val R d₀) >>= fun d₂ => pure (ptDig d₀ M j.val, toB d₂ T)}[x = p] +
        (1 - (h : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← fillMsg M (cqH d₀ R M y) >>= fun d₂ => pure (y, toB d₂ T)}[x = p] := by
  have hhA : h ≤ A.card := by rw [← hA, ← hh]; exact hI.hid_le M
  have hR : R ∈ A := by rw [← hA]; simp [unusedKeys, usedKeys, hv]
  have hpos : 0 < A.card := Finset.card_pos.2 ⟨R, hR⟩
  rw [fillMsg_eq d₀ M hA hh, bind_assoc]
  simp only [pure_bind]
  rw [OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
  -- the summand for a valid assignment
  have hsum : ∀ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] *
      Pr{let x ← (liftL (roStep core (hIdx core R M))).run (toB (setKeysM d₀ M (extK κ)) T)}[x = p] =
      Pr{let x ← assignF A h}[x = κ] * (∑ j : Fin h, (if κ j = R then 1 else 0) *
          Pr{let x ← (pure (ptDig d₀ M j.val, toB (setKeysM d₀ M (extK κ)) T) : ProbComp _)}[x = p] +
        (if R ∈ used κ then 0 else 1) * ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (pure (y, toB (cqH (setKeysM d₀ M (extK κ)) R M y) T) : ProbComp _)}[x = p]) := by
    intro κ
    by_cases hval : Valid A κ
    · rw [liftL_roStep_run_toB]
      refine congrArg _ ((probOutput_read_setKeysM d₀ R M hv hh κ hval.1 T p).trans ?_)
      congr 1
      by_cases hex : ∃ j, κ j = R
      · rw [ite_eq_left ((mem_used κ R).2 hex), ite_eq_right (fun hall => by obtain ⟨j, hj⟩ := hex; exact hall j hj)]
      · rw [ite_eq_right (fun h' => hex ((mem_used κ R).1 h')), ite_eq_left (fun j hj => hex ⟨j, hj⟩)]
    · rw [probOutput_assignF A h hhA κ, ite_eq_right hval, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun κ _ => hsum κ]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · -- the exposures
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by have := j.isLt; omega⟩
    have hjlt : j.val < (hiddenIdx d₀.pts M).length := by rw [← hlen_eq, hh]; exact j.isLt
    have hij : (hiddenIdx d₀.pts M)[j.val]? = some ((hiddenIdx d₀.pts M)[j.val]'hjlt) :=
      List.getElem?_eq_getElem hjlt
    have hexp := sum_assignF_expose A h' hhA j R hR
      (fun κ' => Pr{let x ← (pure (ptDig d₀ M j.val, toB (setKeysM (expose M j.val R d₀) M (extK κ')) T) :
        ProbComp _)}[x = p])
    have hL : ∀ κ : Fin (h' + 1) → core.Y, Pr{let x ← assignF A (h' + 1)}[x = κ] * ((if κ j = R then 1 else 0) *
        Pr{let x ← (pure (ptDig d₀ M j.val, toB (setKeysM d₀ M (extK κ)) T) : ProbComp _)}[x = p]) =
        Pr{let x ← assignF A (h' + 1)}[x = κ] * (if κ j = R then
          Pr{let x ← (pure (ptDig d₀ M j.val, toB (setKeysM (expose M j.val R d₀) M (extK (Fin.removeNth j κ))) T) :
            ProbComp _)}[x = p] else 0) := by
      intro κ
      by_cases hj : κ j = R
      · rw [ite_eq_left hj, ite_eq_left hj, one_mul, setKeysM_expose d₀ M hh κ j hij R hj]
      · rw [ite_eq_right hj, ite_eq_right hj, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun κ _ => hL κ, hexp]
    congr 1
    rw [fillMsg_eq (expose M j.val R d₀) M (A' := A.erase R) (h' := h')
      (unusedKeys_expose d₀ M hij R hv |>.trans (by rw [hA]))
      (by have := hlen_expose d₀ M hij R; omega), bind_assoc, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun κ' _ => ?_
    rw [pure_bind]
  · -- the fresh digests
    rw [one_sub_mul_inv h A.card hhA hpos]
    have hav := sum_assignF_avoid A h hhA R hR
      (fun κ' => ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
        Pr{let x ← (pure (y, toB (cqH (setKeysM d₀ M (extK κ')) R M y) T) : ProbComp _)}[x = p])
    have hL : ∀ κ : Fin h → core.Y, Pr{let x ← assignF A h}[x = κ] * ((if R ∈ used κ then 0 else 1) *
        ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (pure (y, toB (cqH (setKeysM d₀ M (extK κ)) R M y) T) : ProbComp _)}[x = p]) =
        Pr{let x ← assignF A h}[x = κ] * (if R ∈ used κ then 0 else ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
          Pr{let x ← (pure (y, toB (cqH (setKeysM d₀ M (extK κ)) R M y) T) : ProbComp _)}[x = p]) := by
      intro κ
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun κ _ => hL κ, hav]
    congr 1
    have hB : ∀ y : Dig gp, Pr{let x ← fillMsg M (cqH d₀ R M y) >>= fun d₂ => pure (y, toB d₂ T)}[x = p] =
        ∑ κ' : Fin h → core.Y, Pr{let x ← assignF (A.erase R) h}[x = κ'] *
          Pr{let x ← (pure (y, toB (cqH (setKeysM d₀ M (extK κ')) R M y) T) : ProbComp _)}[x = p] := by
      intro y
      rw [fillMsg_eq (cqH d₀ R M y) M (A' := A.erase R) (h' := h)
        (unusedKeys_cqH d₀ R M y |>.trans (by rw [hA])) hh, bind_assoc, OracleComp.prEvent_bind_eq_tsum,
        tsum_fintype]
      refine Finset.sum_congr rfl fun κ' _ => ?_
      rw [pure_bind, setKeysM_cqH]
    simp_rw [hB, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ' _ => Finset.sum_congr rfl fun y _ => by ring

/-! ### The `H_msg` step -/

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem lookupH_run_vis (d : HState core) (R : core.Y) (M : HmsgInput core) {y : Dig gp}
    (hv : visDig d R M = some y) : (lookupH core R M).run d = pure (.visible y, d) := by
  unfold lookupH
  simp [StateT.run_bind, StateT.run_get, hv]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem expose_eq_setKey_get (d : HState core) (M : HmsgInput core) (R : core.Y)
    (j : Fin (hiddenIdx d.pts M).length) :
    expose M j.val R d = { d with pts := setKey d.pts ((hiddenIdx d.pts M).get j) R } := by
  unfold expose
  rw [hidAt_of_some (List.getElem?_eq_getElem j.isLt), List.get_eq_getElem]

/-- **The `H_msg` query commutes with the kernel.** -/
theorem stepT_hmsg (T : Finset core.W) (d : HState core) (hI : PInv d) (hb : d.bad = false)
    (R : core.Y) (pk) (root) (m) :
    StepT T (.inl (.inr (.inl (.hmsg R pk root m)))) d := by
  intro p
  rw [KH_hmsg_run R pk root m hb, hmsgH_run']
  set M : HmsgInput core := (pk, root, m) with hM
  have hKS : ∀ d₁ ∈ support (fillHidden d),
      (KS core (.inl (.inr (.inl (.hmsg R pk root m))))).run (toB d₁ T) =
        (liftL (roStep core (hIdx core R M))).run (toB d₁ T) := by
    intro d₁ hd₁
    rw [KS_hmsg_run R pk root m (by rw [toB_bad, (support_fillAll_fields _ d d₁ hd₁).bad, hb])]
  rcases hv : visDig d R M with _ | y
  · -- an invisible pair
    have hL : Pr{let x ← ResT T d >>= fun s => (KS core (.inl (.inr (.inl (.hmsg R pk root m))))).run s}[x = p] =
        ∑' d₀, Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] *
          Pr{let x ← fillMsg M d₀ >>= fun d₁ => (liftL (roStep core (hIdx core R M))).run (toB d₁ T)}[x = p] := by
      rw [ResT_bind, probOutput_bind_congr_support (fillHidden d)
        (fun d₁ => (KS core (.inl (.inr (.inl (.hmsg R pk root m))))).run (toB d₁ T))
        (fun d₁ => (liftL (roStep core (hIdx core R M))).run (toB d₁ T)) p
        (fun d₁ hd₁ => by rw [hKS d₁ hd₁])]
      exact probOutput_fillHidden_decomp_bind (MLocal.id M) d _ p
    rw [hL, thenRes_ResT_eq, bind_assoc, probOutput_bind_eq_expect,
      expect_lookupH d R M hv (hI.hid_le M)]
    -- the two continuations of the lookup
    have hexp : ∀ j : Fin (hiddenIdx d.pts M).length,
        Pr{let x ← ((hmsgK R M (.hidden ((hiddenIdx d.pts M).get j)
            (Option.elim (d.pts[(hiddenIdx d.pts M).get j]?) default HPt.y), d) >>=
          fun z => fillHidden z.2 >>= fun d₂ => pure (z.1, toB d₂ T)) :
            ProbComp ((advSpec core).Range (.inl (.inr (.inl (.hmsg R pk root m)))) × BState core))}[x = p] =
        ∑' d₀, Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] *
          Pr{let x ← fillMsg M (expose M j.val R d₀) >>= fun d₂ => pure (ptDig d M j.val, toB d₂ T)}[x = p] := by
      intro j
      show Pr{let x ← pure (_, { d with pts := setKey d.pts ((hiddenIdx d.pts M).get j) R }) >>= _}[x = p] = _
      rw [pure_bind, ← ptDig_eq_get, ← expose_eq_setKey_get]
      exact probOutput_fillHidden_decomp_bind (mlocal_expose M j.val R) d _ p
    have hfr : ∀ y : Dig gp,
        Pr{let x ← ((hmsgK R M (.fresh y, d) >>= fun z => fillHidden z.2 >>= fun d₂ => pure (z.1, toB d₂ T)) :
            ProbComp ((advSpec core).Range (.inl (.inr (.inl (.hmsg R pk root m)))) × BState core))}[x = p] =
        ∑' d₀, Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] *
          Pr{let x ← fillMsg M (cqH d₀ R M y) >>= fun d₂ => pure (y, toB d₂ T)}[x = p] := by
      intro y
      show Pr{let x ← pure (y, cqH d R M y) >>= _}[x = p] = _
      rw [pure_bind]
      exact probOutput_fillHidden_decomp_bind (mlocal_cqH M R y) d _ p
    erw [Finset.sum_congr rfl fun j _ => congrArg (fun x => ((unusedKeys d M).card : ℝ≥0∞)⁻¹ * x) (hexp j)]
    rw [expect_uniform]
    erw [Finset.sum_congr rfl fun (y : Dig gp) _ => congrArg (fun x => (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ * x) (hfr y)]
    -- pull the sum over the other messages' fill outside
    simp only [Finset.mul_sum]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← tsum_add]
    refine tsum_congr fun d₀ => ?_
    by_cases hd₀ : d₀ ∈ support (fillAll ((hmsgs d).erase M) d)
    · have hS := support_fillAll_M M _ (List.Nodup.not_mem_erase (hmsgs_nodup d)) d d₀ hd₀
      have hI₀ := pinv_fillAll _ d hI d₀ hd₀
      rw [inner_hmsg d₀ hI₀ R M (by rw [hS.vis, hv]) (A := unusedKeys d M) hS.unused
        (h := hlen d M) hS.hlen T p]
      simp_rw [ptDig_sameM hS]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun y _ => by ring
    · rw [prEvent_eq_zero_of_not_mem_support _ hd₀, zero_mul]
      simp
  · -- a visible pair
    refine kernel_glocal' T d (pure () : ProbComp Unit) (fun _ => y) (fun _ d => d)
      (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩) _ _ (fun d₁ hd₁ => ?_) ?_ _
    · rw [hKS d₁ hd₁, liftL_roStep_run_toB,
        support_fillAll_vis _ d hI d₁ hd₁ R M y hv]
      simp
    · rw [lookupH_run_vis d R M hv, pure_bind]
      simp [hmsgK]

end SphincsG.ITSR.ITSRGRC.Proof.Union
