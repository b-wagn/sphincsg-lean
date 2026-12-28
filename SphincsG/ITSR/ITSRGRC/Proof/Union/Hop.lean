import SphincsG.ITSR.ITSRGRC.Proof.Union.HopInv
import SphincsG.ITSR.ITSRGRC.Proof.Union.HopEasy

/-!
# Hop B: the seedless game equals the hidden-key game

The kernel `Res` (`HopRes.lean`) maps a hidden-key state to a seedless state: it fills the hidden
keys by uniform injections into the unused keys of each message and the target seeds by a
uniform injection into the seeds not yet queried. Here the per-query commutations are assembled
(`hstep_KS_KH`): the seed-free queries via `StepT` with the target seeds fixed, the `H^grind`
query on a fresh seed via `sum_assignF_avoid`, and the target query via `sum_assignF_snoc`.
The kernel method (`Kernel.lean`) then gives `seedless_eq_hidden` and `seedless_bad_eq_hidden`.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### Generic helpers -/

theorem sum_mul_congr_support {α : Type} [Fintype α] (x : ProbComp α) (f g : α → ℝ≥0∞)
    (h : ∀ a ∈ support x, f a = g a) : ∑ a, Pr{let y ← x}[y = a] * f a = ∑ a, Pr{let y ← x}[y = a] * g a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ support x
  · rw [h a ha]
  · rw [prEvent_eq_zero_of_not_mem_support _ ha, zero_mul, zero_mul]

theorem used_snoc {S : Type} [DecidableEq S] [Fintype S] [Nonempty S] {n : ℕ} (κ : Fin n → S) (W : S) :
    used (Fin.snoc κ W : Fin (n + 1) → S) = insert W (used κ) := by
  ext x
  rw [mem_used, Finset.mem_insert, mem_used, Fin.exists_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

/-- `sum_assignF_avoid` with a constant summand. -/
theorem sum_assignF_avoid_const {S : Type} [DecidableEq S] [Fintype S] [Nonempty S] (A : Finset S)
    (h : ℕ) (hh : h ≤ A.card) (R : S) (hR : R ∈ A) (c : ℝ≥0∞) :
    ∑ κ : Fin h → S, Pr{let x ← assignF A h}[x = κ] * (if R ∈ used κ then 0 else c) =
      (((A.card - h : ℕ) : ℝ≥0∞) / A.card) * c := by
  rw [sum_assignF_avoid A h hh R hR (fun _ => c), ← Finset.sum_mul, sum_probOutput_assignF', one_mul]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem sameFields_of_mem_fillHidden {d d₁ : HState core} (hd₁ : d₁ ∈ support (fillHidden d)) :
    SameFields d d₁ :=
  support_fillAll_fields (hmsgs d) d d₁ hd₁

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem probOutput_ResT_bind_congr {β : Type} (T : Finset core.W) (d : HState core)
    (k₁ k₂ : BState core → ProbComp β) (p : β)
    (h : ∀ d₁, SameFields d d₁ → k₁ (toB d₁ T) = k₂ (toB d₁ T)) :
    Pr{let x ← ResT T d >>= k₁}[x = p] = Pr{let x ← ResT T d >>= k₂}[x = p] := by
  rw [ResT_bind, ResT_bind]
  exact probOutput_bind_congr_support _ _ _ p fun d₁ hd₁ => by
    rw [h d₁ (sameFields_of_mem_fillHidden hd₁)]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem probOutput_ResT_glocal {β : Type} {u : HState core → HState core} (hu : GLocal u)
    (T : Finset core.W) (d : HState core) (π : BState core → BState core)
    (hπ : ∀ d₁, toB (u d₁) T = π (toB d₁ T)) (k : BState core → ProbComp β) (p : β) :
    Pr{let x ← ResT T (u d) >>= k}[x = p] = Pr{let x ← ResT T d >>= fun s => k (π s)}[x = p] := by
  rw [ResT_bind, ResT_bind, probOutput_fillHidden_glocal_bind hu]
  simp only [hπ]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem probOutput_ResT_bind_zero {β : Type} (T : Finset core.W) (d : HState core)
    (k : BState core → ProbComp (β × BState core)) (p : β × BState core) (hp : p.2.2.bad = false)
    (hk : ∀ d₁, SameFields d d₁ → ∀ z ∈ support (k (toB d₁ T)), z.2.2.bad = true) :
    Pr{let x ← ResT T d >>= k}[x = p] = 0 := by
  rw [ResT_bind]
  refine probOutput_bind_of_all_zero _ _ p fun d₁ hd₁ => prEvent_eq_zero_of_not_mem_support _ fun hpz => ?_
  have := hk d₁ (sameFields_of_mem_fillHidden hd₁) p hpz
  rw [hp] at this
  cases this

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem probOutput_ResT_bind_unif' {α γ : Type} [SampleableType γ] [Fintype γ] (T : Finset core.W)
    (d : HState core) (f : γ → BState core → ProbComp (α × BState core)) (p : α × BState core) :
    Pr{let x ← ResT T d >>= fun s => ($ᵗ γ : ProbComp _) >>= fun R => f R s}[x = p] =
      ∑ R : γ, (Fintype.card γ : ℝ≥0∞)⁻¹ * Pr{let x ← ResT T d >>= f R}[x = p] := by
  rw [probOutput_bind_comm, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]

/-! ### The kernel and the bad flag -/

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
theorem bad_of_mem_Res (d : HState core) (s : BState core) (hs : s ∈ support (Res d)) :
    s.2.bad = d.bad := by
  unfold Res at hs
  rw [mem_support_bind_iff] at hs
  obtain ⟨κs, -, hs⟩ := hs
  unfold ResT at hs
  rw [support_map] at hs
  obtain ⟨d₁, hd₁, rfl⟩ := hs
  exact toB_bad_of_sameFields (sameFields_of_mem_fillHidden hd₁) _

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
theorem Q_of_mem_Res (d : HState core) (s : BState core) (hs : s ∈ support (Res d)) :
    s.1.Q = d.Q := by
  unfold Res at hs
  rw [mem_support_bind_iff] at hs
  obtain ⟨κs, -, hs⟩ := hs
  unfold ResT at hs
  rw [support_map] at hs
  obtain ⟨d₁, hd₁, rfl⟩ := hs
  rw [toB_Q, (sameFields_of_mem_fillHidden hd₁).Q]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
theorem probOutput_thenRes_Res_zero {β : Type} (x : ProbComp (β × HState core))
    (hx : ∀ z ∈ support x, z.2.bad = true) (p : β × BState core) (hp : p.2.2.bad = false) :
    Pr{let y ← thenRes Res x}[y = p] = 0 := by
  unfold thenRes
  refine probOutput_bind_of_all_zero _ _ p fun z hz => probOutput_bind_of_all_zero _ _ p fun s hs =>
    prEvent_eq_zero_of_not_mem_support _ fun hpz => ?_
  rw [mem_support_pure_iff] at hpz
  have := bad_of_mem_Res z.2 s hs
  rw [hx z hz] at this
  subst hpz
  simp only at hp
  rw [this] at hp
  cases hp

/-! ### Run lemmas for the seed queries -/

omit [Fintype core.Y] [Fintype core.W] in
theorem KS_target_run (M : HmsgInput core) (s : BState core) (hs : s.2.bad = false) :
    (KS core (.inr (.inr M))).run s = ($ᵗ core.W : ProbComp _) >>= fun W =>
      if W ∈ s.2.gseeds ∨ W ∈ s.2.tseeds then pure (none, (s.1, { s.2 with bad := true }))
      else (liftL (sLoop core M gp.params.L)).run (s.1, { s.2 with tseeds := insert W s.2.tseeds }) := by
  rw [KS_run_good core _ hs]
  show (KS₀ core (.inr (.inr M))).run s = _
  simp only [KS₀, StateT.run_bind,liftM_run_StateT', StateT.run_get, bind_assoc,
    pure_bind, liftM_self]
  refine bind_congr fun W => ?_
  split_ifs <;> simp [StateT.run_bind, StateT.run_set]

omit [Fintype core.Y] [Fintype core.W] in
theorem KS_grind_run (W : core.W) (ctr : ℕ) (s : BState core) (hs : s.2.bad = false) :
    (KS core (.inl (.inr (.inr (W, ctr))))).run s =
      if W ∈ s.2.tseeds then
        ($ᵗ core.Y : ProbComp _) >>= fun y =>
          pure (y, (s.1, { s.2 with gseeds := insert W s.2.gseeds, bad := true }))
      else (liftL (roStep core (gIdx core W ctr))).run (s.1, { s.2 with gseeds := insert W s.2.gseeds }) := by
  rw [KS_run_good core _ hs]
  show (KS₀ core (.inl (.inr (.inr (W, ctr))))).run s = _
  simp only [KS₀, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> simp [StateT.run_bind, StateT.run_set, StateT.run_lift]

omit [DecidableEq core.AdrsKey] in
theorem targetH_run (M : HmsgInput core) (d : HState core) :
    (targetH core M).run d =
      (assignF (Finset.univ \ d.gseeds) d.tcount : ProbComp _) >>= fun κ =>
        ($ᵗ core.W : ProbComp _) >>= fun W =>
          if W ∈ d.gseeds ∨ ∃ j, κ j = W then pure (none, { d with bad := true })
          else (loopH core M gp.params.L).run { d with tcount := d.tcount + 1 } := by
  unfold targetH
  simp only [StateT.run_bind, StateT.run_get, pure_bind, liftM_run_StateT', bind_assoc, liftM_self]
  refine bind_congr fun κ => bind_congr fun W => ?_
  split_ifs <;> simp [StateT.run_bind, StateT.run_set]

omit [Fintype core.Y] in
theorem grindH_run_notMem (W : core.W) (ctr : ℕ) (d : HState core) (hW : W ∉ d.gseeds) :
    (grindH core W ctr).run d =
      (assignF (Finset.univ \ d.gseeds) d.tcount : ProbComp _) >>= fun κ =>
        if ∃ j, κ j = W then
          ($ᵗ core.Y : ProbComp _) >>= fun y => pure (y, { d with gseeds := insert W d.gseeds, bad := true })
        else (otherH core (gIdx core W ctr)).run { d with gseeds := insert W d.gseeds } := by
  unfold grindH
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hW, ite_false, liftM_run_StateT', bind_assoc,
    liftM_self]
  refine bind_congr fun κ => ?_
  split_ifs <;> simp [StateT.run_bind, StateT.run_set, StateT.run_lift]

theorem KH_grind_run_mem (W : core.W) (ctr : ℕ) (d : HState core) (hb : d.bad = false)
    (hW : W ∈ d.gseeds) :
    (KH core (.inl (.inr (.inr (W, ctr))))).run d = (otherH core (gIdx core W ctr)).run d := by
  rw [KH_run_good core _ hb]
  show (grindH core W ctr).run d = _
  unfold grindH
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hW, ite_true]

/-! ### The seed-free queries -/

theorem step_seedfree (t : (advSpec core).Domain) (d : HState core) (hI : InvH d)
    (hseeds : ∀ z ∈ support ((KH core t).run d), SameSeeds d z.2)
    (hstep : ∀ T : Finset core.W, (∀ W ∈ T, W ∉ d.gseeds) → StepT T t d) (p) :
    Pr{let x ← Res d >>= fun s => (KS core t).run s}[x = p] = Pr{let x ← thenRes Res ((KH core t).run d)}[x = p] := by
  rw [probOutput_Res_bind, probOutput_thenRes_Res_of_seeds_fixed d _ hseeds p]
  refine sum_mul_congr_support _ _ _ fun κs hκ => ?_
  have hval := valid_of_mem_support_assignF _ hI.2 hκ
  exact hstep (used κs) (fun W hW => (Finset.mem_sdiff.1 (used_subset_of_valid hval hW)).2) p

/-! ### The `H^grind` query on a fresh seed -/

theorem step_grind_notMem_hop (d : HState core) (hI : InvH d) (hb : d.bad = false) (W : core.W)
    (hW : W ∉ d.gseeds) (ctr : ℕ) (p : core.Y × BState core) (hp : p.2.2.bad = false) :
    Pr{let x ← Res d >>= fun s => (KS core (.inl (.inr (.inr (W, ctr))))).run s}[x = p] =
      Pr{let x ← thenRes Res ((KH core (.inl (.inr (.inr (W, ctr))))).run d)}[x = p] := by
  have hWA : W ∈ Finset.univ \ d.gseeds := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hW⟩
  have hAe : Finset.univ \ ({ d with gseeds := insert W d.gseeds } : HState core).gseeds =
      (Finset.univ \ d.gseeds).erase W := Finset.sdiff_insert _ _ _
  -- the seedless side
  have hL : Pr{let x ← Res d >>= fun s => (KS core (.inl (.inr (.inr (W, ctr))))).run s}[x = p] =
      ∑ κ : Fin d.tcount → core.W, Pr{let x ← assignF (Finset.univ \ d.gseeds) d.tcount}[x = κ] *
        (if W ∈ used κ then 0 else Pr{let x ← (ResT (used κ) d >>= fun s =>
          (liftL (roStep core (gIdx core W ctr))).run (s.1, { s.2 with gseeds := insert W s.2.gseeds }))}[x = p]) := by
    rw [probOutput_Res_bind]
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1
    rw [probOutput_ResT_bind_congr (used κ) d
        (fun s => (KS core (.inl (.inr (.inr (W, ctr))))).run s) (fun s => if W ∈ s.2.tseeds then
        ($ᵗ core.Y : ProbComp _) >>= fun y =>
          pure (y, (s.1, { s.2 with gseeds := insert W s.2.gseeds, bad := true }))
        else (liftL (roStep core (gIdx core W ctr))).run (s.1, { s.2 with gseeds := insert W s.2.gseeds }))
      p (fun d₁ h => KS_grind_run W ctr _ (by rw [toB_bad_of_sameFields h, hb]))]
    by_cases hWT : W ∈ used κ
    · rw [ite_eq_left hWT]
      refine probOutput_ResT_bind_zero _ _ _ p hp fun d₁ h z hz => ?_
      rw [toB_tseeds, ite_eq_left hWT, mem_support_bind_iff] at hz
      obtain ⟨y, -, hz⟩ := hz
      rw [mem_support_pure_iff] at hz
      subst hz
      rfl
    · rw [ite_eq_right hWT]
      refine probOutput_ResT_bind_congr _ _ _ _ p fun d₁ h => ?_
      rw [toB_tseeds, ite_eq_right hWT]
  -- the hidden-key side
  have hR : Pr{let x ← thenRes Res ((KH core (.inl (.inr (.inr (W, ctr))))).run d)}[x = p] =
      ∑ κ : Fin d.tcount → core.W, Pr{let x ← assignF (Finset.univ \ d.gseeds) d.tcount}[x = κ] *
        (if W ∈ used κ then 0 else
          Pr{let x ← thenRes Res ((otherH core (gIdx core W ctr)).run { d with gseeds := insert W d.gseeds })}[x = p]) := by
    rw [KH_run_good core _ hb]
    show Pr{let x ← thenRes Res ((grindH core W ctr).run d)}[x = p] = _
    rw [grindH_run_notMem W ctr d hW]
    unfold thenRes
    rw [bind_assoc, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1
    by_cases hWT : W ∈ used κ
    · rw [ite_eq_left hWT, ite_eq_left ((mem_used κ W).1 hWT)]
      refine probOutput_thenRes_Res_zero (($ᵗ core.Y : ProbComp _) >>= fun y =>
        pure (y, { d with gseeds := insert W d.gseeds, bad := true })) (fun z hz => ?_) p hp
      rw [mem_support_bind_iff] at hz
      obtain ⟨y, -, hz⟩ := hz
      rw [mem_support_pure_iff] at hz
      subst hz
      rfl
    · rw [ite_eq_right hWT, ite_eq_right (fun h => hWT ((mem_used κ W).2 h))]
      rfl
  rw [hL, hR, sum_assignF_avoid _ _ hI.2 W hWA, sum_assignF_avoid_const _ _ hI.2 W hWA]
  rcases eq_or_lt_of_le hI.2 with htA | htA
  · have h0 : (((Finset.univ \ d.gseeds).card - d.tcount : ℕ) : ℝ≥0∞) = 0 := by
      rw [← htA, tsub_self, Nat.cast_zero]
    rw [h0, ENNReal.zero_div, zero_mul, zero_mul]
  · congr 1
    have hc := probOutput_thenRes_Res_of_seeds_fixed ({ d with gseeds := insert W d.gseeds } : HState core)
      ((otherH core (gIdx core W ctr)).run { d with gseeds := insert W d.gseeds })
      (fun z hz => (support_otherH (pinv_seeds hI.1 _ _ _) (notHmsg_gIdx core W ctr) z hz).2) p
    rw [hAe] at hc
    rw [hc]
    have hcard : ((Finset.univ \ d.gseeds).erase W).card = (Finset.univ \ d.gseeds).card - 1 :=
      Finset.card_erase_of_mem hWA
    refine sum_mul_congr_support _ _ _ fun κ hκ => ?_
    have hval := valid_of_mem_support_assignF _ (by rw [hcard]; omega) hκ
    have hT : ∀ W' ∈ used κ, W' ∉ ({ d with gseeds := insert W d.gseeds } : HState core).gseeds := by
      intro W' hW'
      have := used_subset_of_valid hval hW'
      rw [Finset.mem_erase, Finset.mem_sdiff] at this
      show W' ∉ insert W d.gseeds
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact this.1 h
      · exact this.2.2 h
    have hstep := stepT_grind_mem (used κ) { d with gseeds := insert W d.gseeds } hT hb W
      (Finset.mem_insert_self _ _) ctr p
    rw [KH_grind_run_mem W ctr { d with gseeds := insert W d.gseeds } hb (Finset.mem_insert_self _ _)] at hstep
    refine Eq.trans ?_ hstep
    have hu : GLocal (fun d : HState core => { d with gseeds := insert W d.gseeds }) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    rw [probOutput_ResT_glocal hu (used κ) d (fun s => (s.1, { s.2 with gseeds := insert W s.2.gseeds }))
      (fun _ => rfl)]
    refine probOutput_ResT_bind_congr _ _ _ _ p fun d₁ h => ?_
    have hWT : W ∉ used κ := fun h => (Finset.mem_erase.1 (used_subset_of_valid hval h)).1 rfl
    rw [KS_grind_run W ctr _ (by rw [toB_bad_of_sameFields h, hb])]
    simp only [toB_tseeds, toB_gseeds, hWT, ite_false, Finset.insert_idem]

/-! ### The target query -/

theorem step_target_hop (d : HState core) (hI : InvH d) (hb : d.bad = false) (M : HmsgInput core)
    (p : HitT gp core × BState core) (hp : p.2.2.bad = false) :
    Pr{let x ← Res d >>= fun s => (KS core (.inr (.inr M))).run s}[x = p] =
      Pr{let x ← thenRes Res ((KH core (.inr (.inr M))).run d)}[x = p] := by
  -- the seedless side
  have hL : Pr{let x ← Res d >>= fun s => (KS core (.inr (.inr M))).run s}[x = p] =
      ∑ κ : Fin d.tcount → core.W, Pr{let x ← assignF (Finset.univ \ d.gseeds) d.tcount}[x = κ] *
        ∑ W : core.W, (Fintype.card core.W : ℝ≥0∞)⁻¹ *
          (if W ∈ Finset.univ \ d.gseeds ∧ W ∉ used κ then
            Pr{let x ← ResT (used (Fin.snoc κ W)) d >>= fun s => (liftL (sLoop core M gp.params.L)).run s}[x = p]
          else 0) := by
    rw [probOutput_Res_bind]
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1
    rw [probOutput_ResT_bind_congr (used κ) d (fun s => (KS core (.inr (.inr M))).run s)
      (fun s => ($ᵗ core.W : ProbComp _) >>= fun W =>
        if W ∈ d.gseeds ∨ W ∈ used κ then pure (none, (s.1, { s.2 with bad := true }))
        else (liftL (sLoop core M gp.params.L)).run (s.1, { s.2 with tseeds := insert W (used κ) }))
      p (fun d₁ h => by
        rw [KS_target_run M _ (by rw [toB_bad_of_sameFields h, hb])]
        simp only [toB_gseeds, toB_tseeds, h.gseeds])]
    rw [probOutput_ResT_bind_unif']
    refine Finset.sum_congr rfl fun W _ => ?_
    congr 1
    by_cases hc : W ∈ d.gseeds ∨ W ∈ used κ
    · rw [ite_eq_right (show ¬ (W ∈ Finset.univ \ d.gseeds ∧ W ∉ used κ) from
        fun h => hc.elim (fun h1 => (Finset.mem_sdiff.1 h.1).2 h1) h.2)]
      refine probOutput_ResT_bind_zero _ _ _ p hp fun d₁ h z hz => ?_
      rw [ite_eq_left hc, mem_support_pure_iff] at hz
      subst hz
      rfl
    · rw [ite_eq_left (show W ∈ Finset.univ \ d.gseeds ∧ W ∉ used κ from
        ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => hc (Or.inl h)⟩, fun h => hc (Or.inr h)⟩)]
      simp only [hc, ite_false]
      rw [used_snoc, ResT_bind, ResT_bind]
      rfl
  -- the hidden-key side
  have hR : Pr{let x ← thenRes Res ((KH core (.inr (.inr M))).run d)}[x = p] =
      ∑ κ : Fin d.tcount → core.W, Pr{let x ← assignF (Finset.univ \ d.gseeds) d.tcount}[x = κ] *
        ∑ W : core.W, (Fintype.card core.W : ℝ≥0∞)⁻¹ *
          (if W ∈ Finset.univ \ d.gseeds ∧ W ∉ used κ then
            Pr{let x ← thenRes Res ((loopH core M gp.params.L).run { d with tcount := d.tcount + 1 })}[x = p]
          else 0) := by
    rw [KH_run_good core _ hb]
    show Pr{let x ← thenRes Res ((targetH core M).run d)}[x = p] = _
    rw [targetH_run]
    unfold thenRes
    rw [bind_assoc, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1
    rw [bind_assoc, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
    congr 1
    by_cases hc : W ∈ d.gseeds ∨ ∃ j, κ j = W
    · rw [ite_eq_left hc, ite_eq_right (show ¬ (W ∈ Finset.univ \ d.gseeds ∧ W ∉ used κ) from
        fun h => hc.elim (fun h1 => (Finset.mem_sdiff.1 h.1).2 h1) (fun h2 => h.2 ((mem_used κ W).2 h2)))]
      exact probOutput_thenRes_Res_zero (pure (none, { d with bad := true }))
        (fun z hz => by rw [mem_support_pure_iff] at hz; subst hz; rfl) p hp
    · rw [ite_eq_right hc, ite_eq_left (show W ∈ Finset.univ \ d.gseeds ∧ W ∉ used κ from
        ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => hc (Or.inl h)⟩,
          fun h => hc (Or.inr ((mem_used κ W).1 h))⟩)]
  -- the constant of the hidden-key side, with its seeds sampled afterwards
  have hc : Pr{let x ← thenRes Res ((loopH core M gp.params.L).run { d with tcount := d.tcount + 1 })}[x = p] =
      ∑ κ' : Fin (d.tcount + 1) → core.W, Pr{let x ← assignF (Finset.univ \ d.gseeds) (d.tcount + 1)}[x = κ'] *
        Pr{let x ← thenRes (ResT (used κ')) ((loopH core M gp.params.L).run { d with tcount := d.tcount + 1 })}[x = p] :=
    probOutput_thenRes_Res_of_seeds_fixed ({ d with tcount := d.tcount + 1 } : HState core) _
      (fun z hz => (support_loopH M gp.params.L (pinv_seeds hI.1 _ _ _) z hz).2) p
  -- the per-seed commutation of the loop
  have hSH : ∀ κ' : Fin (d.tcount + 1) → core.W,
      Pr{let x ← ResT (used κ') d >>= fun s => (liftL (sLoop core M gp.params.L)).run s}[x = p] =
        Pr{let x ← thenRes (ResT (used κ')) ((loopH core M gp.params.L).run { d with tcount := d.tcount + 1 })}[x = p] := by
    intro κ'
    rw [← loop_kernel (used κ') M gp.params.L _ (pinv_seeds hI.1 _ _ _) p]
    have hu : GLocal (fun d : HState core => { d with tcount := d.tcount + 1 }) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    exact (probOutput_ResT_glocal hu (used κ') d id (fun _ => rfl) _ p).symm
  rw [hL, hR]
  by_cases ht : d.tcount + 1 ≤ (Finset.univ \ d.gseeds).card
  · rw [sum_assignF_snoc _ _ ht (fun κ' => Pr{let x ← (ResT (used κ') d >>= fun s =>
        (liftL (sLoop core M gp.params.L)).run s)}[x = p]),
      sum_assignF_snoc _ _ ht (fun _ =>
        Pr{let x ← thenRes Res ((loopH core M gp.params.L).run { d with tcount := d.tcount + 1 })}[x = p])]
    congr 1
    rw [← Finset.sum_mul, sum_probOutput_assignF', one_mul, hc]
    exact Finset.sum_congr rfl fun κ' _ => by rw [hSH κ']
  · refine sum_mul_congr_support _ _ _ fun κ hκ => ?_
    have hval := valid_of_mem_support_assignF _ hI.2 hκ
    have hu : used κ = Finset.univ \ d.gseeds :=
      Finset.eq_of_subset_of_card_le (used_subset_of_valid hval)
        (by rw [card_used_of_injective hval.1]; omega)
    simp [hu]

/-! ### Assembly -/

/-- **The per-query commutation** of the kernel with the two games, on good outcomes. -/
theorem hstep_KS_KH (t : (advSpec core).Domain) (d : HState core) (hI : InvH d)
    (hdb : ¬ d.bad = true) (p : (advSpec core).Range t × BState core) (hp : ¬ p.2.2.bad = true) :
    Pr{let x ← Res d >>= fun s => (KS core t).run s}[x = p] = Pr{let x ← thenRes Res ((KH core t).run d)}[x = p] := by
  have hb : d.bad = false := by simpa using hdb
  have hp' : p.2.2.bad = false := by simpa using hp
  rcases t with (n | (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩) | (⟨⟩ | M)
  · exact step_seedfree _ d hI (sameSeeds_KH_unif hb n) (fun T _ => stepT_unif T d hb n) p
  · exact step_seedfree _ d hI
      (sameSeeds_KH_hash hI.1 hb (.inl (.thash pk a xs)) (fun W ctr h => by cases h))
      (fun T _ => stepT_thash T d hb pk a xs) p
  · exact step_seedfree _ d hI
      (sameSeeds_KH_hash hI.1 hb (.inl (.hmsg R pk r m)) (fun W ctr h => by cases h))
      (fun T _ => stepT_hmsg T d hI.1 hb R pk r m) p
  · by_cases hW : W ∈ d.gseeds
    · exact step_seedfree _ d hI
        (fun z hz => by
          rw [KH_grind_run_mem W ctr d hb hW] at hz
          exact (support_otherH hI.1 (notHmsg_gIdx core W ctr) z hz).2)
        (fun T hT => stepT_grind_mem T d hT hb W hW ctr) p
    · exact step_grind_notMem_hop d hI hb W hW ctr p hp'
  · exact step_seedfree _ d hI (sameSeeds_KH_reset hI.1 hb) (fun T _ => stepT_reset T d hb) p
  · exact step_target_hop d hI hb M p hp'

theorem hinv_KH (t : (advSpec core).Domain) (d : HState core) (hI : InvH d) (hdb : ¬ d.bad = true)
    (z) (hz : z ∈ support ((KH core t).run d)) (hzb : ¬ z.2.bad = true) : InvH z.2 :=
  invH_KH t hI (by simpa using hdb) z hz (by simpa using hzb)

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
theorem hbad_Res (d : HState core) (s : BState core) (hs : s ∈ support (Res d)) :
    (s.2.bad = true ↔ d.bad = true) := by
  rw [bad_of_mem_Res d s hs]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem invH_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) : InvH (initH core Prep₀) :=
  ⟨pinv_initH Prep₀, Nat.zero_le _⟩

/-- **Hop B, good event.** -/
theorem seedless_eq_hidden (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    Pr{let z ← (simulateQ (KS core) (ext core adv Prep₀)).run (initB core Prep₀)}[WinsB z ∧ ¬ z.2.2.bad = true] =
      Pr{let z ← (simulateQ (KH core) (ext core adv Prep₀)).run (initH core Prep₀)}[WinsH z ∧ ¬ z.2.bad = true] := by
  have h := probEvent_simulateQ_kernel_untilBad (KS core) (KH core) Res InvH
    (fun s => s.2.bad = true) (fun d => d.bad = true) hbad_Res
    (fun t s hs z hz => KS_bad_mono core t s hs z hz)
    (fun t d hd z hz => KH_bad_mono core t d hd z hz)
    hstep_KS_KH hinv_KH (ext core adv Prep₀) (initH core Prep₀) (invH_initH Prep₀)
    (by simp [initH]) WinsB WinsH
    (fun z _ _ s hs => by
      show ITSRGRC.Wins (hmsgProblem core) s.1.Q z.1.1 z.1.2.1 z.1.2.2 ↔
        ITSRGRC.Wins (hmsgProblem core) z.2.Q z.1.1 z.1.2.1 z.1.2.2
      rw [Q_of_mem_Res z.2 s hs])
  rwa [Res_initH, pure_bind] at h

/-- **Hop B, good event**, with the bad flag spelled as `= false`. -/
theorem seedless_eq_hidden' (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    Pr{let z ← (simulateQ (KS core) (ext core adv Prep₀)).run (initB core Prep₀)}[WinsB z ∧ ¬ z.2.2.bad = true] =
      Pr{let z ← (simulateQ (KH core) (ext core adv Prep₀)).run (initH core Prep₀)}[WinsH z ∧ z.2.bad = false] := by
  rw [seedless_eq_hidden]
  exact prEvent_congr _ _ _ fun z => by rw [Bool.not_eq_true]

/-- **Hop B, bad event.** -/
theorem seedless_bad_eq_hidden (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    Pr{let z ← (simulateQ (KS core) (ext core adv Prep₀)).run (initB core Prep₀)}[z.2.2.bad = true] =
      Pr{let z ← (simulateQ (KH core) (ext core adv Prep₀)).run (initH core Prep₀)}[z.2.bad = true] := by
  have h := probEvent_bad_simulateQ_kernel (KS core) (KH core) Res InvH
    (fun s => s.2.bad = true) (fun d => d.bad = true) hbad_Res
    (fun t s hs z hz => KS_bad_mono core t s hs z hz)
    (fun t d hd z hz => KH_bad_mono core t d hd z hz)
    hstep_KS_KH hinv_KH (ext core adv Prep₀) (initH core Prep₀) (invH_initH Prep₀)
    (by simp [initH])
  rwa [Res_initH, pure_bind] at h

end SphincsG.ITSR.ITSRGRC.Proof.Union
