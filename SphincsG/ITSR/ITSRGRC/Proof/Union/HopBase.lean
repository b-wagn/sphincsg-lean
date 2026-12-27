import SphincsG.ITSR.ITSRGRC.Proof.Union.HopSupp
import SphincsG.ITSR.ITSRGRC.Proof.Union.Kernel

/-!
# The kernel commutation: generic reductions

The laws of the two sides of the per-query commutation with the target seeds fixed (`ResT`),
and the reductions used by the cases of `Hop.lean`:

* `probOutput_bind_congr_*`: congruence of bind probabilities under equal laws / on supports;
* `kernel_glocal`: a step that samples `x` and applies a globally local update `v x` on both
  sides commutes with `ResT`;
* `probOutput_Res_eq`, `probOutput_thenRes_Res_of_seeds_fixed`: reducing the kernel `Res` to
  `ResT` when the step does not touch the seeds.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### Congruences -/

theorem probOutput_bind_congr_support {α β : Type} (x : ProbComp α) (f g : α → ProbComp β) (p : β)
    (h : ∀ a ∈ support x, Pr{let x ← f a}[x = p] = Pr{let x ← g a}[x = p]) :
    Pr{let y ← x >>= f}[y = p] = Pr{let y ← x >>= g}[y = p] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ support x
  · rw [h a ha]
  · rw [prEvent_eq_zero_of_not_mem_support _ ha, zero_mul, zero_mul]

theorem probOutput_bind_congr_law {α β : Type} (x x' : ProbComp α) (f : α → ProbComp β) (p : β)
    (h : ∀ a, Pr{let y ← x}[y = a] = Pr{let x ← x'}[x = a]) :
    Pr{let y ← x >>= f}[y = p] = Pr{let x ← x' >>= f}[x = p] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  exact tsum_congr fun a => by rw [h a]

theorem probOutput_bind_of_all_zero {α β : Type} (x : ProbComp α) (f : α → ProbComp β) (p : β)
    (h : ∀ a ∈ support x, Pr{let x ← f a}[x = p] = 0) : Pr{let y ← x >>= f}[y = p] = 0 := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  refine tsum_eq_zero_iff.2 fun a => ?_
  by_cases ha : a ∈ support x
  · rw [h a ha, mul_zero]
  · rw [prEvent_eq_zero_of_not_mem_support _ ha, zero_mul]

/-! ### The two sides with the seeds fixed -/

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem ResT_bind {β : Type} (T : Finset core.W) (d : HState core) (k : BState core → ProbComp β) :
    ResT T d >>= k = fillHidden d >>= fun d₁ => k (toB d₁ T) := by
  unfold ResT; rw [bind_map_left]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem thenRes_ResT_eq {β : Type} (T : Finset core.W) (x : ProbComp (β × HState core)) :
    thenRes (ResT T) x = x >>= fun z => fillHidden z.2 >>= fun d₂ => pure (z.1, toB d₂ T) := by
  unfold thenRes
  refine bind_congr fun z => ?_
  rw [ResT_bind]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- The law of the hidden fill after a globally local update, at the level of binds. -/
theorem probOutput_fillHidden_glocal_bind {β : Type} {u : HState core → HState core} (hu : GLocal u)
    (d : HState core) (k : HState core → ProbComp β) (p : β) :
    Pr{let x ← fillHidden (u d) >>= k}[x = p] = Pr{let x ← fillHidden d >>= fun d₁ => k (u d₁)}[x = p] := by
  rw [probOutput_bind_congr_law _ (u <$> fillHidden d) k p (probOutput_fillHidden_glocal hu d),
    bind_map_left]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- **A step that samples and applies a globally local update commutes with `ResT`.** -/
theorem kernel_glocal {α β : Type} (T : Finset core.W) (d : HState core) (X : ProbComp α)
    (out : α → β) (v : α → HState core → HState core) (hv : ∀ x, GLocal (v x))
    (kS : BState core → ProbComp (β × BState core)) (kH : ProbComp (β × HState core))
    (hS : ∀ d₁, SameFields d d₁ → kS (toB d₁ T) = X >>= fun x => pure (out x, toB (v x d₁) T))
    (hH : kH = X >>= fun x => pure (out x, v x d)) (p : β × BState core) :
    Pr{let x ← ResT T d >>= kS}[x = p] = Pr{let x ← thenRes (ResT T) kH}[x = p] := by
  rw [ResT_bind, thenRes_ResT_eq, hH, bind_assoc]
  simp only [pure_bind]
  have hR : ∀ x, Pr{let y ← fillHidden (v x d) >>= fun d₂ => pure (out x, toB d₂ T)}[y = p] =
      Pr{let y ← fillHidden d >>= fun d₁ => pure (out x, toB (v x d₁) T)}[y = p] :=
    fun x => probOutput_fillHidden_glocal_bind (hv x) d _ p
  rw [probOutput_bind_congr_support _ _ (fun x => fillHidden d >>= fun d₁ => pure (out x, toB (v x d₁) T))
    p (fun x _ => hR x)]
  rw [probOutput_bind_comm]
  refine probOutput_bind_congr_support _ _ _ p fun d₁ hd₁ => ?_
  rw [hS d₁ (support_fillAll_fields _ d d₁ hd₁)]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- `kernel_glocal` with the first game's step known on the support of the fill only. -/
theorem kernel_glocal' {α β : Type} (T : Finset core.W) (d : HState core) (X : ProbComp α)
    (out : α → β) (v : α → HState core → HState core) (hv : ∀ x, GLocal (v x))
    (kS : BState core → ProbComp (β × BState core)) (kH : ProbComp (β × HState core))
    (hS : ∀ d₁ ∈ support (fillHidden d), kS (toB d₁ T) = X >>= fun x => pure (out x, toB (v x d₁) T))
    (hH : kH = X >>= fun x => pure (out x, v x d)) (p : β × BState core) :
    Pr{let x ← ResT T d >>= kS}[x = p] = Pr{let x ← thenRes (ResT T) kH}[x = p] := by
  rw [ResT_bind, thenRes_ResT_eq, hH, bind_assoc]
  simp only [pure_bind]
  have hR : ∀ x, Pr{let y ← fillHidden (v x d) >>= fun d₂ => pure (out x, toB d₂ T)}[y = p] =
      Pr{let y ← fillHidden d >>= fun d₁ => pure (out x, toB (v x d₁) T)}[y = p] :=
    fun x => probOutput_fillHidden_glocal_bind (hv x) d _ p
  rw [probOutput_bind_congr_support _ _ (fun x => fillHidden d >>= fun d₁ => pure (out x, toB (v x d₁) T))
    p (fun x _ => hR x)]
  rw [probOutput_bind_comm]
  refine probOutput_bind_congr_support _ _ _ p fun d₁ hd₁ => ?_
  rw [hS d₁ hd₁]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- The decomposition of the hidden fill at a message, at the level of binds. -/
theorem probOutput_fillHidden_decomp_bind {β : Type} {M : HmsgInput core} {u : HState core → HState core}
    (hu : MLocal M u) (d : HState core) (k : HState core → ProbComp β) (p : β) :
    Pr{let x ← fillHidden (u d) >>= k}[x = p] =
      ∑' d₀, Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] * Pr{let x ← fillMsg M (u d₀) >>= k}[x = p] := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  simp_rw [probOutput_fillHidden_decomp hu d]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun d₀ => ?_
  rw [OracleComp.prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun d₁ => by ring

/-! ### Reducing `Res` to `ResT` -/

/-- The kernel with explicit seed parameters. -/
noncomputable def ResG (G : Finset core.W) (n : ℕ) (d : HState core) : ProbComp (BState core) :=
  assignF (Finset.univ \ G) n >>= fun κs => ResT (used κs) d

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
theorem Res_eq (d : HState core) : Res d = ResG d.gseeds d.tcount d := rfl

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
theorem probOutput_ResG_bind {β : Type} (G : Finset core.W) (n : ℕ) (d : HState core)
    (k : BState core → ProbComp β) (p : β) :
    Pr{let x ← ResG G n d >>= k}[x = p] =
      ∑ κs : Fin n → core.W, Pr{let x ← assignF (Finset.univ \ G) n}[x = κs] * Pr{let x ← ResT (used κs) d >>= k}[x = p] := by
  rw [ResG, bind_assoc, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
theorem probOutput_Res_bind {β : Type} (d : HState core) (k : BState core → ProbComp β) (p : β) :
    Pr{let x ← Res d >>= k}[x = p] =
      ∑ κs : Fin d.tcount → core.W, Pr{let x ← assignF (Finset.univ \ d.gseeds) d.tcount}[x = κs] *
        Pr{let x ← ResT (used κs) d >>= k}[x = p] :=
  probOutput_ResG_bind _ _ d k p

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- When the step keeps the seeds, the kernel's seed sample can be taken outside. -/
theorem probOutput_thenRes_Res_of_seeds_fixed {β : Type} (d : HState core)
    (x : ProbComp (β × HState core))
    (hx : ∀ z ∈ support x, z.2.gseeds = d.gseeds ∧ z.2.tcount = d.tcount) (p : β × BState core) :
    Pr{let y ← thenRes Res x}[y = p] =
      ∑ κs : Fin d.tcount → core.W, Pr{let x ← assignF (Finset.univ \ d.gseeds) d.tcount}[x = κs] *
        Pr{let y ← thenRes (ResT (used κs)) x}[y = p] := by
  have hz : ∀ z ∈ support x, Pr{let x ← Res z.2 >>= fun s => pure (z.1, s)}[x = p] =
      Pr{let x ← ResG d.gseeds d.tcount z.2 >>= fun s => pure (z.1, s)}[x = p] := by
    intro z hz
    obtain ⟨hg, ht⟩ := hx z hz
    rw [Res_eq, hg, ht]
  unfold thenRes
  rw [probOutput_bind_congr_support _ _ _ p hz]
  rw [OracleComp.prEvent_bind_eq_tsum]
  simp only [probOutput_ResG_bind, Finset.mul_sum]
  simp only [OracleComp.prEvent_bind_eq_tsum (oa := x)]
  have hswap : ∀ (f : (β × HState core) → (Fin d.tcount → core.W) → ℝ≥0∞),
      ∑' z, ∑ κs, f z κs = ∑ κs, ∑' z, f z κs := by
    intro f
    have h1 : ∀ z, ∑ κs, f z κs = ∑' κs, f z κs := fun z => (tsum_fintype _).symm
    have h2 : ∑ κs, ∑' z, f z κs = ∑' κs, ∑' z, f z κs := (tsum_fintype _).symm
    simp_rw [h1]
    rw [h2, tsum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun κs _ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun z => by ring

end SphincsG.ITSR.ITSRGRC.Proof.Union
