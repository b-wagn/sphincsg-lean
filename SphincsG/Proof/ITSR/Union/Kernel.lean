import VCVio

/-!
# Game hops through a kernel

Two stateful handlers `K₁ : QueryImpl spec (StateT σ₁ ProbComp)` and
`K₂ : QueryImpl spec (StateT σ₂ ProbComp)` are related by a *kernel* `Res : σ₂ → ProbComp σ₁`
(a randomized map from the states of the second game to those of the first) if every query
step commutes with it:

    Res d >>= (K₁ t).run   ≡   (K₂ t).run d >>= fun (a, d') => (a, ·) <$> Res d'

as output distributions, for every state `d` satisfying an invariant preserved by `K₂`. Then
the whole simulations commute (`probOutput_simulateQ_kernel`), so an event on the first game's
final state that is determined by the second game's final state (through `Res`) has the same
probability in both games (`probEvent_simulateQ_kernel`).

This is the lazy-versus-forgetful sampling principle: `K₂` may *forget* information (the keys of
hidden points, the seeds of targets) or *pre-sample* it, as long as `Res` resamples what was
forgotten with the right conditional law and the next step of `K₁` cannot tell the difference.
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.Proof.ITSR.Union

variable {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ α : Type}

/-- The second game's step followed by the kernel. -/
def thenRes (Res : σ₂ → ProbComp σ₁) (x : ProbComp (α × σ₂)) : ProbComp (α × σ₁) := do
  let z ← x
  let s ← Res z.2
  pure (z.1, s)

theorem thenRes_bind_assoc (Res : σ₂ → ProbComp σ₁) (x : ProbComp (α × σ₂))
    {β : Type} (k : α × σ₁ → ProbComp β) :
    thenRes Res x >>= k = x >>= fun z => Res z.2 >>= fun s => k (z.1, s) := by
  simp only [thenRes, bind_assoc, pure_bind]

/-- **Kernel commutation lifts to simulations.** -/
theorem probOutput_simulateQ_kernel (K₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (K₂ : QueryImpl spec (StateT σ₂ ProbComp)) (Res : σ₂ → ProbComp σ₁) (Inv : σ₂ → Prop)
    (hstep : ∀ (t : spec.Domain) (d : σ₂), Inv d → ∀ p,
      Pr[= p | Res d >>= fun s => (K₁ t).run s] = Pr[= p | thenRes Res ((K₂ t).run d)])
    (hinv : ∀ (t : spec.Domain) (d : σ₂), Inv d → ∀ z ∈ support ((K₂ t).run d), Inv z.2)
    (oa : OracleComp spec α) (d : σ₂) (hd : Inv d) (p : α × σ₁) :
    Pr[= p | Res d >>= fun s => (simulateQ K₁ oa).run s] =
      Pr[= p | thenRes Res ((simulateQ K₂ oa).run d)] := by
  induction oa using OracleComp.inductionOn generalizing d with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, thenRes, pure_bind]
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      -- reassociate the left side to expose the first step
      have hL : (Res d >>= fun s => (K₁ t).run s >>= fun u => (simulateQ K₁ (oa u.1)).run u.2) =
          (Res d >>= fun s => (K₁ t).run s) >>= fun u => (simulateQ K₁ (oa u.1)).run u.2 := by
        simp only [bind_assoc]
      rw [hL, probOutput_bind_eq_tsum]
      -- the first step commutes
      have h1 : ∀ u, Pr[= u | Res d >>= fun s => (K₁ t).run s] *
          Pr[= p | (simulateQ K₁ (oa u.1)).run u.2] =
          Pr[= u | thenRes Res ((K₂ t).run d)] * Pr[= p | (simulateQ K₁ (oa u.1)).run u.2] := by
        intro u; rw [hstep t d hd u]
      rw [tsum_congr h1, ← probOutput_bind_eq_tsum, thenRes_bind_assoc, probOutput_bind_eq_tsum]
      -- the continuations commute by the induction hypothesis
      have h2 : ∀ z : spec.Range t × σ₂,
          Pr[= z | (K₂ t).run d] *
            Pr[= p | Res z.2 >>= fun s => (simulateQ K₁ (oa z.1)).run s] =
          Pr[= z | (K₂ t).run d] * Pr[= p | thenRes Res ((simulateQ K₂ (oa z.1)).run z.2)] := by
        intro z
        by_cases hz : z ∈ support ((K₂ t).run d)
        · rw [ih z.1 z.2 (hinv t d hd z hz)]
        · rw [(probOutput_eq_zero_iff _ _).2 hz, zero_mul, zero_mul]
      rw [tsum_congr h2, ← probOutput_bind_eq_tsum]
      simp only [thenRes, bind_assoc]

/-- The kernel preserves an event whose first-game version is determined by the second game's
state: the event probabilities agree. -/
theorem probEvent_simulateQ_kernel (K₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (K₂ : QueryImpl spec (StateT σ₂ ProbComp)) (Res : σ₂ → ProbComp σ₁) (Inv : σ₂ → Prop)
    (hstep : ∀ (t : spec.Domain) (d : σ₂), Inv d → ∀ p,
      Pr[= p | Res d >>= fun s => (K₁ t).run s] = Pr[= p | thenRes Res ((K₂ t).run d)])
    (hinv : ∀ (t : spec.Domain) (d : σ₂), Inv d → ∀ z ∈ support ((K₂ t).run d), Inv z.2)
    (oa : OracleComp spec α) (d : σ₂) (hd : Inv d)
    (P : α × σ₁ → Prop) (P' : α × σ₂ → Prop) [DecidablePred P] [DecidablePred P']
    (hP : ∀ (z : α × σ₂), z ∈ support ((simulateQ K₂ oa).run d) →
      ∀ s ∈ support (Res z.2), (P (z.1, s) ↔ P' z)) :
    Pr[P | Res d >>= fun s => (simulateQ K₁ oa).run s] = Pr[P' | (simulateQ K₂ oa).run d] := by
  have hpt : ∀ p, Pr[= p | Res d >>= fun s => (simulateQ K₁ oa).run s] =
      Pr[= p | thenRes Res ((simulateQ K₂ oa).run d)] :=
    probOutput_simulateQ_kernel K₁ K₂ Res Inv hstep hinv oa d hd
  rw [probEvent_eq_tsum_ite, tsum_congr fun p => by rw [hpt p], ← probEvent_eq_tsum_ite]
  unfold thenRes
  rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ support ((simulateQ K₂ oa).run d)
  · have hin : Pr[P | Res z.2 >>= fun s => (pure (z.1, s) : ProbComp (α × σ₁))] =
        if P' z then 1 else 0 := by
      rw [probEvent_bind_eq_tsum]
      have : ∀ s, Pr[= s | Res z.2] * Pr[P | (pure (z.1, s) : ProbComp (α × σ₁))] =
          Pr[= s | Res z.2] * (if P' z then 1 else 0) := by
        intro s
        by_cases hs : s ∈ support (Res z.2)
        · rw [probEvent_pure]
          congr 1
          simp only [hP z hz s hs]
        · rw [(probOutput_eq_zero_iff _ _).2 hs, zero_mul, zero_mul]
      rw [tsum_congr this, ENNReal.tsum_mul_right,
        tsum_probOutput_eq_one' NeverFail.probFailure_eq_zero, one_mul]
    rw [hin]
    split_ifs <;> simp
  · rw [(probOutput_eq_zero_iff _ _).2 hz, zero_mul]
    split_ifs <;> simp

/-! ### Kernels until a bad event

The same principle when the two games agree only *until a bad event*: `bad₁`/`bad₂` are
absorbing on each side (`hmono₁`, `hmono₂`), compatible through the kernel (`hbad`), and the
steps commute on good states for good outcomes (`hstep`). Then the probability of every good
outcome agrees (`probOutput_simulateQ_kernel_untilBad`), hence the probability of any good event
and of the bad event (`probEvent_simulateQ_kernel_untilBad`, `probEvent_bad_simulateQ_kernel`),
and an event of the first game is bounded by its good part in the second game plus the
probability of bad (`probEvent_le_kernel_untilBad`).
-/

/-- An absorbing predicate stays true along a simulation. -/
theorem bad_of_mem_support_simulateQ {σ : Type} (K : QueryImpl spec (StateT σ ProbComp))
    (bad : σ → Prop)
    (hmono : ∀ (t : spec.Domain) (s : σ), bad s → ∀ z ∈ support ((K t).run s), bad z.2)
    (oa : OracleComp spec α) (s : σ) (hs : bad s) :
    ∀ z ∈ support ((simulateQ K oa).run s), bad z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
      intro z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hs
  | query_bind t oa ih =>
      intro z hz
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨u, hu, hz⟩ := hz
      exact ih u.1 u.2 (hmono t s hs u hu) z hz

theorem probOutput_eq_zero_of_bad {σ : Type} (K : QueryImpl spec (StateT σ ProbComp))
    (bad : σ → Prop)
    (hmono : ∀ (t : spec.Domain) (s : σ), bad s → ∀ z ∈ support ((K t).run s), bad z.2)
    (oa : OracleComp spec α) (s : σ) (hs : bad s) (p : α × σ) (hp : ¬ bad p.2) :
    Pr[= p | (simulateQ K oa).run s] = 0 := by
  rw [probOutput_eq_zero_iff]
  intro hmem
  exact hp (bad_of_mem_support_simulateQ K bad hmono oa s hs p hmem)

/-- **Kernel commutation until bad lifts to simulations.** -/
theorem probOutput_simulateQ_kernel_untilBad (K₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (K₂ : QueryImpl spec (StateT σ₂ ProbComp)) (Res : σ₂ → ProbComp σ₁) (Inv : σ₂ → Prop)
    (bad₁ : σ₁ → Prop) (bad₂ : σ₂ → Prop)
    (hbad : ∀ d, ∀ s ∈ support (Res d), (bad₁ s ↔ bad₂ d))
    (hmono₁ : ∀ (t : spec.Domain) (s : σ₁), bad₁ s → ∀ z ∈ support ((K₁ t).run s), bad₁ z.2)
    (hmono₂ : ∀ (t : spec.Domain) (d : σ₂), bad₂ d → ∀ z ∈ support ((K₂ t).run d), bad₂ z.2)
    (hstep : ∀ (t : spec.Domain) (d : σ₂), Inv d → ¬ bad₂ d → ∀ p, ¬ bad₁ p.2 →
      Pr[= p | Res d >>= fun s => (K₁ t).run s] = Pr[= p | thenRes Res ((K₂ t).run d)])
    (hinv : ∀ (t : spec.Domain) (d : σ₂), Inv d → ¬ bad₂ d →
      ∀ z ∈ support ((K₂ t).run d), ¬ bad₂ z.2 → Inv z.2)
    (oa : OracleComp spec α) (d : σ₂) (hd : Inv d) (hdb : ¬ bad₂ d) (p : α × σ₁)
    (hp : ¬ bad₁ p.2) :
    Pr[= p | Res d >>= fun s => (simulateQ K₁ oa).run s] =
      Pr[= p | thenRes Res ((simulateQ K₂ oa).run d)] := by
  induction oa using OracleComp.inductionOn generalizing d with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, thenRes, pure_bind]
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      have hL : (Res d >>= fun s => (K₁ t).run s >>= fun u => (simulateQ K₁ (oa u.1)).run u.2) =
          (Res d >>= fun s => (K₁ t).run s) >>= fun u => (simulateQ K₁ (oa u.1)).run u.2 := by
        simp only [bind_assoc]
      rw [hL, probOutput_bind_eq_tsum]
      -- the first step commutes on good outcomes; bad outcomes contribute nothing
      have h1 : ∀ u, Pr[= u | Res d >>= fun s => (K₁ t).run s] *
          Pr[= p | (simulateQ K₁ (oa u.1)).run u.2] =
          Pr[= u | thenRes Res ((K₂ t).run d)] * Pr[= p | (simulateQ K₁ (oa u.1)).run u.2] := by
        intro u
        by_cases hu : bad₁ u.2
        · rw [probOutput_eq_zero_of_bad K₁ bad₁ hmono₁ _ _ hu p hp, mul_zero, mul_zero]
        · rw [hstep t d hd hdb u hu]
      rw [tsum_congr h1, ← probOutput_bind_eq_tsum, thenRes_bind_assoc, probOutput_bind_eq_tsum]
      have h2 : ∀ z : spec.Range t × σ₂,
          Pr[= z | (K₂ t).run d] *
            Pr[= p | Res z.2 >>= fun s => (simulateQ K₁ (oa z.1)).run s] =
          Pr[= z | (K₂ t).run d] * Pr[= p | thenRes Res ((simulateQ K₂ (oa z.1)).run z.2)] := by
        intro z
        by_cases hz : z ∈ support ((K₂ t).run d)
        · by_cases hzb : bad₂ z.2
          · -- both sides vanish: the first-game state is bad after `Res`, and stays bad
            have hl : Pr[= p | Res z.2 >>= fun s => (simulateQ K₁ (oa z.1)).run s] = 0 := by
              rw [probOutput_bind_eq_tsum]
              refine ENNReal.tsum_eq_zero.2 fun s => ?_
              by_cases hs : s ∈ support (Res z.2)
              · rw [probOutput_eq_zero_of_bad K₁ bad₁ hmono₁ _ _ ((hbad z.2 s hs).2 hzb) p hp,
                  mul_zero]
              · rw [(probOutput_eq_zero_iff _ _).2 hs, zero_mul]
            have hr : Pr[= p | thenRes Res ((simulateQ K₂ (oa z.1)).run z.2)] = 0 := by
              unfold thenRes
              rw [probOutput_bind_eq_tsum]
              refine ENNReal.tsum_eq_zero.2 fun z' => ?_
              by_cases hz' : z' ∈ support ((simulateQ K₂ (oa z.1)).run z.2)
              · have hz'b : bad₂ z'.2 :=
                  bad_of_mem_support_simulateQ K₂ bad₂ hmono₂ _ _ hzb z' hz'
                rw [probOutput_bind_eq_tsum]
                rw [ENNReal.tsum_eq_zero.2 fun s => ?_, mul_zero]
                by_cases hs : s ∈ support (Res z'.2)
                · rw [mul_eq_zero]
                  right
                  rw [probOutput_eq_zero_iff, support_pure, Set.mem_singleton_iff]
                  intro hps
                  exact hp (by rw [hps]; exact (hbad z'.2 s hs).2 hz'b)
                · rw [(probOutput_eq_zero_iff _ _).2 hs, zero_mul]
              · rw [(probOutput_eq_zero_iff _ _).2 hz', zero_mul]
            rw [hl, hr]
          · rw [ih z.1 z.2 (hinv t d hd hdb z hz hzb) hzb]
        · rw [(probOutput_eq_zero_iff _ _).2 hz, zero_mul, zero_mul]
      rw [tsum_congr h2, ← probOutput_bind_eq_tsum]
      simp only [thenRes, bind_assoc]

section events

variable (K₁ : QueryImpl spec (StateT σ₁ ProbComp)) (K₂ : QueryImpl spec (StateT σ₂ ProbComp))
  (Res : σ₂ → ProbComp σ₁) (Inv : σ₂ → Prop) (bad₁ : σ₁ → Prop) (bad₂ : σ₂ → Prop)
  [DecidablePred bad₁] [DecidablePred bad₂]
  (hbad : ∀ d, ∀ s ∈ support (Res d), (bad₁ s ↔ bad₂ d))
  (hmono₁ : ∀ (t : spec.Domain) (s : σ₁), bad₁ s → ∀ z ∈ support ((K₁ t).run s), bad₁ z.2)
  (hmono₂ : ∀ (t : spec.Domain) (d : σ₂), bad₂ d → ∀ z ∈ support ((K₂ t).run d), bad₂ z.2)
  (hstep : ∀ (t : spec.Domain) (d : σ₂), Inv d → ¬ bad₂ d → ∀ p, ¬ bad₁ p.2 →
    Pr[= p | Res d >>= fun s => (K₁ t).run s] = Pr[= p | thenRes Res ((K₂ t).run d)])
  (hinv : ∀ (t : spec.Domain) (d : σ₂), Inv d → ¬ bad₂ d →
    ∀ z ∈ support ((K₂ t).run d), ¬ bad₂ z.2 → Inv z.2)
  (oa : OracleComp spec α) (d : σ₂) (hd : Inv d) (hdb : ¬ bad₂ d)

include hbad hmono₁ hmono₂ hstep hinv hd hdb

/-- A good event (determined by the second game's state through `Res`) has the same
probability in both games. -/
theorem probEvent_simulateQ_kernel_untilBad
    (P : α × σ₁ → Prop) (P' : α × σ₂ → Prop) [DecidablePred P] [DecidablePred P']
    (hP : ∀ (z : α × σ₂), z ∈ support ((simulateQ K₂ oa).run d) → ¬ bad₂ z.2 →
      ∀ s ∈ support (Res z.2), (P (z.1, s) ↔ P' z)) :
    Pr[fun p => P p ∧ ¬ bad₁ p.2 | Res d >>= fun s => (simulateQ K₁ oa).run s] =
      Pr[fun z => P' z ∧ ¬ bad₂ z.2 | (simulateQ K₂ oa).run d] := by
  have hpt : ∀ p, ¬ bad₁ p.2 → Pr[= p | Res d >>= fun s => (simulateQ K₁ oa).run s] =
      Pr[= p | thenRes Res ((simulateQ K₂ oa).run d)] :=
    probOutput_simulateQ_kernel_untilBad K₁ K₂ Res Inv bad₁ bad₂ hbad hmono₁ hmono₂ hstep hinv
      oa d hd hdb
  rw [probEvent_eq_tsum_ite]
  have hre : ∀ p, (if P p ∧ ¬ bad₁ p.2 then Pr[= p | Res d >>= fun s => (simulateQ K₁ oa).run s]
      else 0) = if P p ∧ ¬ bad₁ p.2 then Pr[= p | thenRes Res ((simulateQ K₂ oa).run d)]
      else 0 := by
    intro p
    split_ifs with h
    · exact hpt p h.2
    · rfl
  rw [tsum_congr hre, ← probEvent_eq_tsum_ite]
  unfold thenRes
  rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ support ((simulateQ K₂ oa).run d)
  · have hin : Pr[fun p => P p ∧ ¬ bad₁ p.2 |
        Res z.2 >>= fun s => (pure (z.1, s) : ProbComp (α × σ₁))] =
        if P' z ∧ ¬ bad₂ z.2 then 1 else 0 := by
      rw [probEvent_bind_eq_tsum]
      have : ∀ s, Pr[= s | Res z.2] *
          Pr[fun p => P p ∧ ¬ bad₁ p.2 | (pure (z.1, s) : ProbComp (α × σ₁))] =
          Pr[= s | Res z.2] * (if P' z ∧ ¬ bad₂ z.2 then 1 else 0) := by
        intro s
        by_cases hs : s ∈ support (Res z.2)
        · rw [probEvent_pure]
          congr 1
          by_cases hzb : bad₂ z.2
          · have : bad₁ s := (hbad z.2 s hs).2 hzb
            simp [this, hzb]
          · have : ¬ bad₁ s := fun h => hzb ((hbad z.2 s hs).1 h)
            simp only [this, hzb, not_false_eq_true, and_true]
            rw [if_congr (hP z hz hzb s hs) rfl rfl]
        · rw [(probOutput_eq_zero_iff _ _).2 hs, zero_mul, zero_mul]
      rw [tsum_congr this, ENNReal.tsum_mul_right,
        tsum_probOutput_eq_one' NeverFail.probFailure_eq_zero, one_mul]
    rw [hin]
    split_ifs <;> simp
  · rw [(probOutput_eq_zero_iff _ _).2 hz, zero_mul]
    split_ifs <;> simp

/-- The bad event has the same probability in both games. -/
theorem probEvent_bad_simulateQ_kernel :
    Pr[fun p => bad₁ p.2 | Res d >>= fun s => (simulateQ K₁ oa).run s] =
      Pr[fun z => bad₂ z.2 | (simulateQ K₂ oa).run d] := by
  have h := probEvent_simulateQ_kernel_untilBad K₁ K₂ Res Inv bad₁ bad₂ hbad hmono₁ hmono₂ hstep
    hinv oa d hd hdb (fun _ => True) (fun _ => True) (fun _ _ _ _ _ => Iff.rfl)
  simp only [true_and] at h
  have h1 := probEvent_compl (Res d >>= fun s => (simulateQ K₁ oa).run s) (fun p => bad₁ p.2)
  have h2 := probEvent_compl ((simulateQ K₂ oa).run d) (fun z => bad₂ z.2)
  rw [NeverFail.probFailure_eq_zero, tsub_zero] at h1 h2
  rw [h] at h1
  have hne : Pr[fun z => ¬ bad₂ z.2 | (simulateQ K₂ oa).run d] ≠ ⊤ := probEvent_ne_top
  have h1' : Pr[fun p => bad₁ p.2 | Res d >>= fun s => (simulateQ K₁ oa).run s] =
      1 - Pr[fun z => ¬ bad₂ z.2 | (simulateQ K₂ oa).run d] :=
    (ENNReal.eq_sub_of_add_eq hne h1)
  have h2' : Pr[fun z => bad₂ z.2 | (simulateQ K₂ oa).run d] =
      1 - Pr[fun z => ¬ bad₂ z.2 | (simulateQ K₂ oa).run d] :=
    (ENNReal.eq_sub_of_add_eq hne h2)
  rw [h1', h2']

/-- **An event of the first game is at most its good part in the second game plus the
probability of bad there.** -/
theorem probEvent_le_kernel_untilBad
    (P : α × σ₁ → Prop) (P' : α × σ₂ → Prop) [DecidablePred P] [DecidablePred P']
    (hP : ∀ (z : α × σ₂), z ∈ support ((simulateQ K₂ oa).run d) → ¬ bad₂ z.2 →
      ∀ s ∈ support (Res z.2), (P (z.1, s) ↔ P' z)) :
    Pr[P | Res d >>= fun s => (simulateQ K₁ oa).run s] ≤
      Pr[fun z => P' z ∧ ¬ bad₂ z.2 | (simulateQ K₂ oa).run d] +
        Pr[fun z => bad₂ z.2 | (simulateQ K₂ oa).run d] := by
  rw [← probEvent_simulateQ_kernel_untilBad K₁ K₂ Res Inv bad₁ bad₂ hbad hmono₁ hmono₂ hstep hinv
    oa d hd hdb P P' hP, ← probEvent_bad_simulateQ_kernel K₁ K₂ Res Inv bad₁ bad₂ hbad hmono₁
    hmono₂ hstep hinv oa d hd hdb]
  refine le_trans (probEvent_mono'' fun p hp => ?_) (probEvent_or_le _ _ _)
  by_cases h : bad₁ p.2
  · exact Or.inr h
  · exact Or.inl ⟨hp, h⟩

/-- The same bound in the other direction: an event of the second game is at most its good part
in the first game plus the probability of bad there. -/
theorem probEvent_le_kernel_untilBad'
    (P : α × σ₁ → Prop) (P' : α × σ₂ → Prop) [DecidablePred P] [DecidablePred P']
    (hP : ∀ (z : α × σ₂), z ∈ support ((simulateQ K₂ oa).run d) → ¬ bad₂ z.2 →
      ∀ s ∈ support (Res z.2), (P (z.1, s) ↔ P' z)) :
    Pr[P' | (simulateQ K₂ oa).run d] ≤
      Pr[fun p => P p ∧ ¬ bad₁ p.2 | Res d >>= fun s => (simulateQ K₁ oa).run s] +
        Pr[fun p => bad₁ p.2 | Res d >>= fun s => (simulateQ K₁ oa).run s] := by
  rw [probEvent_simulateQ_kernel_untilBad K₁ K₂ Res Inv bad₁ bad₂ hbad hmono₁ hmono₂ hstep hinv
    oa d hd hdb P P' hP, probEvent_bad_simulateQ_kernel K₁ K₂ Res Inv bad₁ bad₂ hbad hmono₁
    hmono₂ hstep hinv oa d hd hdb]
  refine le_trans (probEvent_mono'' fun p hp => ?_) (probEvent_or_le _ _ _)
  by_cases h : bad₂ p.2
  · exact Or.inr h
  · exact Or.inl ⟨hp, h⟩

end events

/-- A deterministic kernel. -/
theorem thenRes_pure (π : σ₂ → σ₁) (x : ProbComp (α × σ₂)) :
    thenRes (fun d => pure (π d)) x = (fun z => (z.1, π z.2)) <$> x := by
  simp only [thenRes, pure_bind, map_eq_bind_pure_comp, Function.comp_def]

end SphincsG.Proof.ITSR.Union
