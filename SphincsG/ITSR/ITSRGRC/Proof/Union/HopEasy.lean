import SphincsG.ITSR.ITSRGRC.Proof.Union.HopBase

/-!
# The kernel commutation: the easy queries

Uniform sampling, hash queries other than `H_msg`, `H^grind` queries on an already queried
seed, and `Reset` queries: both games sample the same value and apply the same globally local
update, so `kernel_glocal` applies.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-- The per-query commutation with the target seeds fixed. -/
def StepT (T : Finset core.W) (t : (advSpec core).Domain) (d : HState core) : Prop :=
  ∀ p : (advSpec core).Range t × BState core,
    Pr{let x ← ResT T d >>= fun s => (KS core t).run s}[x = p] = Pr{let x ← thenRes (ResT T) ((KH core t).run d)}[x = p]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem toB_bad_of_sameFields {d d₁ : HState core} (h : SameFields d d₁) (T : Finset core.W) :
    (toB d₁ T).2.bad = d.bad := by rw [toB_bad, h.bad]

theorem stepT_unif (T : Finset core.W) (d : HState core) (hb : d.bad = false) (n : ℕ) :
    StepT T (.inl (.inl n)) d := by
  intro p
  refine kernel_glocal T d (unifSpec.query n : ProbComp (Fin (n + 1))) id (fun _ d => d)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩) _ _ (fun d₁ h => ?_) ?_ _
  · rw [KS_run_good core _ (by rw [toB_bad_of_sameFields h, hb])]
    simp [KS₀, StateT.run_lift]
  · rw [KH_run_good core _ hb]
    simp [KH₀, StateT.run_lift]

theorem stepT_thash (T : Finset core.W) (d : HState core) (hb : d.bad = false) (pk) (a) (xs) :
    StepT T (.inl (.inr (.inl (.thash pk a xs)))) d := by
  intro p
  set t : (hashSpec core).Domain := .inl (.thash pk a xs) with ht
  have hnot : NotHmsg core t := fun R M h => by simp [ht, hIdx] at h
  rcases hc : d.cache t with _ | u₀
  · refine kernel_glocal T d ($ᵗ (hashSpec core).Range t) id
      (fun u d => { d with cache := d.cache.cacheQuery t u }) (fun u => glocal_cache_other hnot u)
      _ _ (fun d₁ h => ?_) ?_ _
    · rw [KS_run_good core _ (by rw [toB_bad_of_sameFields h, hb])]
      show (liftL (roStep core t)).run (toB d₁ T) = _
      rw [liftL_run, roStep_run]
      have : (toB d₁ T).1.cache t = none := by
        show cacheS d₁ (.inl (.thash pk a xs)) = none
        rw [cacheS_thash, h.cache]; exact hc
      rw [this]
      simp only [map_bind, map_pure]
      refine bind_congr fun u => ?_
      rw [toB_cacheQuery_other d₁ hnot u T]
      rfl
    · rw [KH_run_good core _ hb]
      show (otherH core t).run d = _
      unfold otherH
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, liftM_run_StateT', StateT.run_set,
        StateT.run_pure, bind_assoc, liftM_self]
      rfl
  · refine kernel_glocal T d (pure () : ProbComp Unit) (fun _ => u₀) (fun _ d => d)
      (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩) _ _ (fun d₁ h => ?_) ?_ _
    · rw [KS_run_good core _ (by rw [toB_bad_of_sameFields h, hb])]
      show (liftL (roStep core t)).run (toB d₁ T) = _
      rw [liftL_run, roStep_run]
      have : (toB d₁ T).1.cache t = some u₀ := by
        show cacheS d₁ (.inl (.thash pk a xs)) = some u₀
        rw [cacheS_thash, h.cache]; exact hc
      rw [this]
      simp
    · rw [KH_run_good core _ hb]
      show (otherH core t).run d = _
      unfold otherH
      simp [StateT.run_bind, StateT.run_get, hc]

theorem stepT_reset (T : Finset core.W) (d : HState core) (hb : d.bad = false) :
    StepT T (.inr (.inl ())) d := by
  intro p
  refine kernel_glocal T d ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B) id
    (fun P d => { d with Prep := P }) (fun P => glocal_setPrep P) _ _ (fun d₁ h => ?_) ?_ _
  · rw [KS_run_good core _ (by rw [toB_bad_of_sameFields h, hb])]
    show (liftL (fReset core)).run (toB d₁ T) = _
    rw [liftL_run]
    unfold fReset
    simp only [StateT.run_bind,liftM_run_StateT', StateT.run_modify, StateT.run_pure,
      bind_assoc, pure_bind, liftM_self, map_bind, map_pure]
    rfl
  · rw [KH_run_good core _ hb]
    show (resetH core).run d = _
    unfold resetH
    simp only [StateT.run_bind,liftM_run_StateT', StateT.run_modify, StateT.run_pure,
      bind_assoc, pure_bind, liftM_self]
    rfl

theorem stepT_grind_mem (T : Finset core.W) (d : HState core) (hT : ∀ W ∈ T, W ∉ d.gseeds)
    (hb : d.bad = false) (W : core.W) (hW : W ∈ d.gseeds) (ctr : ℕ) :
    StepT T (.inl (.inr (.inr (W, ctr)))) d := by
  intro p
  have hWT : W ∉ T := fun h => hT W h hW
  set t : (hashSpec core).Domain := gIdx core W ctr with ht
  have hnot : NotHmsg core t := notHmsg_gIdx core W ctr
  have hKS : ∀ d₁, SameFields d d₁ →
      (KS core (.inl (.inr (.inr (W, ctr))))).run (toB d₁ T) = (liftL (roStep core t)).run (toB d₁ T) := by
    intro d₁ h
    rw [KS_run_good core _ (by rw [toB_bad_of_sameFields h, hb])]
    show (KS₀ core (.inl (.inr (.inr (W, ctr))))).run (toB d₁ T) = _
    simp only [KS₀, StateT.run_bind, StateT.run_get, pure_bind, toB_tseeds, hWT, ite_false, StateT.run_set]
    have : ((toB d₁ T).1, (⟨insert W (toB d₁ T).2.gseeds, T, (toB d₁ T).2.bad⟩ : Book core)) =
        toB d₁ T := by
      simp [toB, h.gseeds, Finset.insert_eq_of_mem hW]
    rw [this]
  have hKH : (KH core (.inl (.inr (.inr (W, ctr))))).run d = (otherH core t).run d := by
    rw [KH_run_good core _ hb]
    show (grindH core W ctr).run d = _
    unfold grindH
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hW, ite_true]
    rfl
  rcases hc : d.cache t with _ | u₀
  · refine kernel_glocal T d ($ᵗ (hashSpec core).Range t) id
      (fun u d => { d with cache := d.cache.cacheQuery t u }) (fun u => glocal_cache_other hnot u)
      _ _ (fun d₁ h => ?_) ?_ _
    · rw [hKS d₁ h, liftL_run, roStep_run]
      have : (toB d₁ T).1.cache t = none := by
        show cacheS d₁ (gIdx core W ctr) = none
        rw [cacheS_gIdx, h.cache]; exact hc
      rw [this]
      simp only [map_bind, map_pure]
      refine bind_congr fun u => ?_
      rw [toB_cacheQuery_other d₁ hnot u T]
      rfl
    · rw [hKH]
      unfold otherH
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, liftM_run_StateT', StateT.run_set,
        StateT.run_pure, bind_assoc, liftM_self]
      rfl
  · refine kernel_glocal T d (pure () : ProbComp Unit) (fun _ => u₀) (fun _ d => d)
      (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩) _ _ (fun d₁ h => ?_) ?_ _
    · rw [hKS d₁ h, liftL_run, roStep_run]
      have : (toB d₁ T).1.cache t = some u₀ := by
        show cacheS d₁ (gIdx core W ctr) = some u₀
        rw [cacheS_gIdx, h.cache]; exact hc
      rw [this]
      simp
    · rw [hKH]
      unfold otherH
      simp [StateT.run_bind, StateT.run_get, hc]

end SphincsG.ITSR.ITSRGRC.Proof.Union
