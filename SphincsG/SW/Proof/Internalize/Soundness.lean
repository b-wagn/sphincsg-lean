import SphincsG.SW.Proof.Internalize.Simulation
import SphincsG.SW.Proof.Internalize.Replay

/-!
# The soundness term: from the verdict argument to the argument's random oracle

The pure-verifier decomposition, applied to the verdict argument and the internalized forger,
bounds the forgery advantage by the soundness advantage of the pure-verifier soundness adversary
*against the verdict argument* (`Proof/Internalize/Device.lean`). That quantity is not an
assumption on the deployed argument system. This file bounds it by the soundness advantage of
`soundnessAdvSW` against the argument system in the random-oracle model
(`soundAdvantage_internalize_le`).

Both soundness experiments run the same instrumented game (`sndRun`,
`soundExperiment_internalize_eq`, `soundExperiment_roInImpl_eq`, from the simulation of
`Proof/Internalize/Simulation.lean`) and differ only in the final check:

* against the verdict argument, the recorded break wins if its statement is outside the language
  (its verdict bit is accepting by construction), and the default output wins never (the default
  proof is rejected);
* in the random-oracle model, the verifier is run again on the recorded statement and proof, with
  the final table of the argument's oracle.

The invariant `SndInv` says that the verifier's run on the recorded break is *answered by* the
current table with verdict "accept"
(`Proof/Internalize/Replay.lean`): it holds when the break is recorded
(the verifier has just accepted on that table) and is preserved because the table only grows. So
on every outcome of the game the second check accepts whenever the first does.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof

/-! ### Invariants along a simulation in an oracle world -/

/-- A state predicate preserved by every step of a handler (on the support of the step, where
oracle answers are arbitrary) holds along the simulation of any program. -/
theorem inv_of_mem_support_simulateQ {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {σ α : Type} (K : QueryImpl spec (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hstep : ∀ (t : spec.Domain) (s : σ), Inv s → ∀ z ∈ support ((K t).run s), Inv z.2)
    (oa : OracleComp spec α) (s : σ) (hs : Inv s) :
    ∀ z ∈ support ((simulateQ K oa).run s), Inv z.2 := by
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
      exact ih u.1 u.2 (hstep t s hs u hu) z hz

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-! ### A recorded break is answered by the argument's table -/

/-- The invariant of the instrumented game of `scheme`: the verifier's run on the recorded
break is answered by the current table of the argument's oracle, with verdict "accept". -/
def SndInv (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (s : SndState gp core Pf × aSpec.QueryCache) : Prop :=
  ∀ x π, s.1.2 = some (x, π) → Answers s.2 (arg.verify x π) true

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `sndFinish` keeps the recorded break or records the given statement and proof. -/
theorem sndFinish_record (sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (w : Option (GrindStatement gp core × Pf)) (msg : List Byte) (x : GrindStatement gp core)
    (π : Pf) :
    ∀ y ∈ support (sndFinish core sk hst w msg x π), y.2.2 = w ∨ y.2.2 = (w <|> some (x, π)) := by
  intro y hy
  unfold sndFinish at hy
  simp only [mem_support_bind_iff] at hy
  obtain ⟨inLang, -, r, -, hy⟩ := hy
  rcases r with _ | ⟨p₃, pred, hst'⟩ <;> rcases inLang with _ | _ <;>
    simp only [support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;> simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The invariant is preserved by every query** of the instrumented game of `scheme`
(interpreted in the scheme's world). -/
theorem sndInv_step (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (s : SndState gp core Pf × aSpec.QueryCache) (hs : SndInv core aSpec arg s) :
    ∀ z ∈ support (((composeStateT (roSndHandler core aSpec arg sk)
        (roInImpl core aSpec)).flattenStateT t).run s), SndInv core aSpec arg z.2 := by
  obtain ⟨⟨hst, w⟩, a⟩ := s
  intro z hz
  simp only [QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run] at hz
  rcases t with (t | t) | ⟨⟩ | msg | ⟨ctr, π⟩
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', simulateQ_bind, simulateQ_pure, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure,
      map_bind, map_pure, liftM_self] at hz
    rw [roInImpl_inl_run] at hz
    simp only [bind_map_left, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', simulateQ_bind, simulateQ_pure, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure,
      map_bind, map_pure, liftM_self] at hz
    rw [roInImpl_inr_run] at hz
    simp only [mem_support_bind_iff, mem_support_liftComp_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    intro x π hw
    exact (hs x π hw).mono (randomOracle_replay.mem_support_randomOracle_run_generic hp).2
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, sndImpl, StateT.run_mk,
      simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, roInImpl_embed_run,
      bind_map_left, map_bind, map_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact hs
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, sndImpl, StateT.run_mk,
      simulateQ_bind, StateT.run_bind, roInImpl_embed_run,
      bind_map_left, map_bind, mem_support_bind_iff] at hz
    obtain ⟨r, -, hz⟩ := hz
    rcases r with _ | ⟨W, hst'⟩ <;>
      simp only [simulateQ_pure, StateT.run_pure, map_pure, support_pure,
        Set.mem_singleton_iff] at hz <;> subst hz <;> exact hs
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr] at hz
    rw [roInImpl_sndImpl_run] at hz
    simp only [map_bind, Functor.map_map, mem_support_bind_iff, support_map, Set.mem_image,
      mem_support_liftComp_iff] at hz
    obtain ⟨v, hv, y, hy, rfl⟩ := hz
    unfold verdictRun at hv
    unfold sndGate at hy
    rcases hp : hst.pending with _ | ⟨msg, W⟩
    · rw [hp] at hv hy
      simp only [support_pure, Set.mem_singleton_iff] at hv hy
      subst hv hy
      exact hs
    · rw [hp] at hv hy
      by_cases hL : ctr < gp.params.L
      · simp only [hL, ite_true] at hv hy
        have hle := le_of_mem_support_randomOracle_run _ _ v hv
        have hans := answers_of_mem_support hv
        rcases hv1 : v.1 with _ | _
        · simp only [hv1, Bool.false_eq_true, ite_false, support_pure,
            Set.mem_singleton_iff] at hy
          subst hy
          intro x π' hw
          exact (hs x π' hw).mono hle
        · simp only [hv1, ite_true] at hy
          intro x π' hw
          rcases sndFinish_record core sk hst w msg _ π y hy with h | h
          · exact (hs x π' (h ▸ hw)).mono hle
          · rcases w with _ | xπ
            · have h' : some (x, π') = some (_, π) := hw.symm.trans h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
              rw [hv1] at hans
              exact hans
            · have h' : y.2.2 = some xπ := by simpa using h
              exact (hs x π' (h'.symm.trans hw)).mono hle
      · simp only [hL, ite_false, support_pure, Set.mem_singleton_iff] at hv hy
        subst hv hy
        exact hs

/-! ### The soundness experiment in the scheme's world -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The soundness experiment of an argument system in the random-oracle model, interpreted in
the scheme's world: run the adversary (carrying the argument's table), run the verifier on the
final table, and decide membership. -/
theorem roInImpl_soundExperiment (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (S : arg.SoundnessAdversary) :
    (simulateQ (roInImpl core aSpec) (arg.soundExperiment (grindLang core) S)).run' ∅ = (do
      let z ← (simulateQ (roInImpl core aSpec) S.main).run ∅
      let v ← liftComp ((simulateQ aSpec.randomOracle (arg.verify z.1.1 z.1.2)).run z.2)
        (romSpec core)
      let inLang ← grindLang core z.1.1
      pure (v.1 && !inLang)) := by
  unfold NIArg.soundExperiment
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    map_bind, map_pure, roInImpl_liftComp_arg_run]
  refine bind_congr fun z => ?_
  refine bind_congr fun v => ?_
  rw [roInImpl, QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_left,
    simulateQ_liftTarget, simulateQ_id', liftM_run_StateT', liftM_self]
  simp only [bind_assoc, pure_bind]

/-! ### Comparing the two soundness experiments -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Monotonicity of a boolean statistic over a common prefix, under the lazy random oracle: it
suffices to compare the continuations on the support of the prefix, from every cache. -/
theorem probOutput_true_rom_bind_mono {γ : Type} (P : OracleComp (romSpec core) γ)
    (f g : γ → OracleComp (romSpec core) Bool)
    (h : ∀ y ∈ support P, ∀ c' : (hashSpec core).QueryCache,
      Pr{let x ← (simulateQ (hashSpec core).romImpl (f y)).run' c'}[x = true] ≤
        Pr{let x ← (simulateQ (hashSpec core).romImpl (g y)).run' c'}[x = true])
    (c : (hashSpec core).QueryCache) :
    Pr{let x ← (simulateQ (hashSpec core).romImpl (P >>= f)).run' c}[x = true] ≤
      Pr{let x ← (simulateQ (hashSpec core).romImpl (P >>= g)).run' c}[x = true] := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [OracleComp.prEvent_bind_eq_tsum_prEvent, OracleComp.prEvent_bind_eq_tsum_prEvent]
  refine tsum_le_tsum fun p => ?_
  by_cases hp : p ∈ support ((simulateQ (hashSpec core).romImpl P).run c)
  · have hy : p.1 ∈ support P := by
      refine support_simulateQ_run'_subset (hashSpec core).romImpl P c ?_
      rw [StateT.run'_eq, support_map]
      exact ⟨p, hp, rfl⟩
    have := h p.1 hy p.2
    simp only [StateT.run'_eq] at this
    gcongr
  · rw [prEvent_eq_zero_of_not_mem_support _ hp, zero_mul, zero_mul]

/-! ### The two soundness experiments over the same run -/

/-- The instrumented game of `scheme` with the forger `adv`, interpreted in the scheme's world,
from the initial hardware state `hst₀`, with nothing recorded and the empty table. -/
def sndRun (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (sk : SecretKeyCore core)
    (bm : HwState gp core) (hst₀ : HwStateSW gp core) :
    OracleComp (romSpec core)
      ((List Byte × SignatureCore gp.params.toParams core) ×
        (SndState gp core Pf × aSpec.QueryCache)) :=
  (simulateQ (composeStateT (roSndHandler core aSpec arg sk) (roInImpl core aSpec)).flattenStateT
    (adv.main (SecretKeyCore.pk core sk) bm hst₀)).run ((hst₀, none), ∅)

/-- The fallback output of a soundness adversary that recorded nothing. -/
noncomputable def sndFallback (Pf : Type) [Nonempty Pf] (pk : PublicKeyCore core)
    (hst₀ : HwStateSW gp core) : GrindStatement gp core × Pf :=
  (⟨Classical.arbitrary core.W, [], pk, insts hst₀.prep, 0⟩, Classical.arbitrary Pf)

/-- The end of the pure-verifier soundness experiment after the run: check the recorded break
(with the accepting verdict attached) against the verdict argument and the language. -/
noncomputable def sndEndV [Nonempty Pf] (pk : PublicKeyCore core) (hst₀ : HwStateSW gp core)
    (z : (List Byte × SignatureCore gp.params.toParams core) ×
      (SndState gp core Pf × aSpec.QueryCache)) : OracleComp (romSpec core) Bool := do
  let inLang ← grindLang core
    ((z.2.1.2.map (withVerdict core Pf)).getD (sndFallback core (Pf × Bool) pk hst₀)).1
  pure ((verdictArg core Pf).verify
    ((z.2.1.2.map (withVerdict core Pf)).getD (sndFallback core (Pf × Bool) pk hst₀)).1
    ((z.2.1.2.map (withVerdict core Pf)).getD (sndFallback core (Pf × Bool) pk hst₀)).2 &&
      !inLang)

/-- The end of the soundness experiment in the random-oracle model after the run: run the
verifier on the recorded break with the final table, and check the language. -/
noncomputable def sndEndRO [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) (pk : PublicKeyCore core)
    (hst₀ : HwStateSW gp core)
    (z : (List Byte × SignatureCore gp.params.toParams core) ×
      (SndState gp core Pf × aSpec.QueryCache)) : OracleComp (romSpec core) Bool := do
  let v ← liftComp ((simulateQ aSpec.randomOracle
    (arg.verify (z.2.1.2.getD (sndFallback core Pf pk hst₀)).1
      (z.2.1.2.getD (sndFallback core Pf pk hst₀)).2)).run z.2.2) (romSpec core)
  let inLang ← grindLang core (z.2.1.2.getD (sndFallback core Pf pk hst₀)).1
  pure (v.1 && !inLang)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The pure-verifier soundness experiment with the internalized forger, over `sndRun`. -/
theorem soundExperiment_internalize_eq [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    (verdictArg core Pf).soundExperiment (grindLang core)
        (soundnessAdvPure core (verdictArg core Pf) (internalize core aSpec arg adv)) =
      keygen core >>= fun pksk => hwBoot core pksk.2 >>= fun r₀ =>
        sndRun core aSpec arg adv pksk.2 r₀.1 r₀.2 >>=
          sndEndV core aSpec (SecretKeyCore.pk core pksk.2) r₀.2 := by
  unfold PureArg.soundExperiment soundnessAdvPure internalize sndRun sndEndV
  simp only [bind_assoc, pure_bind]
  rw [keygen_bind]
  refine bind_congr fun pksk => ?_
  refine bind_congr fun r₀ => ?_
  obtain ⟨bm, hst₀⟩ := r₀
  dsimp only
  have h := map_run_simulateQ_eq_of_query_map_eq _ _ (embedSnd core aSpec Pf)
    (snd_sim_step core aSpec arg pksk.2) (adv.main (SecretKeyCore.pk core pksk.2) bm hst₀)
    ((hst₀, none), ∅)
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, simulateQ_run_simulateQ,
    run_run_eq_map_flattenStateT]
  have h' : (simulateQ (composeStateT (internImpl core aSpec arg (SecretKeyCore.pk core pksk.2))
      (vSndHandler core Pf pksk.2)).flattenStateT
      (adv.main (SecretKeyCore.pk core pksk.2) bm hst₀)).run ((∅, hst₀), hst₀, none) = _ := h.symm
  rw [h']
  simp only [Functor.map_map, bind_map_left, Prod.map, embedSnd, id_eq]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The soundness experiment of `soundnessAdvSW`, interpreted in the scheme's world, over
`sndRun`. -/
theorem soundExperiment_roInImpl_eq [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    (simulateQ (roInImpl core aSpec)
        (arg.soundExperiment (grindLang core) (soundnessAdvSW core aSpec arg adv))).run' ∅ =
      keygen core >>= fun pksk => hwBoot core pksk.2 >>= fun r₀ =>
        sndRun core aSpec arg adv pksk.2 r₀.1 r₀.2 >>=
          sndEndRO core aSpec arg (SecretKeyCore.pk core pksk.2) r₀.2 := by
  rw [roInImpl_soundExperiment]
  unfold soundnessAdvSW sndRun sndEndRO
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    roInImpl_embed_run, bind_map_left, bind_assoc, pure_bind]
  rw [keygen_bind]
  refine bind_congr fun pksk => ?_
  refine bind_congr fun r₀ => ?_
  obtain ⟨bm, hst₀⟩ := r₀
  dsimp only
  rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT]
  simp only [bind_map_left]
  rfl

open MeasureTheory in
/-- **The soundness term transfers.** The soundness advantage of the pure-verifier soundness
adversary against the verdict argument (run with the internalized forger) is at most the
soundness advantage of `soundnessAdvSW` against the argument system in the random-oracle model:
whenever the former has recorded a break, the latter has recorded the same statement with a proof
that the verifier still accepts on the final table of the argument's oracle. -/
theorem soundAdvantage_internalize_le [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg))
    (c : (hashSpec core).QueryCache) :
    (verdictArg core Pf).soundAdvantage (grindLang core) (romRuntime core c)
        (soundnessAdvPure core (verdictArg core Pf) (internalize core aSpec arg adv)) ≤
      arg.soundAdvantage (grindLang core) (argRuntime core aSpec c)
        (soundnessAdvSW core aSpec arg adv) := by
  unfold PureArg.soundAdvantage NIArg.soundAdvantage
  rw [argRuntime_evalDist_eq, soundExperiment_roInImpl_eq, soundExperiment_internalize_eq]
  unfold romRuntime
  simp only [ProbCompRuntime.rom_evalDist]
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton]
  refine probOutput_true_rom_bind_mono core _ _ _ (fun pksk _ c₁ => ?_) c
  refine probOutput_true_rom_bind_mono core _ _ _ (fun r₀ _ c₂ => ?_) c₁
  refine probOutput_true_rom_bind_mono core _ _ _ (fun z hz c₃ => ?_) c₂
  have hinv : SndInv core aSpec arg z.2 :=
    inv_of_mem_support_simulateQ _ (SndInv core aSpec arg) (sndInv_step core aSpec arg pksk.2) _
      ((r₀.2, none), ∅) (fun x π h => by cases h) z hz
  obtain ⟨out, ⟨hst, w⟩, a⟩ := z
  rcases w with _ | ⟨x, π⟩
  · -- nothing recorded: the default proof is rejected by the verdict argument
    refine le_of_eq_of_le ?_ zero_le
    refine (prEvent_eq_zero_iff _ _).2 fun b hmem hb => ?_
    subst hb
    have := support_simulateQ_run'_subset _ _ _ hmem
    simp [sndEndV, sndFallback] at this
  · -- a recorded break: the verifier still accepts on the final table
    have hans := hinv x π rfl
    unfold Answers at hans
    refine le_of_eq ?_
    simp [sndEndV, sndEndRO, withVerdict, hans]

end SphincsG.SW.Proof
