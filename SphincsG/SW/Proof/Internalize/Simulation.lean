import SphincsG.SW.Proof.Internalize.Bridge
import SphincsG.SW.Proof.Internalize.Device
import SphincsG.HW.Proof.PrfIdeal

/-!
# The internalized forger simulates the games of `scheme`

The two game equalities behind the main theorem for `scheme` (`Proof/Main.lean`). A program
of the world with the argument's oracle is first interpreted in the scheme's world by `roInImpl`
(`Proof/Internalize/Bridge.lean`), which carries the argument's table as explicit state. Then:

* **the forgery game** (`forgeExperiment_internalize`, `forgeAdvantage_internalize`): the
  interpreted forgery game of `scheme` with the forger `A` *is* the forgery game of the
  pure-verifier scheme with the verdict argument against the internalized forger `internalize A`
  (`Proof/Internalize/Device.lean`), as programs of the scheme's world;
* **the instrumented game** of the soundness adversaries (`snd_sim_step`): the same statement
  for the game in which the second move records the first accepted statement outside the
  language. The recorded break of the pure-verifier game is the recorded break of the game of
  `scheme` with the accepting verdict attached (`withVerdict`).

Both are proved query by query (`forge_step`, `snd_sim_step`) and lifted to whole runs by state
projection (`map_run_simulateQ_eq_of_query_map_eq`), after composing the two layers of each side
into one handler (`simulateQ_run_simulateQ`, `run_run_eq_map_flattenStateT`). The only query
that needs an argument is the second hardware move: interpreted in the scheme's world, the
second move of `scheme` evaluates the verifier's verdict on the argument's table
(`verdictRun`) and then behaves as the pure-verifier second move on a proof carrying that verdict
(`roInImpl_hwSign₁_run`), which is what `internalize A` submits.
-/

open OracleComp OracleSpec SLHDSA SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-! ### Interpreting lifted programs -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A scheme-world program embedded in a larger world, simulated by a handler that passes the
scheme's queries through, is the program itself; the handler's state is untouched. -/
theorem liftTarget_add_embed_run {κ' : Type} {X : OracleSpec κ'} {σ α : Type}
    (h : QueryImpl X (StateT σ (OracleComp (romSpec core)))) (x : OracleComp (romSpec core) α)
    (s : σ) :
    (simulateQ ((QueryImpl.id' (romSpec core)).liftTarget (StateT σ (OracleComp
      (romSpec core))) + h)
      (embed core X x)).run s = (fun y => (y, s)) <$> x := by
  rw [simulateQ_add_embed, simulateQ_liftTarget, simulateQ_id', liftM_run_StateT', liftM_self,
    map_eq_bind_pure_comp]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A scheme-world program run in the world with the argument's oracle is interpreted by
`roInImpl` as itself; the argument's table is untouched. -/
theorem roInImpl_embed_run {α : Type} (x : OracleComp (romSpec core) α)
    (a : aSpec.QueryCache) :
    (simulateQ (roInImpl core aSpec) (embed core aSpec x)).run a = (fun y => (y, a)) <$> x := by
  rw [roInImpl, QueryImpl.passthrough_add, simulateQ_add_embed,
    simulateQ_liftTarget, simulateQ_id', liftM_run_StateT', liftM_self, map_eq_bind_pure_comp]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A program over the argument's oracle alone is interpreted by `roInImpl` as its lazy
random-oracle simulation on the argument's table. -/
theorem roInImpl_liftComp_arg_run {α : Type} (v : OracleComp aSpec α) (a : aSpec.QueryCache) :
    (simulateQ (roInImpl core aSpec) (liftComp v (romSpec core + aSpec))).run a =
      liftComp ((simulateQ aSpec.randomOracle v).run a) (romSpec core) := by
  rw [roInImpl, QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_right]
  induction v using OracleComp.inductionOn generalizing a with
  | pure x => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, liftComp_bind]
      refine bind_congr fun p => ?_
      exact ih p.1 p.2

/-! ### The verdict argument -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The verdict argument accepts exactly the proofs carrying an encoded accepting verdict. -/
@[simp] theorem verdictArg_verify_enc [Nonempty Pf] (x : GrindStatement gp core) (π : Pf)
    (ok : Bool) : (verdictArg core Pf).verify x (π, encVerdict Pf ok) = ok := by
  cases ok <;> simp [verdictArg, encVerdict]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The verdict argument rejects the default proof. -/
@[simp] theorem verdictArg_verify_arbitrary [Nonempty Pf] (x : GrindStatement gp core) :
    (verdictArg core Pf).verify x (Classical.arbitrary (Pf × Bool)) = false := by
  simp [verdictArg, acceptBit]

/-! ### The second hardware move -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The second move of `scheme`, interpreted in the scheme's world**, is: evaluate the
verifier's verdict on the argument's table (`verdictRun`), then run the second move of the
pure-gate scheme with the verdict gate on the value carrying that verdict. Stated for an
arbitrary hit locator, so that it covers the scheme (`locateAt`) and the hybrid
(`locateFirst`). -/
theorem roInImpl_hwSign₁With_run [Nonempty Pf]
    (locate : GrindStatement gp core → OracleComp (romSpec core) (Option (Hit gp core)))
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
    (hst : HwStateSW gp core) (ctr : ℕ) (π : Pf) (a : aSpec.QueryCache) :
    (simulateQ (roInImpl core aSpec) (hwSign₁With core aSpec locate arg sk hst (ctr, π))).run a =
      liftComp (verdictRun core aSpec arg (SecretKeyCore.pk core sk) hst (ctr, π) a)
          (romSpec core) >>= fun v =>
        (fun r => (r, v.2)) <$>
          hwSign₁WithPure core locate (verdictArg core Pf) sk hst
            (ctr, (π, encVerdict Pf v.1)) := by
  unfold hwSign₁With verdictRun
  simp only [hwSign₁WithPure_eq_hwFinish]
  rcases hp : hst.pending with _ | ⟨msg, W⟩
  · simp
  · by_cases hL : ctr < gp.params.L
    · simp only [hL, ite_true, simulateQ_bind, StateT.run_bind, roInImpl_liftComp_arg_run,
        verdictArg_verify_enc]
      refine bind_congr fun v => ?_
      rcases v with ⟨_ | _, a'⟩
      · simp
      · simp only [ite_true, roInImpl_embed_run]
    · simp [hL]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The second move of `scheme` (hit located at the submitted counter), interpreted in the
scheme's world. -/
theorem roInImpl_hwSign₁_run [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
    (hst : HwStateSW gp core) (ctr : ℕ) (π : Pf) (a : aSpec.QueryCache) :
    (simulateQ (roInImpl core aSpec) (hwSign₁ core aSpec arg sk hst (ctr, π))).run a =
      liftComp (verdictRun core aSpec arg (SecretKeyCore.pk core sk) hst (ctr, π) a)
          (romSpec core) >>= fun v =>
        (fun r => (r, v.2)) <$>
          hwSign₁Pure core (verdictArg core Pf) sk hst (ctr, (π, encVerdict Pf v.1)) :=
  roInImpl_hwSign₁With_run core aSpec (locateAt core) arg sk hst ctr π a

/-! ### Fields of the two schemes -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
@[simp] lemma scheme_keygen (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) :
    (scheme core aSpec arg).keygen = embed core aSpec (keygen core) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
@[simp] lemma scheme_hwBoot (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    (scheme core aSpec arg).hwBoot sk = embed core aSpec (hwBoot core sk) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
@[simp] lemma scheme_verify (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (msg : List Byte) (σ : SignatureCore gp.params.toParams core) :
    (scheme core aSpec arg).verify pk msg σ = embed core aSpec (verify core pk msg σ) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma schemePure_keygen (arg : PureArg (OracleComp (romSpec core))
    (GrindStatement gp core) Pf) :
    (schemePure core arg).keygen = keygen core := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma schemePure_hwBoot (arg : PureArg (OracleComp (romSpec core))
    (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) : (schemePure core arg).hwBoot sk = hwBoot core sk := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma schemePure_verify (arg : PureArg (OracleComp (romSpec core))
    (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (msg : List Byte) (σ : SignatureCore gp.params.toParams core) :
    (schemePure core arg).verify pk msg σ = verify core pk msg σ := rfl

/-! ### The two forgery games as single simulations -/

/-- The oracle state of the forgery games: hardware state and predicted pairs. -/
abbrev HwQ (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core) (HwStateSW gp core)

/-- The handler of the forgery game of `scheme`: ambient queries passed through, hardware
queries answered by the scheme. -/
abbrev roHandler (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    QueryImpl ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwQ gp core) (OracleComp (romSpec core + aSpec))) :=
  (romSpec core + aSpec).passthrough + WSSHS.hwOracles (scheme core aSpec arg) sk

/-- The handler of the forgery game of the pure-verifier scheme with the verdict argument. -/
noncomputable abbrev vHandler (Pf : Type) [Nonempty Pf] (sk : SecretKeyCore core) :
    QueryImpl (internSpec gp core Pf) (StateT (HwQ gp core) (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + WSSHS.hwOracles (schemePure core (verdictArg core Pf)) sk

/-- The game state of `scheme` (oracle state and the argument's table) as a state of the
internalized forger inside the pure-verifier game: the forger's table and tracked hardware state,
and the game's oracle state. -/
def embedSt (s : HwQ gp core × aSpec.QueryCache) :
    (aSpec.QueryCache × HwStateSW gp core) × HwQ gp core :=
  ((s.2, s.1.1), s.1)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **One query.** A query of the forger, answered in the game of `scheme` and interpreted by
`roInImpl`, is the same query translated by `internImpl` and answered in the pure-verifier game. -/
theorem forge_step [Nonempty Pf] (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (s : HwQ gp core × aSpec.QueryCache) :
    Prod.map id (embedSt core aSpec) <$>
        ((composeStateT (roHandler core aSpec arg sk)
          (roInImpl core aSpec)).flattenStateT t).run s =
      ((composeStateT (internImpl core aSpec arg (SecretKeyCore.pk core sk))
        (vHandler core Pf sk)).flattenStateT t).run (embedSt core aSpec s) := by
  obtain ⟨⟨hst, Q⟩, a⟩ := s
  simp only [QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, embedSt]
  rcases t with (t | t) | ⟨⟩ | msg | ⟨ctr, π⟩
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', internImpl, StateT.run_lift]
    simp only [simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure,
      QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT',
      map_bind, bind_assoc, pure_bind, map_pure, Prod.map, embedSt, id_eq, liftM_self]
    rw [roInImpl_inl_run]
    simp only [bind_map_left]
    rfl
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', internImpl, StateT.run_mk]
    simp only [simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure,
      map_bind, map_pure, Prod.map, embedSt, id_eq, liftM_self]
    rw [roInImpl_inr_run, liftTarget_add_embed_run]
    simp only [bind_map_left]
    rfl
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, WSSHS.hwOracles, internImpl,
      StateT.run_mk, scheme, schemePure]
    simp only [StateT.run_bind, liftM_run_StateT', StateT.run_modify, StateT.run_pure, bind_assoc,
      pure_bind, simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, QueryImpl.add_apply_inr, WSSHS.hwOracles, map_bind,
      map_pure, roInImpl_embed_run, bind_map_left, Prod.map, embedSt, id_eq, liftM_self]
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, WSSHS.hwOracles, internImpl,
      StateT.run_mk, scheme, schemePure]
    simp only [StateT.run_bind, StateT.run_get, liftM_run_StateT',
      bind_assoc,
      pure_bind, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, QueryImpl.add_apply_inr, WSSHS.hwOracles, map_bind,
      roInImpl_embed_run, bind_map_left, liftM_self]
    refine bind_congr fun r => ?_
    rcases r with _ | ⟨W, hst'⟩ <;>
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure,
        map_pure, Prod.map, embedSt, id_eq]
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, WSSHS.hwOracles, internImpl,
      StateT.run_mk, scheme, schemePure]
    simp only [StateT.run_bind, StateT.run_get, liftM_run_StateT',
      bind_assoc,
      pure_bind, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, QueryImpl.add_apply_inr, WSSHS.hwOracles, map_bind,
      bind_map_left, liftM_self,
      roInImpl_hwSign₁_run, liftTarget_add_embed_run]
    refine bind_congr fun v => ?_
    refine bind_congr fun r => ?_
    rcases r with _ | ⟨p₃, pred, hst'⟩ <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure,
        map_pure, Prod.map, embedSt, id_eq]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The forgery game of `scheme`, interpreted in the scheme's world, is the forgery game of
the pure-verifier scheme with the verdict argument against the internalized forger.** -/
theorem forgeExperiment_internalize [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) :
    (simulateQ (roInImpl core aSpec) (WSSHS.forgeExperiment adv)).run' ∅ =
      WSSHS.forgeExperiment (scheme := schemePure core (verdictArg core Pf))
        (internalize core aSpec arg adv) := by
  unfold WSSHS.forgeExperiment WSSHS.runWithHwOracles internalize
  simp only [scheme_keygen, scheme_hwBoot, scheme_verify, schemePure_keygen, schemePure_hwBoot,
    schemePure_verify, simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind,
    StateT.run_pure, roInImpl_embed_run, map_bind, map_pure, bind_map_left]
  rw [keygen_bind]
  conv_rhs => rw [keygen_bind]
  refine bind_congr fun pksk => ?_
  refine bind_congr fun r₀ => ?_
  obtain ⟨bm, hst₀⟩ := r₀
  dsimp only
  have h := map_run_simulateQ_eq_of_query_map_eq _ _ (embedSt core aSpec)
    (forge_step core aSpec arg pksk.2) (adv.main (SecretKeyCore.pk core pksk.2) bm hst₀)
    ((hst₀, []), ∅)
  rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, simulateQ_map, StateT.run_map,
    simulateQ_run_simulateQ, run_run_eq_map_flattenStateT]
  have h' : (simulateQ (composeStateT (internImpl core aSpec arg (SecretKeyCore.pk core pksk.2))
      (vHandler core Pf pksk.2)).flattenStateT
      (adv.main (SecretKeyCore.pk core pksk.2) bm hst₀)).run ((∅, hst₀), hst₀, []) = _ := h.symm
  rw [h']
  simp only [Functor.map_map, bind_map_left, Prod.map, embedSt, id_eq]

/-- **The forgery advantage against `scheme`** under the runtime with the argument's oracle is
the forgery advantage of the internalized forger against the pure-verifier scheme with the
verdict argument, under the scheme's runtime from the same initial cache. -/
theorem forgeAdvantage_internalize [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg))
    (c : (hashSpec core).QueryCache) :
    WSSHS.forgeAdvantage (argRuntime core aSpec c) adv =
      WSSHS.forgeAdvantage (romRuntime core c) (scheme := schemePure core (verdictArg core Pf))
        (internalize core aSpec arg adv) := by
  unfold WSSHS.forgeAdvantage
  rw [argRuntime_evalDist_eq, forgeExperiment_internalize]

/-! ### The instrumented games of the two soundness adversaries -/

/-- Attach the accepting verdict to a recorded break. -/
noncomputable def withVerdict (Pf : Type) [Nonempty Pf] (xπ : GrindStatement gp core × Pf) :
    GrindStatement gp core × (Pf × Bool) :=
  (xπ.1, (xπ.2, encVerdict Pf true))

/-- The instrumented second move of `scheme` once the verifier's verdict `v` on `(ctr, π)` is
known: nothing happens unless a session is pending, the counter is below `L` and the verdict is
accepting, in which case the move continues with `sndFinish`. -/
def sndGate (sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (w : Option (GrindStatement gp core × Pf)) (ctr : ℕ) (π : Pf) (v : Bool) :
    OracleComp (romSpec core) (Option (Msg₃ gp core × HwStateSW gp core) × SndState gp core Pf) :=
  match hst.pending with
  | none => pure (none, (hst, w))
  | some (msg, W) =>
      if ctr < gp.params.L then
        if v then
          sndFinish core sk hst w msg ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π
        else pure (none, (hst, w))
      else pure (none, (hst, w))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The instrumented second move of `scheme`, interpreted in the scheme's world: evaluate the
verdict on the argument's table, then continue with `sndGate`. -/
theorem roInImpl_sndImpl_run (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (w : Option (GrindStatement gp core × Pf)) (ctr : ℕ) (π : Pf) (a : aSpec.QueryCache) :
    (simulateQ (roInImpl core aSpec)
        ((sndImpl core aSpec arg sk (.inr (.inr (ctr, π)))).run (hst, w))).run a =
      liftComp (verdictRun core aSpec arg (SecretKeyCore.pk core sk) hst (ctr, π) a)
          (romSpec core) >>= fun v =>
        (fun z => (z, v.2)) <$> sndGate core sk hst w ctr π v.1 := by
  unfold sndImpl verdictRun sndGate
  simp only [StateT.run_mk]
  rcases hp : hst.pending with _ | ⟨msg, W⟩
  · simp
  · by_cases hL : ctr < gp.params.L
    · simp only [hL, ite_true, simulateQ_bind, StateT.run_bind, roInImpl_liftComp_arg_run]
      refine bind_congr fun v => ?_
      rcases v with ⟨_ | _, a'⟩
      · simp
      · simp only [ite_true, roInImpl_embed_run]
        rfl
    · simp [hL]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The instrumented second move of the pure-verifier scheme with the verdict argument, on a
proof carrying the verdict `v`, is `sndGate` with the accepting verdict attached to the recorded
break. -/
theorem sndImplPure_verdict_run [Nonempty Pf] (sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (w : Option (GrindStatement gp core × Pf)) (ctr : ℕ) (π : Pf) (v : Bool) :
    (sndImplPure core (verdictArg core Pf) sk (.inr (.inr (ctr, (π, encVerdict Pf v))))).run
        (hst, w.map (withVerdict core Pf)) =
      Prod.map id (Prod.map id (Option.map (withVerdict core Pf))) <$>
        sndGate core sk hst w ctr π v := by
  unfold sndImplPure sndGate
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hp : hst.pending with _ | ⟨msg, W⟩
  · simp
  · by_cases hL : ctr < gp.params.L
    · rcases v with _ | _
      · simp only [hL, ite_true, verdictArg_verify_enc, hwSign₁Pure, hwSign₁WithPure_eq_hwFinish,
          hp,
          Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_lift, StateT.run_pure,
          pure_bind, map_pure, Prod.map, id_eq]
      · simp only [hL, ite_true, verdictArg_verify_enc, hwSign₁Pure, hwSign₁WithPure_eq_hwFinish,
          hp,
          sndFinish, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
        refine bind_congr fun inLang => ?_
        rcases inLang with _ | _ <;>
          simp only [Bool.false_eq_true, ite_false, ite_true, StateT.run_bind, StateT.run_lift,
            StateT.run_modify, bind_assoc, pure_bind] <;>
          refine bind_congr fun r => ?_ <;>
          rcases r with _ | ⟨p₃, pred, hst'⟩ <;>
          rcases w with _ | xπ <;>
          simp [withVerdict]
    · simp only [hL, ite_false, hwSign₁Pure, hwSign₁WithPure_eq_hwFinish, hp, StateT.run_bind,
        StateT.run_lift, StateT.run_pure, pure_bind, map_pure, Prod.map, id_eq]

/-- The handler of the instrumented game of `scheme` (the game of `soundnessAdvSW`). -/
abbrev roSndHandler (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    QueryImpl ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (SndState gp core Pf) (OracleComp (romSpec core + aSpec))) :=
  (romSpec core + aSpec).passthrough + sndImpl core aSpec arg sk

/-- The handler of the instrumented game of the pure-verifier scheme with the verdict argument
(the game of `soundnessAdvPure`). -/
noncomputable abbrev vSndHandler (Pf : Type) [Nonempty Pf] (sk : SecretKeyCore core) :
    QueryImpl (internSpec gp core Pf)
      (StateT (SndState gp core (Pf × Bool)) (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + sndImplPure core (verdictArg core Pf) sk

/-- The state of the instrumented game of `scheme` (hardware state, recorded break, and the
argument's table) as a state of the internalized forger inside the instrumented pure-verifier
game; the recorded break gets the accepting verdict attached. -/
noncomputable def embedSnd (Pf : Type) [Nonempty Pf]
    (s : SndState gp core Pf × aSpec.QueryCache) :
    (aSpec.QueryCache × HwStateSW gp core) × SndState gp core (Pf × Bool) :=
  ((s.2, s.1.1), (s.1.1, s.1.2.map (withVerdict core Pf)))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **One query of the instrumented games.** -/
theorem snd_sim_step [Nonempty Pf] (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (s : SndState gp core Pf × aSpec.QueryCache) :
    Prod.map id (embedSnd core aSpec Pf) <$>
        ((composeStateT (roSndHandler core aSpec arg sk)
          (roInImpl core aSpec)).flattenStateT t).run s =
      ((composeStateT (internImpl core aSpec arg (SecretKeyCore.pk core sk))
        (vSndHandler core Pf sk)).flattenStateT t).run (embedSnd core aSpec Pf s) := by
  obtain ⟨⟨hst, w⟩, a⟩ := s
  simp only [QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, embedSnd]
  rcases t with (t | t) | ⟨⟩ | msg | ⟨ctr, π⟩
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', internImpl, StateT.run_lift]
    simp only [simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure,
      QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT',
      map_bind, bind_assoc, pure_bind, map_pure, Prod.map, embedSnd, id_eq, liftM_self]
    rw [roInImpl_inl_run]
    simp only [bind_map_left]
    rfl
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', internImpl, StateT.run_mk]
    simp only [simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure,
      map_bind, map_pure, Prod.map, embedSnd, id_eq, liftM_self]
    rw [roInImpl_inr_run, liftTarget_add_embed_run]
    simp only [bind_map_left]
    rfl
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, sndImpl, internImpl,
      StateT.run_mk]
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify,
      StateT.run_pure, bind_assoc,
      pure_bind, simulateQ_bind, simulateQ_pure, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, QueryImpl.add_apply_inr, sndImplPure, map_bind,
      map_pure, roInImpl_embed_run, bind_map_left, Prod.map, embedSnd, id_eq]
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, sndImpl, internImpl,
      StateT.run_mk]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift,
      bind_assoc,
      pure_bind, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, QueryImpl.add_apply_inr, sndImplPure, map_bind,
      roInImpl_embed_run, bind_map_left]
    refine bind_congr fun r => ?_
    rcases r with _ | ⟨W, hst'⟩ <;>
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure,
        map_pure, Prod.map, embedSnd, id_eq]
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, internImpl, StateT.run_mk]
    simp only [StateT.run_bind,
      simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, QueryImpl.add_apply_inr, map_bind,
      bind_map_left,
      liftTarget_add_embed_run]
    rw [roInImpl_sndImpl_run]
    simp only [map_bind, Functor.map_map]
    refine bind_congr fun v => ?_
    rw [sndImplPure_verdict_run]
    simp only [bind_map_left, Prod.map, id_eq]
    obtain ⟨v, a'⟩ := v
    unfold sndGate
    rcases hp : hst.pending with _ | ⟨msg, W⟩
    · simp [embedSnd]
    · by_cases hL : ctr < gp.params.L
      · rcases v with _ | _
        · simp [hL, embedSnd]
        · simp only [hL, ite_true, sndFinish, map_bind, bind_assoc]
          refine bind_congr fun inLang => ?_
          refine bind_congr fun r => ?_
          rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp [embedSnd]
      · simp [hL, embedSnd]

end SphincsG.SW.Proof
