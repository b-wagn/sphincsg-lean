import SphincsG.HW.Proof.PrfHop

/-!
# The PRF hop, ideal world: B₁'s ideal world is the joint game's forge marginal

In the ideal PRF world the function oracle is a lazily sampled table `f`. Composing B₁'s hash
simulation with the ideal handler and flattening gives one handler `Hideal` on the pair of
caches `(hash cache, seed table)`. On the scheme's oracles it acts as the ROM handler `Hrom` with
the seed table carried along; on the function oracle it is the lazy table. The joint game keeps
the seed table inside its handler state, so the two worlds are related by the projection
`(s, c) ↦ ((s.hst, s.Q), (c, s.f))`, exactly as for `B₂` and `B₃`.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.Proof

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The ideal function-oracle handler of the PRF game. -/
noncomputable abbrev prfIdeal :
    QueryImpl (PRFScheme.PRFOracleSpec (core.Opt × List Byte) core.W)
      (StateT (SeedTable core) ProbComp) :=
  PRFScheme.prfIdealQueryImpl (D := core.Opt × List Byte) (R := core.W)

/-- B₁'s ideal-world handler on the pair of caches. -/
noncomputable abbrev Hideal :
    QueryImpl (romSpec core + prfSpec core)
      (StateT ((hashSpec core).QueryCache × SeedTable core) ProbComp) :=
  QueryImpl.flattenStateT (composeStateT (prfSimImpl core) (prfIdeal core))

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- On the scheme's oracles, `Hideal` is `Hrom` with the seed table untouched. -/
theorem Hideal_inl (t : (romSpec core).Domain) (c : (hashSpec core).QueryCache)
    (f : SeedTable core) :
    (Hideal core (.inl t)).run (c, f) =
      (fun p => (p.1, (p.2, f))) <$> (Hrom core t).run c := by
  rcases t with n | h
  · simp only [Hideal, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, prfSimImpl,
      StateT.run_lift, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, prfIdeal,
      PRFScheme.prfIdealQueryImpl, OracleSpec.romImpl, QueryImpl.add_apply_inl, unifFwdImpl,
      QueryImpl.liftTarget_apply,liftM_run_StateT', monadLift_self,
      StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, map_bind, map_pure]
    rfl
  · simp only [Hideal, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, prfSimImpl,
      prfIdeal]
    rw [PRFScheme.simulateQ_prfIdealQueryImpl_liftComp]
    simp

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- On the function oracle, `Hideal` is the lazy seed table, the hash cache untouched. -/
theorem Hideal_inr (d : core.Opt × List Byte) (c : (hashSpec core).QueryCache)
    (f : SeedTable core) :
    (Hideal core (.inr d)).run (c, f) =
      (fun p => (p.1, (c, p.2))) <$> (((core.Opt × List Byte) →ₒ core.W).randomOracle d).run f := by
  simp only [Hideal, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, prfSimImpl,
    StateT.run_lift, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, prfIdeal,
    PRFScheme.prfIdealQueryImpl_apply_inr, StateT.run_bind, StateT.run_pure,map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  rfl


/-! ### The seed table as an explicit state in the scheme's world -/

/-- Forward a scheme query, the seed table untouched. -/
def tableAmb : QueryImpl (romSpec core) (StateT (SeedTable core) (OracleComp (romSpec core))) :=
  fun t => StateT.lift (liftM ((romSpec core).query t))

/-- Answer a function query from the lazily sampled seed table. -/
def tableOracle :
    QueryImpl (prfSpec core) (StateT (SeedTable core) (OracleComp (romSpec core))) :=
  fun d => StateT.mk fun f =>
    (liftM ((((core.Opt × List Byte) →ₒ core.W).randomOracle d).run f) :
      OracleComp (romSpec core) (core.W × SeedTable core))

/-- The ideal function oracle as an explicit state in the scheme's world. -/
def tableImpl :
    QueryImpl (prfWorldSpec core) (StateT (SeedTable core) (OracleComp (romSpec core))) :=
  HAdd.hAdd (tableAmb core) (tableOracle core)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
@[simp] lemma tableImpl_inl (t : (romSpec core).Domain) :
    tableImpl core (.inl t) = tableAmb core t := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma tableAmb_run (t : (romSpec core).Domain) (f : SeedTable core) :
    (tableAmb core t).run f =
      (liftM ((romSpec core).query t) : OracleComp (romSpec core) _) >>= fun a => pure (a, f) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
@[simp] lemma tableImpl_inr (d : core.Opt × List Byte) :
    tableImpl core (.inr d) = tableOracle core d := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Forwarding leaves the table untouched. -/
@[simp] theorem simulateQ_tableAmb_run {α : Type} (x : OracleComp (romSpec core) α)
    (f : SeedTable core) :
    (simulateQ (tableAmb core) x).run f = (fun a => (a, f)) <$> x := by
  induction x using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, tableAmb, StateT.run_lift, bind_assoc, pure_bind, map_bind]
      exact bind_congr fun x => ih x

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
/-- A scheme program embedded in the PRF world runs unchanged, the table untouched. -/
@[simp] theorem simulateQ_tableImpl_embed (α : Type) (x : OracleComp (romSpec core) α) :
    simulateQ (tableImpl core) (embed core (prfSpec core) x) = simulateQ (tableAmb core) x := by
  rw [tableImpl, simulateQ_add_embed]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- **The ideal world of B₁ is the ROM run of the game with the table as explicit state.** -/
theorem Hideal_run_eq {α : Type} (x : OracleComp (prfWorldSpec core) α)
    (c : (hashSpec core).QueryCache) (f : SeedTable core) :
    (simulateQ (Hideal core) x).run (c, f) =
      (fun p : (α × SeedTable core) × (hashSpec core).QueryCache => (p.1.1, (p.2, p.1.2))) <$>
        (simulateQ (Hrom core) ((simulateQ (tableImpl core) x).run f)).run c := by
  induction x using OracleComp.inductionOn generalizing c f with
  | pure a => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      rcases t with t | d
      · rw [Hideal_inl]
        simp only [tableImpl_inl, tableAmb, StateT.run_lift, bind_assoc, pure_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure,
          StateT.run_bind, StateT.run_pure, bind_map_left]
        exact bind_congr fun p => ih p.1 p.2 f
      · rw [Hideal_inr]
        simp only [tableImpl_inr, tableOracle, StateT.run_mk, bind_map_left]
        rw [OracleSpec.simulateQ_romImpl_liftM_run]
        simp only [bind_map_left]
        exact bind_congr fun p => ih p.1 c p.2

/-- The PRF world game with the seed table as explicit state, in the scheme's world. -/
noncomputable def midGame (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    OracleComp (romSpec core) Bool :=
  (simulateQ (tableImpl core) (prfWorldGame core adv)).run' ∅

/-- **I1.** B₁'s ideal world is the ROM run of `midGame`. -/
theorem ideal_eq_mid (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    PRFScheme.prfIdealExperiment (prfReduction core adv) =
      (simulateQ (Hrom core) (midGame core adv)).run' ∅ := by
  unfold PRFScheme.prfIdealExperiment prfReduction midGame
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map]
  rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, Hideal_run_eq]
  simp only [Functor.map_map]


/-! ### `midGame` is the forge marginal of the joint game -/

/-- Projection of the joint state onto the forgery game's oracle state paired with the table. -/
def projP (s : JState gp core) :
    (HwState gp core × List (List Byte × SignatureCore gp.params.toParams core)) ×
      SeedTable core :=
  ((s.hst, s.Q), s.f)

/-- The forgery game's handler in the PRF world (projections stated by `rfl`, since the generic
`QueryImpl.add_apply_*` lemmas do not fire on this handler). -/
abbrev prfHwHandler (sk : SecretKeyCore core) :
    QueryImpl (prfWorldSpec core + hwSpec' core)
      (StateT (WSHS.HwOracleState (List Byte) (HwState gp core) (SignatureCore gp.params.toParams core))
        (OracleComp (prfWorldSpec core))) :=
  (prfWorldSpec core).passthrough + WSHS.hwOracles (schemeOracleSeed core) sk

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma prfHwHandler_inl_run (sk : SecretKeyCore core) (t : (prfWorldSpec core).Domain)
    (st : WSHS.HwOracleState (List Byte) (HwState gp core) (SignatureCore gp.params.toParams core)) :
    (prfHwHandler core sk (.inl t)).run st =
      (liftM ((prfWorldSpec core).query t) : OracleComp (prfWorldSpec core) _) >>=
        fun a => pure (a, st) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma prfHwHandler_inr (sk : SecretKeyCore core) (t : (hwSpec' core).Domain) :
    prfHwHandler core sk (.inr t) = WSHS.hwOracles (schemeOracleSeed core) sk t := rfl

/-- The composed, flattened handler: the forgery game's hardware oracles for the oracle-seeded
scheme, with the table as explicit state. -/
noncomputable abbrev pComposed (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpec' core)
      (StateT ((HwState gp core × List (List Byte × SignatureCore gp.params.toParams core)) ×
        SeedTable core) (OracleComp (romSpec core))) :=
  QueryImpl.flattenStateT
    (composeStateT (prfHwHandler core sk ∘ₛ hwMap core (prfSpec core)) (tableImpl core))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The pre-signing fold of `jImpl`'s `Boot`, projected. -/
theorem jBootFold_run_P (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) (s : JState gp core) :
    Prod.map id (projP core) <$>
      (Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ : StateT (JState gp core) (OracleComp (romSpec core)) _)).run s =
      (fun σs => (σs, projP core s)) <$> Vector.ofFnM fun i => htSign core sk Is[i] := by
  refine (Vector.ofFnM_run_map_eq_of_map_eq (projP core)
    (fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ : StateT (JState gp core) (OracleComp (romSpec core)) _))
    (fun i => (StateT.lift (htSign core sk Is[i]) :
      StateT _ (OracleComp (romSpec core)) (GeneralHypertree.Signature gp.slh core)))
    (fun i s => ?_) s).trans ?_
  · simp [StateT.run_bind, StateT.run_lift, StateT.run_modify, projP]
  · exact ofFnM_lift_run _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- Ambient queries pass through on both sides. -/
theorem p_step_amb (sk : SecretKeyCore core) (t : (romSpec core).Domain) (s : JState gp core) :
    Prod.map id (projP core) <$> (jHandler core (SecretKeyCore.pk core sk) sk (.inl t)).run s =
      (pComposed core sk (.inl t)).run (projP core s) := by
  simp only [jHandler, pComposed,QueryImpl.flattenStateT,
    StateT.run_mk, composeStateT_run, QueryImpl.compose, hwMap, simulateQ_spec_query]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
    QueryImpl.id'_apply, liftM_run_StateT', StateT.run_bind, StateT.run_pure, liftM_self,
    simulateQ_spec_query, simulateQ_bind, simulateQ_pure, tableImpl_inl,map_bind, map_pure]
  rw [tableAmb_run]
  simp [projP]

/-- The continuation of the `Boot` step after the pre-signing fold. -/
def pBootK (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (σs : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B)
    (p : (HwState gp core × List (List Byte × SignatureCore gp.params.toParams core)) ×
      SeedTable core) :
    OracleComp (romSpec core) (HwState gp core ×
      (HwState gp core × List (List Byte × SignatureCore gp.params.toParams core)) ×
        SeedTable core) :=
  pure (Vector.ofFn fun i => ⟨Is[i], σs[i]⟩, ((Vector.ofFn fun i => ⟨Is[i], σs[i]⟩, p.1.2), p.2))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The `Boot` step. -/
theorem p_step_boot (sk : SecretKeyCore core) (s : JState gp core) :
    Prod.map id (projP core) <$>
        (jHandler core (SecretKeyCore.pk core sk) sk (.inr (.inl ()))).run s =
      (pComposed core sk (.inr (.inl ()))).run (projP core s) := by
  simp only [jHandler, pComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImpl, jImplWith,
    QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, QueryImpl.compose, hwMap,
    simulateQ_spec_query,WSHS.hwOracles, schemeOracleSeed_boot, boot,
    prepareAll]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,bind_assoc, pure_bind, map_bind, map_pure, simulateQ_bind, simulateQ_pure,simulateQ_tableImpl_embed, simulateQ_tableAmb_run, liftM_run_StateT', monadLift_self,
    bind_map_left]
  refine bind_congr (m := OracleComp (romSpec core)) fun Is => ?_
  have hL : ∀ a : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B × JState gp core,
      (pure (Prod.map id (projP core)
        ((Vector.ofFn fun i => (⟨Is[i], a.1[i]⟩ : Prepared gp core)),
          ({ hst := Vector.ofFn fun i => ⟨Is[i], a.1[i]⟩, Q := a.2.Q, f := a.2.f, Qi := a.2.Qi,
             ht := a.2.ht, fs := a.2.fs } : JState gp core))) :
          OracleComp (romSpec core) _) = pBootK core Is a.1 (projP core a.2) := by
    intro a
    simp [projP, pBootK]
  simp only [hL]
  rw [bind_of_map_eq (jBootFold_run_P core sk Is s)]
  simp [pBootK, projP]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The `SigUpd` step. -/
theorem p_step_sig (sk : SecretKeyCore core) (msg : List Byte) (s : JState gp core) :
    Prod.map id (projP core) <$>
        (jHandler core (SecretKeyCore.pk core sk) sk (.inr (.inr msg))).run s =
      (pComposed core sk (.inr (.inr msg))).run (projP core s) := by
  simp only [jHandler, pComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImpl, jImplWith,
    QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run, QueryImpl.compose, hwMap,
    simulateQ_spec_query,WSHS.hwOracles, schemeOracleSeed, seedOracle,
    signFromSeed, prepare, jSeed, projP]
  simp only [StateT.run_bind, StateT.run_lift,StateT.run_get, StateT.run_mk, bind_assoc, pure_bind, map_bind,simulateQ_bind,simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_tableImpl_embed, simulateQ_tableAmb_run,
    tableImpl_inr, tableOracle, liftM_run_StateT', monadLift_self, bind_map_left]
  refine bind_congr (m := OracleComp (romSpec core)) fun Opt => ?_
  refine bind_congr fun x => ?_
  refine bind_congr fun hit => ?_
  rcases hit with _ | ⟨i, R, digest⟩
  · simp [projP]
  · simp only [pure_bind, bind_assoc, map_bind, map_pure, StateT.run_bind, StateT.run_lift,
      StateT.run_modify, StateT.run_pure, StateT.run_set,simulateQ_pure]
    refine bind_congr fun I' => ?_
    refine bind_congr fun forsSig => ?_
    refine bind_congr fun σHT' => ?_
    simp [projP]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- All queries project. -/
theorem p_step (sk : SecretKeyCore core) (t : (romSpec core + hwSpec' core).Domain)
    (s : JState gp core) :
    Prod.map id (projP core) <$> (jHandler core (SecretKeyCore.pk core sk) sk t).run s =
      (pComposed core sk t).run (projP core s) := by
  rcases t with t | t | msg
  · exact p_step_amb core sk t s
  · exact p_step_boot core sk s
  · exact p_step_sig core sk msg s

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Key generation returns the public key carried in the secret key. -/
theorem keygen_bind {α : Type}
    (F : PublicKeyCore core × SecretKeyCore core → OracleComp (romSpec core) α) :
    keygen core >>= F = keygen core >>= fun x => F (SecretKeyCore.pk core x.2, x.2) := by
  simp only [keygen, GeneralScheme.keygenInternalM, bind_assoc, pure_bind]
  rfl

/-- The tail of the forgery game after the adversary: verify and test pair freshness against the
projected oracle state. -/
def pK (pk : PublicKeyCore core) (out : List Byte × SignatureCore gp.params.toParams core)
    (p : (HwState gp core × List (List Byte × SignatureCore gp.params.toParams core)) ×
      SeedTable core) : OracleComp (romSpec core) Bool := do
  let digest ← PublicHash.hmsg core out.2.randomness pk.pkSeed pk.pkRoot out.1
  let parts := splitDigest gp.params.toParams digest
  let v ← forsHtVerify core pk parts.forsInstance parts.md out.2.fors out.2.hypertree
  return !decide ((out.1, out.2) ∈ p.1.2) && v

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **I2.** `midGame` is the forge marginal of the joint game. -/
theorem mid_eq_joint (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    midGame core adv = (fun b : Bool × Bool × Bool => b.1) <$> jointExperiment core adv := by
  unfold midGame prfWorldGame WSHS.forgeExperiment jointExperiment jointExperimentWith
  simp only [WSHS.runWithHwOracles, schemeOracleSeed_keygen, schemeOracleSeed_boot,
    schemeOracleSeed_verify, StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, simulateQ_tableImpl_embed, simulateQ_tableAmb_run,map_bind, map_pure, bind_map_left]
  rw [keygen_bind]
  conv_rhs => rw [keygen_bind]
  refine bind_congr fun pksk => ?_
  dsimp only
  set pk := SecretKeyCore.pk core pksk.2 with hpk
  set sk := pksk.2 with hsk
  have h := map_run_simulateQ_eq_of_query_map_eq _ _ (projP core) (p_step core sk)
    (withBoot core adv pk) (jInit core)
  have hR : ∀ a : (List Byte × SignatureCore gp.params.toParams core) × JState gp core,
      (do
        let d ← PublicHash.hmsg core a.1.2.randomness pk.pkSeed pk.pkRoot a.1.1
        let v ← forsHtVerify core pk (splitDigest gp.params.toParams d).forsInstance
          (splitDigest gp.params.toParams d).md a.1.2.fors a.1.2.hypertree
        pure (winBits core pk a.2 a.1.1 a.1.2 d v).1) = pK core pk a.1 (projP core a.2) := by
    intro a
    rfl
  simp only [hR]
  rw [bind_of_map_eq h (pK core pk)]
  simp only [withBoot, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
  simp only [pComposed, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run,
    QueryImpl.compose, hwMap, simulateQ_spec_query, prfHwHandler_inr, WSHS.hwOracles,
    schemeOracleSeed_boot, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_bind,
    simulateQ_pure, simulateQ_tableImpl_embed, simulateQ_tableAmb_run, map_bind, map_pure,
    bind_map_left, pure_bind, projP, jInit, bind_assoc, liftM_run_StateT', liftM_self]
  refine bind_congr (m := OracleComp (romSpec core)) fun hst₀ => ?_
  rw [embedHw_eq, ← QueryImpl.simulateQ_compose, simulateQ_run_simulateQ,
    run_run_eq_map_flattenStateT]
  simp only [bind_map_left]
  refine bind_congr fun a => ?_
  rw [verify_eq]
  simp only [pK, bind_assoc]
  refine bind_congr fun d => bind_congr fun v => ?_
  congr

open MeasureTheory in
/-- **E2.** B₁'s ideal-world success probability is the forge marginal of the joint game. -/
theorem prfIdeal_eq_jointForge (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    𝒟[PRFScheme.prfIdealExperiment (prfReduction core adv)] {true} =
      (runtime core).evalDist (jointExperiment core adv) {b | b.1 = true} := by
  rw [ideal_eq_mid, mid_eq_joint]
  unfold runtime
  rw [← ProbCompRuntime.rom_evalDist]
  have hset : ({b | b.1 = true} : Set (Bool × Bool × Bool)) =
      (fun b : Bool × Bool × Bool => b.1) ⁻¹' {true} := rfl
  rw [hset, (ProbCompRuntime.rom (hashSpec core)).evalDist_map _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]

end SphincsG.Proof
