import SphincsG.HW.Proof.Common
import SphincsG.HW.Proof.Reductions.Itsr

/-!
# Faithfulness of B₂: the ITSR-GRC game with `B₂` is the joint game's ITSR marginal

The ITSR-GRC experiment with `itsrReduction adv` nests two simulations over the adversary: the
game's oracles outside, `B₂`'s translation inside. Composing them into one handler and
flattening the two state layers gives a handler on `HwState × State`; the fresh-seed joint
handler `jImplW` projects onto it by `projI s = (s.hst, (s.hst.map inst, s.Qi))`. The three
per-query equations are `itsr_step_amb`, `itsr_step_boot` and `itsr_step_sig`; the last one uses
the loop lemma `grindLoop_run_eq` relating the game's counter loop to the scheme's `grindFrom`.
The game's initial prepared list becomes the initial hardware state by pre-signing
(`itsr_boot_run_eq`); its sample is commuted past key generation at the distribution level.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.Proof

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The ITSR-GRC oracle state of the instantiated game. -/
abbrev ItsrState :=
  ITSRGRC.State core.Y (HmsgInput core) (Bytes gp.params.toParams.m)
    (ForsInstance gp.params.toParams) gp.params.B

/-- Projection of the joint state onto `B₂`'s state paired with the game's state. -/
def projI (s : JState gp core) : HwState gp core × ItsrState core :=
  (s.hst, (s.hst.map Prepared.inst, s.Qi))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
@[simp] lemma projI_seedUpd (s : JState gp core) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    projI core (seedUpd core s Opt msg W) = projI core s := by simp [projI]

/-- The game oracles of the instantiated ITSR-GRC game. -/
abbrev itsrOracles :=
  ITSRGRC.oracles (hmsgProblem core) gp.params.B gp.params.L

/-- The composed, flattened handler: `B₂`'s translation under the game's oracles. -/
noncomputable abbrev itsrComposed (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpec' core)
      (StateT (HwState gp core × ItsrState core) (OracleComp (romSpec core))) :=
  QueryImpl.flattenStateT
    (composeStateT (ambientImpl core (itsrOracleSpec core) (σ := HwState gp core) + itsrTranslate core pk sk)
      ((romSpec core).passthrough + itsrOracles core))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] in
/-- The game's counter loop, run on a projected state, is the scheme's grind followed by the
bookkeeping of a hit. -/
theorem grindLoop_run_eq (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) (Qi : ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m)) :
    ∀ (ctr fuel : ℕ),
    (ITSRGRC.grindLoop (hmsgProblem core) gp.params.B (pk.pkSeed, pk.pkRoot, msg) W ctr fuel).run
        (hst.map Prepared.inst, Qi) =
      (do
        let hit ← grindFrom core pk hst msg W ctr fuel
        match hit with
        | none => pure (none, (hst.map Prepared.inst, Qi))
        | some (i, R, digest) => do
            let I' ← $ᵗ ForsInstance gp.params.toParams
            pure (some (R, digest, i, I'),
              ((hst.map Prepared.inst).set i I', Qi ++ [(R, (pk.pkSeed, pk.pkRoot, msg), digest)])))
  | _, 0 => by simp [ITSRGRC.grindLoop, grindFrom]
  | ctr, fuel + 1 => by
      simp only [ITSRGRC.grindLoop, grindFrom, grindStep, hmsgProblem_grind, hmsgProblem_hash,
        hmsgProblem_inst, StateT.run_bind, StateT.run_get,bind_assoc, pure_bind, liftM_run_StateT', monadLift_self]
      refine bind_congr fun R => ?_
      refine bind_congr fun digest => ?_
      rcases h : ITSRGRC.Prepared.findSlot gp.params.B (hst.map Prepared.inst)
          (splitDigest gp.params.toParams digest).forsInstance with _ | i
      · have h' : hst.findSlot (splitDigest gp.params.toParams digest).forsInstance = none := h
        simp only [h', grindLoop_run_eq pk hst msg W Qi (ctr + 1) fuel]
      · have h' : hst.findSlot (splitDigest gp.params.toParams digest).forsInstance = some i := h
        simp [h']

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
/-- Ambient queries pass through on both sides. -/
theorem itsr_step_amb (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core).Domain) (s : JState gp core) :
    Prod.map id (projI core) <$> (jHandlerW core pk sk (.inl t)).run s =
      (itsrComposed core pk sk (.inl t)).run (projI core s) := by
  simp only [jHandlerW, itsrComposed, QueryImpl.add_apply_inl, QueryImpl.flattenStateT,
    StateT.run_mk, composeStateT_run, ambientImpl, StateT.run_lift, simulateQ_bind,
    simulateQ_pure, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
    QueryImpl.id'_apply, liftM_run_StateT', StateT.run_bind, StateT.run_pure]
  simp [projI]

/-- The continuation of the `Boot` step after the pre-signing fold, as a function of the
signatures and of the state components other than the `HtSign` log. -/
def bootK (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (σs : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B)
    (p : HwState gp core × List (List Byte × SignatureCore gp.params.toParams core) ×
      SeedTable core × ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m) ×
      List (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core)) :
    OracleComp (romSpec core) (HwState gp core × (HwState gp core × ItsrState core)) :=
  pure ((Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core)),
    ((Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core)), (Is, p.2.2.2.1)))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
/-- The `Boot` step: `Reset` followed by pre-signing, for any current hardware states. -/
theorem itsr_step_boot (pk : PublicKeyCore core) (sk : SecretKeyCore core) (s : JState gp core)
    (hst' : HwState gp core) (Prep' : ITSRGRC.Prepared (ForsInstance gp.params.toParams) gp.params.B) :
    Prod.map id (projI core) <$> (jHandlerW core pk sk (.inr (.inl ()))).run s =
      (itsrComposed core pk sk (.inr (.inl ()))).run (hst', (Prep', s.Qi)) := by
  simp only [jHandlerW, itsrComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplW,
    jImplWith, itsrTranslate, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, StateT.run_set,
    bind_assoc, pure_bind, map_bind, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
    QueryImpl.add_apply_inr,simulateQ_liftTarget,
    simulateQ_id', liftM_run_StateT', ITSRGRC.oracles, ITSRGRC.samplePrepared, prepareAll,
    simulateQ_add_embed, monadLift_self]
  refine bind_congr fun Is => ?_
  simp only [map_pure]
  have hL : ∀ a : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B × JState gp core,
      (pure (Prod.map id (projI core)
        ((Vector.ofFn fun i => (⟨Is[i], a.1[i]⟩ : Prepared gp core)),
          ({ hst := Vector.ofFn fun i => ⟨Is[i], a.1[i]⟩, Q := a.2.Q, f := a.2.f, Qi := a.2.Qi,
             ht := a.2.ht, fs := a.2.fs } : JState gp core))) :
          OracleComp (romSpec core) _) = bootK core Is a.1 (projHt core a.2) := by
    intro a
    simp [projI, projHt, bootK]
    exact Vector.ext fun i hi => by simp
  simp only [hL]
  rw [bind_of_map_eq (jBootFold_run core sk Is s), bind_map_left]
  simp [bootK, projHt]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
/-- The `SigUpd` step. -/
theorem itsr_step_sig (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JState gp core) :
    Prod.map id (projI core) <$> (jHandlerW core pk sk (.inr (.inr msg))).run s =
      (itsrComposed core pk sk (.inr (.inr msg))).run (projI core s) := by
  simp only [jHandlerW, itsrComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplW,
    jImplWith, itsrTranslate, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run]
  simp only [StateT.run_bind, StateT.run_lift,StateT.run_get, bind_assoc, pure_bind, map_bind, simulateQ_bind,simulateQ_spec_query, QueryImpl.add_apply_inr, simulateQ_liftTarget, simulateQ_id',
    liftM_run_StateT', ITSRGRC.oracles, jSeedW, StateT.run_mk, hmsgProblem_sampleSeed,simulateQ_add_embed, monadLift_self, grind, seedUpd_hst]
  refine bind_congr fun Opt => ?_
  refine bind_congr fun W => ?_
  simp only [projI]
  rw [grindLoop_run_eq core pk s.hst msg W s.Qi 0 gp.params.L]
  simp only [bind_assoc]
  refine bind_congr fun hit => ?_
  rcases hit with _ | ⟨i, R, digest⟩
  · simp [projI]
  · simp only [pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_add_embed,
      simulateQ_liftTarget, simulateQ_id', liftM_run_StateT', monadLift_self, prepare,
      StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, StateT.run_set,
      map_bind, map_pure]
    refine bind_congr fun I' => ?_
    refine bind_congr fun forsSig => ?_
    refine bind_congr fun σHT' => ?_
    simp [projI, Vector.map_set]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
/-- All queries project. -/
theorem itsr_step (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpec' core).Domain) (s : JState gp core) :
    Prod.map id (projI core) <$> (jHandlerW core pk sk t).run s =
      (itsrComposed core pk sk t).run (projI core s) := by
  rcases t with t | t | msg
  · exact itsr_step_amb core pk sk t s
  · exact itsr_step_boot core pk sk s _ _
  · exact itsr_step_sig core pk sk msg s

/-- The joint game's `Boot` with the sampled instances fixed. -/
def jBootWith (sk : SecretKeyCore core) (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) :
    StateT (JState gp core) (OracleComp (romSpec core)) (HwState gp core) := do
  let σs ← Vector.ofFnM fun i => do
    let σ ← StateT.lift (htSign core sk Is[i])
    modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
    pure σ
  let hst : HwState gp core := Vector.ofFn fun i => ⟨Is[i], σs[i]⟩
  modify fun s => { s with hst := hst }
  return hst

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] [SampleableType core.Y] in
theorem jImpl_boot (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    jImplW core pk sk (.inl ()) = (do
      let Is ← StateT.lift ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B)
      jBootWith core sk Is) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The instances of a freshly prepared state are the sampled ones. -/
theorem map_inst_ofFn (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (σs : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B) :
    (Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core)).map Prepared.inst = Is :=
  Vector.ext fun i hi => by simp

/-- The adversary's run under `B₂`'s composed handler from a freshly prepared state, as a
function of the pre-signatures and of the joint state's other components. -/
noncomputable def runK (adv : WSHS.UnforgeableAdversary (romScheme core)) (pk : PublicKeyCore core)
    (sk : SecretKeyCore core) (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (σs : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B)
    (p : HwState gp core × List (List Byte × SignatureCore gp.params.toParams core) ×
      SeedTable core × ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m) ×
      List (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core)) :
    OracleComp (romSpec core) ((List Byte × SignatureCore gp.params.toParams core) ×
      (HwState gp core × ItsrState core)) :=
  (simulateQ (itsrComposed core pk sk)
    (adv.main pk (Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core)))).run
      ((Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core)),
        ((Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core)).map Prepared.inst, p.2.2.2.1))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **Alignment of the initial states.** The joint game's `Boot` with instances `Is` followed by
the adversary's run projects onto pre-signing `Is` followed by the adversary's run under `B₂`'s
composed handler from the game state `((Is, []), ∅)`. -/
theorem itsr_boot_run_eq (adv : WSHS.UnforgeableAdversary (romScheme core))
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) :
    Prod.map id (projI core) <$> ((jBootWith core sk Is).run (jInit core) >>= fun a =>
        (simulateQ (jHandlerW core pk sk) (adv.main pk a.1)).run a.2) =
      prepareAll core sk Is >>= fun hst₀ =>
        (simulateQ (itsrComposed core pk sk) (adv.main pk hst₀)).run (hst₀, (Is, [])) := by
  simp only [map_bind]
  have h1 : ∀ a : HwState gp core × JState gp core,
      Prod.map id (projI core) <$> (simulateQ (jHandlerW core pk sk) (adv.main pk a.1)).run a.2 =
        (simulateQ (itsrComposed core pk sk) (adv.main pk a.1)).run (projI core a.2) :=
    fun a => map_run_simulateQ_eq_of_query_map_eq _ _ (projI core) (itsr_step core pk sk) _ _
  simp only [h1]
  unfold jBootWith prepareAll
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
  have hK : ∀ a : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B × JState gp core,
      (simulateQ (itsrComposed core pk sk)
        (adv.main pk (Vector.ofFn fun i => (⟨Is[i], a.1[i]⟩ : Prepared gp core)))).run
          (projI core { a.2 with hst := Vector.ofFn fun i => ⟨Is[i], a.1[i]⟩ }) =
        runK core adv pk sk Is a.1 (projHt core a.2) := fun a => rfl
  simp only [hK]
  rw [bind_of_map_eq (jBootFold_run core sk Is (jInit core)), bind_map_left]
  refine bind_congr fun σs => ?_
  rw [runK, map_inst_ofFn]
  simp [projHt, jInit]

/-- The common body of the two experiments after key generation and the sampling of the initial
instances: pre-sign, run the adversary under `B₂`'s composed handler, hash the candidate, decide
the ITSR win. -/
noncomputable def itsrBody (adv : WSHS.UnforgeableAdversary (romScheme core))
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (pksk : PublicKeyCore core × SecretKeyCore core) : OracleComp (romSpec core) Bool := do
  let hst₀ ← prepareAll core pksk.2 Is
  let r ← (simulateQ (itsrComposed core pksk.1 pksk.2) (adv.main pksk.1 hst₀)).run
    (hst₀, (Is, []))
  let y ← PublicHash.hmsg core r.1.2.randomness pksk.1.pkSeed pksk.1.pkRoot r.1.1
  return decide (ITSRGRC.Wins (hmsgProblem core) r.2.2.2 r.1.2.randomness
    (pksk.1.pkSeed, pksk.1.pkRoot, r.1.1) y)

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₂ is faithful (syntactic form).** The ITSR-GRC experiment with `B₂` samples the initial
instances, generates keys and runs the common body. -/
theorem itsr_experiment_eq (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    ITSRGRC.experiment (itsrReduction core adv) = (do
      let Is ← (liftM ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B) :
        OracleComp (romSpec core) _)
      let pksk ← keygen core
      itsrBody core adv Is pksk) := by
  unfold ITSRGRC.experiment itsrBody
  simp only [ITSRGRC.samplePrepared, itsrReduction, simulateQ_bind, simulateQ_pure,
    simulateQ_add_embed, QueryImpl.passthrough_add, simulateQ_liftTarget, simulateQ_id',
    StateT.run_bind, StateT.run_pure, liftM_run_StateT', monadLift_self, bind_assoc, pure_bind]
  refine bind_congr fun Is => bind_congr fun pksk => bind_congr fun hst₀ => ?_
  rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT]
  simp only [itsrComposed, QueryImpl.passthrough_add, bind_map_left, hmsgProblem_hash]

/-- The joint game's body after key generation and the sampling of the initial instances. -/
noncomputable def jointBody (adv : WSHS.UnforgeableAdversary (romScheme core))
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (pksk : PublicKeyCore core × SecretKeyCore core) : OracleComp (romSpec core) Bool := do
  let a ← (jBootWith core pksk.2 Is).run (jInit core)
  let r ← (simulateQ (jHandlerW core pksk.1 pksk.2) (adv.main pksk.1 a.1)).run a.2
  let digest ← PublicHash.hmsg core r.1.2.randomness pksk.1.pkSeed pksk.1.pkRoot r.1.1
  let v ← forsHtVerify core pksk.1 (splitDigest gp.params.toParams digest).forsInstance
    (splitDigest gp.params.toParams digest).md r.1.2.fors r.1.2.hypertree
  return (winBits core pksk.1 r.2 r.1.1 r.1.2 digest v).2.1

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] [SampleableType core.Y] in
@[simp] lemma jHandlerW_inr (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (hwSpec' core).Domain) : jHandlerW core pk sk (.inr t) = jImplW core pk sk t := rfl

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- The ITSR marginal of the joint game: key generation, then the initial instances, then the
joint body. -/
theorem joint_itsr_eq (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    (fun b : Bool × Bool × Bool => b.2.1) <$> jointExperimentW core adv = (do
      let pksk ← keygen core
      let Is ← (liftM ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B) :
        OracleComp (romSpec core) _)
      jointBody core adv Is pksk) := by
  unfold jointExperimentW jointExperimentWith jointBody
  simp only [map_bind, map_pure, withBoot, simulateQ_bind, simulateQ_spec_query, jHandlerW_inr,
    jImpl_boot, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  rfl

/-- The tail of the joint body, as a function of the projected state. -/
noncomputable def tailJ (pk : PublicKeyCore core) (out : List Byte × SignatureCore gp.params.toParams core)
    (p : HwState gp core × ItsrState core) : OracleComp (romSpec core) Bool := do
  let digest ← PublicHash.hmsg core out.2.randomness pk.pkSeed pk.pkRoot out.1
  let _v ← forsHtVerify core pk (splitDigest gp.params.toParams digest).forsInstance
    (splitDigest gp.params.toParams digest).md out.2.fors out.2.hypertree
  return decide (ITSRGRC.Wins (hmsgProblem core) p.2.2 out.2.randomness
    (hmsgInputOf core pk out.1) digest)

open MeasureTheory in
/-- For fixed keys and initial instances, the two bodies have the same output distribution: the
joint body is the ITSR body with a dead verification. -/
theorem body_evalDist_eq (adv : WSHS.UnforgeableAdversary (romScheme core))
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (pksk : PublicKeyCore core × SecretKeyCore core) (c : (hashSpec core).QueryCache) :
    𝒟[(simulateQ (hashSpec core).romImpl (itsrBody core adv Is pksk)).run' c] =
      𝒟[(simulateQ (hashSpec core).romImpl (jointBody core adv Is pksk)).run' c] := by
  have hJ : jointBody core adv Is pksk =
      ((jBootWith core pksk.2 Is).run (jInit core) >>= fun a =>
        (simulateQ (jHandlerW core pksk.1 pksk.2) (adv.main pksk.1 a.1)).run a.2) >>=
          fun r => tailJ core pksk.1 r.1 (projI core r.2) := by
    unfold jointBody tailJ
    simp only [bind_assoc]
    rfl
  rw [hJ, bind_of_map_eq (itsr_boot_run_eq core adv pksk.1 pksk.2 Is) (tailJ core pksk.1)]
  unfold itsrBody tailJ
  simp only [bind_assoc]
  refine evalDist_run'_bind_congr (β := Bool) _ _ _ _ (fun hst₀ c => ?_) c
  refine evalDist_run'_bind_congr (β := Bool) _ _ _ _ (fun r c => ?_) c
  refine evalDist_run'_bind_congr (β := Bool) _ _ _ _ (fun digest c => ?_) c
  exact (evalDist_run'_dead_tail _ _ _ _).symm

open MeasureTheory in
/-- **B₂ is faithful.** The ITSR-GRC advantage of `B₂` is the probability of the ITSR win bit
of the joint game. -/
theorem itsr_advantage_eq (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    ITSRGRC.advantage (runtime core) (itsrReduction core adv) =
      (runtime core).evalDist (jointExperimentW core adv) {b | b.2.1 = true} := by
  unfold ITSRGRC.advantage runtime
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  have hset : ({b | b.2.1 = true} : Set (Bool × Bool × Bool)) =
      (fun b : Bool × Bool × Bool => b.2.1) ⁻¹' {true} := rfl
  have hmap := evalDist_map_apply_of_discrete (m := ProbComp)
    ((simulateQ (hashSpec core).romImpl (jointExperimentW core adv)).run' ∅)
    (fun b : Bool × Bool × Bool => b.2.1) (s := {true}) MeasurableSet.of_discrete
  rw [hset, ← hmap]
  congr 1
  rw [show (fun b : Bool × Bool × Bool => b.2.1) <$>
      (simulateQ (hashSpec core).romImpl (jointExperimentW core adv)).run' ∅ =
      (simulateQ (hashSpec core).romImpl
        ((fun b : Bool × Bool × Bool => b.2.1) <$> jointExperimentW core adv)).run' ∅ by
    simp [StateT.run'_eq, Functor.map_map]]
  rw [itsr_experiment_eq, joint_itsr_eq]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  rw [OracleComp.evalDist_bind_bind_swap]
  refine evalDist_bind_congr _ _ _ fun pc => ?_
  refine evalDist_bind_congr _ _ _ fun Is => ?_
  simpa only [StateT.run'_eq] using body_evalDist_eq core adv Is pc.1 pc.2

end SphincsG.Proof
