import SphincsG.SW.Proof.Pure.Common
import SphincsG.SW.Proof.Pure.Reductions.Itsr
import SphincsG.SW.Proof.Pure.Faithful.DeadGame

/-!
# Faithfulness of B₂ (software-assisted): the ITSR-GRCS game with `B₂` is the ITSR marginal of
the dead-marker joint game

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

Port of the hardware-only `SphincsG.HW.Proof.Faithful.Itsr` to the three-oracle protocol
(`Boot`, `Sig₀`, `Sig₁`) and the session game ITSR-GRCS. The ITSR-GRCS experiment with
`itsrsReductionPure core arg adv` nests the game's oracles `Reset`/`Start`/`Finish` around `B₂`'s
translation; composing and flattening gives a handler on `HwStateSW × ItsrsState`, onto which the
dead-marker joint handler `jImplDSW` projects by

  `projISW pk (s, dead) = (s.hst, (insts s.hst.prep, s.Qi, session))`,

where the game's open session is `none` if `dead` is set and otherwise the pending session with
the `H_msg` input `(pk.seed, pk.root, m)`. The projection is only correct on states where a set
dead marker comes with a pending session (`fiInv`), an invariant of the joint game that the
`Sig₀` step needs; VCVio's invariant-gated projection theorem
`map_run_simulateQ_eq_of_query_map_eq_inv'` carries it through the simulation.

The per-query equations are `fi_step_amb`, `fi_step_boot`, `fi_step_sig0` and `fi_step_sig1`;
the last one uses the loop lemma `fi_grindLoop_run_eq` relating the game's counter loop (run by
`Finish`) to the scheme's `grind` over the instance list. The game's initial prepared list becomes
the initial hardware state by pre-signing (`fi_boot_run_eq`); its sample is commuted past key
generation at the distribution level (`itsrs_advantage_eq`).
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- The ITSR-GRCS oracle state of the instantiated game. -/
abbrev ItsrsState :=
  ITSRGRCS.State core.W core.Y (HmsgInput core) (Bytes gp.params.toParams.m)
    (ForsInstance gp.params.toParams) gp.params.B

/-- The game's open session read off a dead-marker joint state: closed if the dead marker is
set, otherwise the pending session with the `H_msg` input of its message. -/
def fiSession (pk : PublicKeyCore core) (s : JStateDSW gp core) :
    ITSRGRCS.Session core.W (HmsgInput core) :=
  bif s.2 then none else s.1.hst.pending.map fun p => ((pk.pkSeed, pk.pkRoot, p.1), p.2)

/-- Projection of the dead-marker joint state onto `B₂`'s state paired with the game's state. -/
def projISW (pk : PublicKeyCore core) (s : JStateDSW gp core) :
    HwStateSW gp core × ItsrsState core :=
  (s.1.hst, (insts s.1.hst.prep, s.1.Qi, fiSession core pk s))

/-- The reachable states of the dead-marker joint game: a set dead marker comes with a pending
session. -/
def fiInv (s : JStateDSW gp core) : Prop := s.2 = true → s.1.hst.pending ≠ none

/-- The game oracles of the instantiated ITSR-GRCS game. -/
abbrev fiOracles :=
  ITSRGRCS.oracles (hmsgProblem core) gp.params.B gp.params.L

/-- The composed, flattened handler: `B₂`'s translation under the game's oracles. -/
noncomputable abbrev fiComposed (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwStateSW gp core × ItsrsState core) (OracleComp (romSpec core))) :=
  QueryImpl.flattenStateT
    (composeStateT
      (HAdd.hAdd (ambientImpl core (itsrsOracleSpec core) (σ := HwStateSW gp core))
        (itsrsTranslatePure core arg pk sk))
      ((romSpec core).passthrough + fiOracles core))

/-- The dead-marker joint handler with the ambient passthrough. -/
noncomputable abbrev jHandlerDSW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateDSW gp core) (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + jImplDSW core arg pk sk

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The instances of a freshly prepared state are the sampled ones. -/
theorem fi_insts_ofFn (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (σs : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B) :
    insts (Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core)) = Is :=
  Vector.ext fun i hi => by simp [insts]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The game's counter loop, run on a projected state, is the scheme's grind over the instance
list followed by the bookkeeping of a hit. -/
theorem fi_grindLoop_run_eq (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte)
    (W : core.W) (Qi : ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m)) :
    ∀ (ctr fuel : ℕ),
    (ITSRGRC.grindLoop (hmsgProblem core) gp.params.B (pk.pkSeed, pk.pkRoot, msg) W ctr fuel).run
        (Is, Qi) =
      (do
        let hit ← (grindFrom core pk Is msg W ctr fuel : OracleComp (romSpec core) _)
        match hit with
        | none => pure (none, (Is, Qi))
        | some (_, i, R, digest) => do
            let I' ← $ᵗ ForsInstance gp.params.toParams
            pure (some (R, digest, i, I'),
              (Is.set i I', Qi ++ [(R, (pk.pkSeed, pk.pkRoot, msg), digest)])))
  | _, 0 => by simp [ITSRGRC.grindLoop, grindFrom]
  | ctr, fuel + 1 => by
      simp only [ITSRGRC.grindLoop, grindFrom, grindStep, hmsgProblem_grind, hmsgProblem_hash,
        hmsgProblem_inst, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind,
        liftM_run_StateT', monadLift_self]
      refine bind_congr fun R => ?_
      refine bind_congr fun digest => ?_
      rcases h : ITSRGRC.Prepared.findSlot gp.params.B Is
          (splitDigest gp.params.toParams digest).forsInstance with _ | i
      · have h' : Is.findSlot (splitDigest gp.params.toParams digest).forsInstance = none := h
        simp only [h', fi_grindLoop_run_eq pk Is msg W Qi (ctr + 1) fuel]
      · have h' : Is.findSlot (splitDigest gp.params.toParams digest).forsInstance = some i := h
        simp [h']

/-! ### The per-query steps -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] in
/-- Ambient queries pass through on both sides. -/
theorem fi_step_amb (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core).Domain) (s : JStateDSW gp core) :
    Prod.map id (projISW core pk) <$> (jHandlerDSW core arg pk sk (.inl t)).run s =
      (fiComposed core arg pk sk (.inl t)).run (projISW core pk s) := by
  simp only [jHandlerDSW, fiComposed, QueryImpl.add_apply_inl, QueryImpl.flattenStateT,
    StateT.run_mk, composeStateT_run, ambientImpl, StateT.run_lift, simulateQ_bind,
    simulateQ_pure, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
    QueryImpl.id'_apply, liftM_run_StateT', StateT.run_bind, StateT.run_pure]
  simp [projISW]

/-- Everything in the dead-marker joint state except the `HtSign` log. -/
def projHtD (s : JStateDSW gp core) :
    (HwStateSW gp core × List (List Byte × SignatureCore gp.params.toParams core) ×
      SeedTable core × ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m) ×
      List (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core)) ×
      Bool :=
  (projHtSW core s.1, s.2)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The pre-signing fold of `jImplDSW`'s `Boot` only writes the `HtSign` log. -/
theorem fi_bootFold_run (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) (s : JStateDSW gp core) :
    Prod.map id (projHtD core) <$>
      (Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => ({ s.1 with ht := s.1.ht ++ [(Is[i], σ)] }, s.2)
        pure σ : StateT (JStateDSW gp core) (OracleComp (romSpec core)) _)).run s =
      (fun σs => (σs, projHtD core s)) <$> Vector.ofFnM fun i => htSign core sk Is[i] := by
  refine (Vector.ofFnM_run_map_eq_of_map_eq (projHtD core)
    (fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => ({ s.1 with ht := s.1.ht ++ [(Is[i], σ)] }, s.2)
        pure σ : StateT (JStateDSW gp core) (OracleComp (romSpec core)) _))
    (fun i => (StateT.lift (htSign core sk Is[i]) :
      StateT _ (OracleComp (romSpec core)) (GeneralHypertree.Signature gp.slh core)))
    (fun i s => ?_) s).trans ?_
  · simp [StateT.run_bind, StateT.run_lift, StateT.run_modify, projHtD, projHtSW]
  · exact ofFnM_lift_run _ _

/-- The continuation of the `Boot` step after the pre-signing fold, as a function of the
signatures and of the state components other than the `HtSign` log. -/
def fiBootK (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (σs : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B)
    (p : (HwStateSW gp core × List (List Byte × SignatureCore gp.params.toParams core) ×
      SeedTable core × ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m) ×
      List (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core)) ×
      Bool) :
    OracleComp (romSpec core)
      ((HwState gp core × HwStateSW gp core) × (HwStateSW gp core × ItsrsState core)) :=
  pure (((Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core)),
      ⟨Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core), none⟩),
    (⟨Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core), none⟩, (Is, p.1.2.2.2.1, none)))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The `Boot` step: `Reset` followed by pre-signing, for any current hardware states and any
open session. -/
theorem fi_step_boot (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (s : JStateDSW gp core)
    (hst' : HwStateSW gp core) (Prep' : Instances gp)
    (sess : ITSRGRCS.Session core.W (HmsgInput core)) :
    Prod.map id (projISW core pk) <$> (jHandlerDSW core arg pk sk (.inr (.inl ()))).run s =
      (fiComposed core arg pk sk (.inr (.inl ()))).run (hst', (Prep', s.1.Qi, sess)) := by
  simp only [jHandlerDSW, fiComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    jImplDSW, itsrsTranslatePure, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, StateT.run_set,
    bind_assoc, pure_bind, map_bind, map_pure, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
    QueryImpl.add_apply_inr, simulateQ_liftTarget, simulateQ_id', liftM_run_StateT',
    ITSRGRCS.oracles, ITSRGRC.samplePrepared, prepareAll, simulateQ_add_embed, monadLift_self]
  refine bind_congr fun Is => ?_
  refine Eq.trans ?_ ((bind_of_map_eq (fi_bootFold_run core sk Is s) (fiBootK core Is)).trans ?_)
  · refine bind_congr fun a => ?_
    simp only [fiBootK, projISW, projHtD, projHtSW, fiSession, Prod.map, id_eq, Bool.cond_false,
      Option.map_none]
    rw [fi_insts_ofFn]
  · rw [bind_map_left]
    refine bind_congr fun σs => ?_
    simp [fiBootK, projHtD, projHtSW]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The `Sig₀` step, on a reachable state. -/
theorem fi_step_sig0 (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JStateDSW gp core) (hs : fiInv core s) :
    Prod.map id (projISW core pk) <$> (jHandlerDSW core arg pk sk (.inr (.inr (.inl msg)))).run s =
      (fiComposed core arg pk sk (.inr (.inr (.inl msg)))).run (projISW core pk s) := by
  simp only [jHandlerDSW, fiComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    jImplDSW, itsrsTranslatePure, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run]
  rcases hp : s.1.hst.pending with _ | ⟨m, W₀⟩
  · have hd : s.2 = false := by
      rcases h2 : s.2 with _ | _
      · rfl
      · exact absurd hp (hs h2)
    simp only [hp, hd, projISW, fiSession, Bool.cond_false, Option.map_none, Option.map_some,
      seedUpdSW_Qi, Prod.map, id_eq, StateT.run_bind, StateT.run_lift, StateT.run_get,
      StateT.run_modify, StateT.run_pure, StateT.run_set, bind_assoc, pure_bind, map_bind, map_pure,
      simulateQ_bind, simulateQ_pure, simulateQ_spec_query, QueryImpl.add_apply_inr,
      simulateQ_liftTarget, simulateQ_id', liftM_run_StateT', ITSRGRCS.oracles,
      hmsgProblem_sampleSeed, simulateQ_add_embed, monadLift_self]
  · simp [projISW, hp]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The `Sig₁` step. -/
theorem fi_step_sig1 (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (p₂ : ℕ × Pf)
    (s : JStateDSW gp core) :
    Prod.map id (projISW core pk) <$> (jHandlerDSW core arg pk sk (.inr (.inr (.inr p₂)))).run s =
      (fiComposed core arg pk sk (.inr (.inr (.inr p₂)))).run (projISW core pk s) := by
  obtain ⟨ctr, π⟩ := p₂
  simp only [jHandlerDSW, fiComposed, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    jImplDSW, itsrsTranslatePure, QueryImpl.flattenStateT, StateT.run_mk, composeStateT_run]
  rcases hp : s.1.hst.pending with _ | ⟨m, W⟩
  · simp [projISW, hp]
  · by_cases hc : ctr < gp.params.L
    · by_cases hv : arg.verify ⟨W, m, pk, insts s.1.hst.prep, ctr⟩ π
      · rcases hd : s.2 with _ | _
        · -- the session is alive: `Finish` grinds on it
          simp only [hp, hd, hc, hv, projISW, fiSession, Bool.cond_false, Option.map_some,
            ite_true, Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_lift,
            StateT.run_get, StateT.run_pure, StateT.run_set, bind_assoc,
            pure_bind, map_bind, simulateQ_bind, simulateQ_spec_query,
            QueryImpl.add_apply_inr, liftM_run_StateT', ITSRGRCS.oracles, monadLift_self, grind]
          rw [fi_grindLoop_run_eq core pk (insts s.1.hst.prep) m W s.1.Qi 0 gp.params.L]
          simp only [bind_assoc]
          refine bind_congr fun hit => ?_
          rcases hit with _ | ⟨c, i, R, digest⟩
          · simp [projISW, fiSession]
          · simp only [pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
              simulateQ_add_embed, simulateQ_liftTarget, simulateQ_id', liftM_run_StateT',
              monadLift_self, prepare, StateT.run_bind, StateT.run_lift, StateT.run_modify,
              StateT.run_pure, StateT.run_set, map_bind, map_pure]
            refine bind_congr fun I' => ?_
            refine bind_congr fun forsSig => ?_
            refine bind_congr fun σHT' => ?_
            simp [projISW, fiSession, insts, Vector.map_set]
        · -- the session is dead: `Finish` finds no open session
          simp [projISW, fiSession, hp, hd, hc, hv, ITSRGRCS.oracles]
      · simp [projISW, hp, hc, hv]
    · simp [projISW, hp, hc]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] in
/-- All queries project, on reachable states. -/
theorem fi_step (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : JStateDSW gp core)
    (hs : fiInv core s) :
    Prod.map id (projISW core pk) <$> (jHandlerDSW core arg pk sk t).run s =
      (fiComposed core arg pk sk t).run (projISW core pk s) := by
  rcases t with t | t | msg | p₂
  · exact fi_step_amb core arg pk sk t s
  · exact fi_step_boot core arg pk sk s _ _ _
  · exact fi_step_sig0 core arg pk sk msg s hs
  · exact fi_step_sig1 core arg pk sk p₂ s

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- Every query preserves the reachability invariant. -/
theorem fi_inv_step (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : JStateDSW gp core)
    (hs : fiInv core s) :
    ∀ y ∈ support ((jHandlerDSW core arg pk sk t).run s), fiInv core y.2 := by
  intro y hy
  rcases t with t | t | msg | ⟨ctr, π⟩
  · simp only [jHandlerDSW, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT', liftM_self] at hy
    obtain ⟨x, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    simp only [mem_support_pure_iff] at hy
    subst hy
    exact hs
  · simp only [jHandlerDSW, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplDSW,
      StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
      pure_bind] at hy
    obtain ⟨Is, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    obtain ⟨a, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    simp only [mem_support_pure_iff] at hy
    subst hy
    simp [fiInv]
  · simp only [jHandlerDSW, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplDSW,
      StateT.run_bind, StateT.run_get, pure_bind] at hy
    rcases hp : s.1.hst.pending with _ | ⟨m, W₀⟩
    · simp only [hp, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_get,
        StateT.run_pure, bind_assoc, pure_bind] at hy
      obtain ⟨Opt, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
      obtain ⟨W, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
      simp only [mem_support_pure_iff] at hy
      subst hy
      simp [fiInv]
    · simp only [hp, StateT.run_pure, mem_support_pure_iff] at hy
      subst hy
      exact hs
  · simp only [jHandlerDSW, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplDSW,
      StateT.run_bind, StateT.run_get, pure_bind] at hy
    rcases hp : s.1.hst.pending with _ | ⟨m, W⟩
    · simp only [hp, StateT.run_pure, mem_support_pure_iff] at hy
      subst hy
      exact hs
    · by_cases hc : ctr < gp.params.L
      · by_cases hv : arg.verify ⟨W, m, pk, insts s.1.hst.prep, ctr⟩ π
        · rcases hd : s.2 with _ | _
          · simp only [hp, hc, hv, hd, ite_true, Bool.false_eq_true, ite_false, StateT.run_bind,
              StateT.run_lift, bind_assoc, pure_bind] at hy
            obtain ⟨hit, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
            rcases hit with _ | ⟨c, i, R, digest⟩
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                mem_support_pure_iff] at hy
              subst hy
              simp [fiInv, hp]
            · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
                bind_assoc, pure_bind] at hy
              obtain ⟨I', -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
              obtain ⟨forsSig, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
              obtain ⟨σHT', -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
              simp only [mem_support_pure_iff] at hy
              subst hy
              simp [fiInv]
          · simp only [hp, hc, hv, hd, ite_true, StateT.run_pure, mem_support_pure_iff] at hy
            subst hy
            exact hs
        · simp only [hp, hc, hv, ite_true] at hy
          subst hy
          exact hs
      · simp only [hp, hc, ite_false, StateT.run_pure, mem_support_pure_iff] at hy
        subst hy
        exact hs

/-! ### The initial boot and the experiments -/

/-- The dead-marker joint game's `Boot` with the sampled instances fixed. -/
def fiBootWith (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) :
    StateT (JStateDSW gp core) (OracleComp (romSpec core))
      (HwState gp core × HwStateSW gp core) := do
  let σs ← Vector.ofFnM fun i => do
    let σ ← StateT.lift (htSign core sk Is[i])
    modify fun s => ({ s.1 with ht := s.1.ht ++ [(Is[i], σ)] }, s.2)
    pure σ
  let prep : HwState gp core := Vector.ofFn fun i => ⟨Is[i], σs[i]⟩
  modify fun s => ({ s.1 with hst := ⟨prep, none⟩ }, false)
  return (prep, ⟨prep, none⟩)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
theorem fi_jImpl_boot (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    jImplDSW core arg pk sk (.inl ()) = (do
      let Is ← StateT.lift ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B)
      fiBootWith core sk Is) := rfl

/-- The adversary's run under `B₂`'s composed handler from a freshly prepared state, as a
function of the pre-signatures and of the joint state's other components. -/
noncomputable def fiRunK (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (pk : PublicKeyCore core)
    (sk : SecretKeyCore core) (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (σs : Vector (GeneralHypertree.Signature gp.slh core) gp.params.B)
    (p : (HwStateSW gp core × List (List Byte × SignatureCore gp.params.toParams core) ×
      SeedTable core × ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m) ×
      List (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core)) ×
      Bool) :
    OracleComp (romSpec core) ((List Byte × SignatureCore gp.params.toParams core) ×
      (HwStateSW gp core × ItsrsState core)) :=
  (simulateQ (fiComposed core arg pk sk)
    (adv.main pk (Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core))
      ⟨Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core), none⟩)).run
    (⟨Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core), none⟩,
      (insts (Vector.ofFn fun i => (⟨Is[i], σs[i]⟩ : Prepared gp core)), p.1.2.2.2.1, none))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.toParams.m)] in
/-- **Alignment of the initial states.** The joint game's `Boot` with instances `Is` followed by
the adversary's run projects onto pre-signing `Is` followed by the adversary's run under `B₂`'s
composed handler from the game state `(Is, [], none)`. -/
theorem fi_boot_run_eq (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) :
    Prod.map id (projISW core pk) <$> ((fiBootWith core sk Is).run (jInitSW core, false) >>= fun a =>
        (simulateQ (jHandlerDSW core arg pk sk) (adv.main pk a.1.1 a.1.2)).run a.2) =
      prepareAll core sk Is >>= fun hst₀ =>
        (simulateQ (fiComposed core arg pk sk) (adv.main pk hst₀ ⟨hst₀, none⟩)).run
          (⟨hst₀, none⟩, (Is, [], none)) := by
  simp only [map_bind]
  unfold fiBootWith prepareAll
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
  refine Eq.trans ?_ ((bind_of_map_eq (fi_bootFold_run core sk Is (jInitSW core, false))
      (fiRunK core arg adv pk sk Is)).trans ?_)
  · refine bind_congr fun a => ?_
    rw [map_run_simulateQ_eq_of_query_map_eq_inv' _ _ (fiInv core) (projISW core pk)
      (fi_inv_step core arg pk sk) (fi_step core arg pk sk) _ _ (by simp [fiInv])]
    rfl
  · rw [bind_map_left]
    refine bind_congr fun σs => ?_
    unfold fiRunK
    rw [fi_insts_ofFn]
    rfl

/-- The common body of the two experiments after key generation and the sampling of the initial
instances: pre-sign, run the adversary under `B₂`'s composed handler, hash the candidate, decide
the ITSR win. -/
noncomputable def itsrsBody (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (pksk : PublicKeyCore core × SecretKeyCore core) : OracleComp (romSpec core) Bool := do
  let hst₀ ← prepareAll core pksk.2 Is
  let r ← (simulateQ (fiComposed core arg pksk.1 pksk.2) (adv.main pksk.1 hst₀ ⟨hst₀, none⟩)).run
    (⟨hst₀, none⟩, (Is, [], none))
  let y ← PublicHash.hmsg core r.1.2.randomness pksk.1.pkSeed pksk.1.pkRoot r.1.1
  return decide (ITSRGRC.Wins (hmsgProblem core) r.2.2.2.1 r.1.2.randomness
    (pksk.1.pkSeed, pksk.1.pkRoot, r.1.1) y)

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.toParams.m)] in
/-- **B₂ is faithful (syntactic form).** The ITSR-GRCS experiment with `B₂` samples the initial
instances, generates keys and runs the common body. -/
theorem itsrs_experiment_eq (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) :
    ITSRGRCS.experiment (itsrsReductionPure core arg adv) = (do
      let Is ← (liftM ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B) :
        OracleComp (romSpec core) _)
      let pksk ← keygen core
      itsrsBody core arg adv Is pksk) := by
  unfold ITSRGRCS.experiment itsrsBody
  simp only [ITSRGRC.samplePrepared, itsrsReductionPure, simulateQ_bind, simulateQ_pure,
    simulateQ_add_embed, QueryImpl.passthrough_add, simulateQ_liftTarget, simulateQ_id',
    StateT.run_bind, StateT.run_pure, liftM_run_StateT', monadLift_self, bind_assoc, pure_bind]
  refine bind_congr fun Is => bind_congr fun pksk => bind_congr fun hst₀ => ?_
  rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT]
  simp only [fiComposed, QueryImpl.passthrough_add, bind_map_left, hmsgProblem_hash]

/-- The dead-marker joint game's body after key generation and the sampling of the initial
instances. -/
noncomputable def jointBodyD (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (pksk : PublicKeyCore core × SecretKeyCore core) : OracleComp (romSpec core) Bool := do
  let a ← (fiBootWith core pksk.2 Is).run (jInitSW core, false)
  let r ← (simulateQ (jHandlerDSW core arg pksk.1 pksk.2) (adv.main pksk.1 a.1.1 a.1.2)).run a.2
  let digest ← PublicHash.hmsg core r.1.2.randomness pksk.1.pkSeed pksk.1.pkRoot r.1.1
  let v ← forsHtVerify core pksk.1 (splitDigest gp.params.toParams digest).forsInstance
    (splitDigest gp.params.toParams digest).md r.1.2.fors r.1.2.hypertree
  return (winBitsSW core pksk.1 r.2.1 r.1.1 r.1.2 digest v).2.1

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
@[simp] lemma jHandlerDSW_inr (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (hwSpecSW (gp := gp) core (Pf := Pf)).Domain) :
    jHandlerDSW core arg pk sk (.inr t) = jImplDSW core arg pk sk t := rfl

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The ITSR marginal of the dead-marker joint game: key generation, then the initial instances,
then the joint body. -/
theorem joint_itsrs_eq (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) :
    (fun b : Bool × Bool × Bool => b.2.1) <$> jointExperimentDSW core arg adv = (do
      let pksk ← keygen core
      let Is ← (liftM ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B) :
        OracleComp (romSpec core) _)
      jointBodyD core arg adv Is pksk) := by
  unfold jointExperimentDSW jointBodyD
  simp only [map_bind, map_pure, withBootPure, simulateQ_bind, simulateQ_spec_query, jHandlerDSW_inr,
    fi_jImpl_boot, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  rfl

/-- The tail of the joint body, as a function of the projected state. -/
noncomputable def tailJD (pk : PublicKeyCore core)
    (out : List Byte × SignatureCore gp.params.toParams core)
    (p : HwStateSW gp core × ItsrsState core) : OracleComp (romSpec core) Bool := do
  let digest ← PublicHash.hmsg core out.2.randomness pk.pkSeed pk.pkRoot out.1
  let _v ← forsHtVerify core pk (splitDigest gp.params.toParams digest).forsInstance
    (splitDigest gp.params.toParams digest).md out.2.fors out.2.hypertree
  return decide (ITSRGRC.Wins (hmsgProblem core) p.2.2.1 out.2.randomness
    (hmsgInputOf core pk out.1) digest)

open MeasureTheory in
/-- For fixed keys and initial instances, the two bodies have the same output distribution: the
joint body is the ITSR-GRCS body with a dead verification. -/
theorem fi_body_evalDist_eq (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B)
    (pksk : PublicKeyCore core × SecretKeyCore core) (c : (hashSpec core).QueryCache) :
    𝒟[(simulateQ (hashSpec core).romImpl (itsrsBody core arg adv Is pksk)).run' c] =
      𝒟[(simulateQ (hashSpec core).romImpl (jointBodyD core arg adv Is pksk)).run' c] := by
  have hJ : jointBodyD core arg adv Is pksk =
      ((fiBootWith core pksk.2 Is).run (jInitSW core, false) >>= fun a =>
        (simulateQ (jHandlerDSW core arg pksk.1 pksk.2) (adv.main pksk.1 a.1.1 a.1.2)).run a.2) >>=
          fun r => tailJD core pksk.1 r.1 (projISW core pksk.1 r.2) := by
    unfold jointBodyD tailJD
    simp only [bind_assoc]
    rfl
  rw [hJ, bind_of_map_eq (fi_boot_run_eq core arg adv pksk.1 pksk.2 Is) (tailJD core pksk.1)]
  unfold itsrsBody tailJD
  simp only [bind_assoc]
  refine evalDist_run'_bind_congr (β := Bool) _ _ _ _ (fun hst₀ c => ?_) c
  refine evalDist_run'_bind_congr (β := Bool) _ _ _ _ (fun r c => ?_) c
  refine evalDist_run'_bind_congr (β := Bool) _ _ _ _ (fun digest c => ?_) c
  exact (evalDist_run'_dead_tail _ _ _ _).symm

open MeasureTheory in
/-- **B₂ is faithful.** The ITSR-GRCS advantage of `B₂` is the probability of the ITSR win bit
of the dead-marker joint game. -/
theorem itsrs_advantage_eq (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (cini : (hashSpec core).QueryCache) :
    ITSRGRCS.advantage (romRuntime core cini) (itsrsReductionPure core arg adv) =
      (romRuntime core cini).evalDist (jointExperimentDSW core arg adv) {b | b.2.1 = true} := by
  unfold ITSRGRCS.advantage romRuntime
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  have hset : ({b | b.2.1 = true} : Set (Bool × Bool × Bool)) =
      (fun b : Bool × Bool × Bool => b.2.1) ⁻¹' {true} := rfl
  have hmap := evalDist_map_apply_of_discrete (m := ProbComp)
    ((simulateQ (hashSpec core).romImpl (jointExperimentDSW core arg adv)).run' cini)
    (fun b : Bool × Bool × Bool => b.2.1) (s := {true}) MeasurableSet.of_discrete
  rw [hset, ← hmap]
  congr 1
  rw [show (fun b : Bool × Bool × Bool => b.2.1) <$>
      (simulateQ (hashSpec core).romImpl (jointExperimentDSW core arg adv)).run' cini =
      (simulateQ (hashSpec core).romImpl
        ((fun b : Bool × Bool × Bool => b.2.1) <$> jointExperimentDSW core arg adv)).run' cini by
    simp [StateT.run'_eq, Functor.map_map]]
  rw [itsrs_experiment_eq, joint_itsrs_eq]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  rw [OracleComp.evalDist_bind_bind_swap]
  refine evalDist_bind_congr _ _ _ fun pc => ?_
  refine evalDist_bind_congr _ _ _ fun Is => ?_
  simpa only [StateT.run'_eq] using fi_body_evalDist_eq core arg adv Is pc.1 pc.2

end SphincsG.SW.Proof
