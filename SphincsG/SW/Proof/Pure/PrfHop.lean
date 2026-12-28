import SphincsG.SW.Proof.Pure.Common
import SphincsG.HW.Proof.PrfHop

/-!
# The PRF hop (software-assisted): B₁'s real world

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

Port of the hardware-only `SphincsG.HW.Proof.PrfHop` to the three-oracle protocol. The
reduction `prfReductionPure core arg adv` runs the forgery game of the **hybrid** scheme with the
grind seed obtained from its function oracle.

* In the **real** world the oracle is `PRF_msg(k, ·)` for a uniform key `k`. Answering it by the
  pure evaluation (`collapse k`, reused from the hardware-only development) turns B₁'s game into
  the forgery game of the hybrid scheme whose secret PRF key is `k` (`schemeWithKeySW k`); since
  the hybrid scheme samples its own PRF key uniformly, the two are the same distribution
  (`prfReal_eq_forgeAdvantageHyb`).
* The ideal world is treated in `SphincsG.SW.Proof.Pure.PrfIdeal`.

The generic pieces (`Hrom`, `collapse`, `keygenWithKey`, `composeStateT_prfSim_real`) are reused
verbatim from the hardware-only development; only the hardware handler (three oracles) and the
scheme-specific "does not read `sk.prf`" facts are new.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-! ### The keyed hybrid scheme and the field lemmas -/

/-- The hybrid scheme with the PRF key fixed to `k`. -/
def schemeWithKeySW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (k : core.SkPrf) :
    WSSHS (OracleComp (romSpec core)) (List Byte) (PublicKeyCore core) (SecretKeyCore core)
      (SignatureCore gp.params.toParams core) (HwStateSW gp core) (HwState gp core)
      (SwState gp core) (Session gp core) core.W (ℕ × Pf) (Msg₃ gp core) :=
  { schemeHybPure core arg with keygen := keygenWithKey core k }

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeWithKeySW_keygen
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (k : core.SkPrf) :
    (schemeWithKeySW core arg k).keygen = keygenWithKey core k := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeWithKeySW_hwBoot
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (k : core.SkPrf)
    (sk : SecretKeyCore core) :
    (schemeWithKeySW core arg k).hwBoot sk = hwBoot core sk := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeWithKeySW_hwSign₀
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (k : core.SkPrf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (msg : List Byte) :
    (schemeWithKeySW core arg k).hwSign₀ sk hst msg = hwSign₀ core sk hst msg := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeWithKeySW_hwSign₁
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (k : core.SkPrf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    (schemeWithKeySW core arg k).hwSign₁ sk hst p₂ = hwSign₁HybridPure core arg sk hst p₂ := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeWithKeySW_verify
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (k : core.SkPrf)
    (pk : PublicKeyCore core) (msg : List Byte) (σ : SignatureCore gp.params.toParams core) :
    (schemeWithKeySW core arg k).verify pk msg σ = verify core pk msg σ := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeHybPure_keygenSW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) :
    (schemeHybPure core arg).keygen = keygen core := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeHybPure_hwBootSW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    (schemeHybPure core arg).hwBoot sk = hwBoot core sk := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeHybPure_hwSign₀SW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (msg : List Byte) :
    (schemeHybPure core arg).hwSign₀ sk hst msg = hwSign₀ core sk hst msg := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeHybPure_hwSign₁SW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    (schemeHybPure core arg).hwSign₁ sk hst p₂ = hwSign₁HybridPure core arg sk hst p₂ := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeHybPure_verifySW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (msg : List Byte) (σ : SignatureCore gp.params.toParams core) :
    (schemeHybPure core arg).verify pk msg σ = verify core pk msg σ := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma prfOS_keygen
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) :
    (schemeOracleSeedPure core arg).keygen = embed core (prfSpec core) (keygen core) := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma prfOS_hwBoot
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    (schemeOracleSeedPure core arg).hwBoot sk = embed core (prfSpec core) (hwBoot core sk) := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma prfOS_hwSign₀
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (msg : List Byte) :
    (schemeOracleSeedPure core arg).hwSign₀ sk hst msg =
      hwSign₀With core (fun msg => seedOracle core msg) sk hst msg := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma prfOS_hwSign₁
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    (schemeOracleSeedPure core arg).hwSign₁ sk hst p₂ =
      embed core (prfSpec core) (hwSign₁HybridPure core arg sk hst p₂) := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma prfOS_verify
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (msg : List Byte) (σ : SignatureCore gp.params.toParams core) :
    (schemeOracleSeedPure core arg).verify pk msg σ =
      embed core (prfSpec core) (verify core pk msg σ) := rfl

/-! ### R1: the real world is the collapsed game under the ROM handler -/

/-- **R1.** B₁'s real world is the collapsed game under the ROM handler. -/
theorem prfReal_eq_collapseSW (k : core.SkPrf)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (c : (hashSpec core).QueryCache) :
    simulateQ ((prfMsg core).prfRealQueryImpl k) (prfReductionPure core arg adv c) =
      (simulateQ (Hrom core) (simulateQ (collapse core k) (prfWorldGamePure core arg adv))).run' c := by
  unfold prfReductionPure
  rw [StateT.run'_eq, simulateQ_map, simulateQ_run_simulateQ, composeStateT_prfSim_real,
    ← QueryImpl.simulateQ_compose, StateT.run'_eq]

/-! ### R2: collapsing the function oracle gives the keyed hybrid scheme -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `hwBoot` does not read the PRF key. -/
theorem hwBoot_skPrf_irrelSW (a : core.SkSeed) (b b' : core.SkPrf) (c : core.PkSeed)
    (d : core.Y) :
    (hwBoot core ⟨a, b, c, d⟩ : OracleComp (romSpec core) _) = hwBoot core ⟨a, b', c, d⟩ := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `hwSign₁HybridPure` does not read the PRF key. -/
theorem hwSign₁HybridPure_skPrf_irrelSW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (a : core.SkSeed) (b b' : core.SkPrf) (c : core.PkSeed) (d : core.Y)
    (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    (hwSign₁HybridPure core arg ⟨a, b, c, d⟩ hst p₂ : OracleComp (romSpec core) _) =
      hwSign₁HybridPure core arg ⟨a, b', c, d⟩ hst p₂ := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Collapsing the function oracle in the oracle-seeded first move gives the scheme's first move
under key `k`. -/
theorem collapse_hwSign₀SW (k : core.SkPrf) (a : core.SkSeed) (b : core.SkPrf)
    (c : core.PkSeed) (d : core.Y) (hst : HwStateSW gp core) (msg : List Byte) :
    simulateQ (collapse core k)
        (hwSign₀With core (fun msg => seedOracle core msg) ⟨a, b, c, d⟩ hst msg) =
      hwSign₀ core ⟨a, k, c, d⟩ hst msg := by
  unfold hwSign₀ hwSign₀With seedOracle seedPrf
  rcases hst.pending with _ | ⟨m, W⟩
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_collapse_embed, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, collapse_inr, bind_assoc,
      pure_bind]
  · simp

/-- The query map of `embedHwSW`. -/
def hwMapSW {κ : Type} (X : OracleSpec κ) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (OracleComp ((romSpec core + X) + hwSpecSW (gp := gp) core (Pf := Pf))) :=
  fun t => match t with
    | .inl t => liftM (((romSpec core + X) + hwSpecSW (gp := gp) core (Pf := Pf)).query
        (.inl (.inl t)))
    | .inr t => liftM (((romSpec core + X) + hwSpecSW (gp := gp) core (Pf := Pf)).query (.inr t))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem embedHwSW_eq {κ : Type} (X : OracleSpec κ) {α : Type}
    (oa : OracleComp (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)) α) :
    embedHwSW core X oa = simulateQ (hwMapSW core X) oa := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- Collapsing the function oracle in B₁'s hardware handler gives the keyed hybrid scheme's
hardware handler. -/
theorem collapsedHwSW_eq (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (k : core.SkPrf) (a : core.SkSeed) (b : core.SkPrf) (c : core.PkSeed) (d : core.Y) :
    composeStateT ((prfWorldSpec core).passthrough +
        WSSHS.hwOracles (schemeOracleSeedPure core arg) ⟨a, b, c, d⟩) (collapse core k) ∘ₛ
      hwMapSW core (prfSpec core) =
    (romSpec core).passthrough + WSSHS.hwOracles (schemeWithKeySW core arg k) ⟨a, k, c, d⟩ := by
  funext t
  rcases t with t | ⟨⟩ | msg | p₂ <;> apply StateT.ext <;> intro s
  · simp only [QueryImpl.compose, hwMapSW, simulateQ_spec_query, composeStateT_run,
      QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', simulateQ_bind, simulateQ_spec_query, collapse_inl,
      simulateQ_pure, monadLift_self]
    rfl
  · simp only [QueryImpl.compose, hwMapSW, simulateQ_spec_query, composeStateT_run,
      QueryImpl.passthrough_add, QueryImpl.add_apply_inr, WSSHS.hwOracles, prfOS_hwBoot,
      schemeWithKeySW_hwBoot, StateT.run_bind, StateT.run_modify, StateT.run_pure,
      liftM_run_StateT', simulateQ_bind, simulateQ_pure, simulateQ_collapse_embed, monadLift_self,
      bind_assoc, pure_bind, hwBoot_skPrf_irrelSW core a b k c d]
  · simp only [QueryImpl.compose, hwMapSW, simulateQ_spec_query, composeStateT_run,
      QueryImpl.passthrough_add, QueryImpl.add_apply_inr, WSSHS.hwOracles, prfOS_hwSign₀,
      schemeWithKeySW_hwSign₀, StateT.run_bind, StateT.run_get, liftM_run_StateT',
      simulateQ_bind, monadLift_self, bind_assoc, pure_bind, collapse_hwSign₀SW core k a b c d]
    refine bind_congr fun r => ?_
    rcases r with _ | ⟨W, hst'⟩ <;> simp
  · simp only [QueryImpl.compose, hwMapSW, simulateQ_spec_query, composeStateT_run,
      QueryImpl.passthrough_add, QueryImpl.add_apply_inr, WSSHS.hwOracles, prfOS_hwSign₁,
      schemeWithKeySW_hwSign₁, StateT.run_bind, StateT.run_get, liftM_run_StateT',
      simulateQ_bind, simulateQ_collapse_embed, monadLift_self, bind_assoc, pure_bind,
      hwSign₁HybridPure_skPrf_irrelSW core arg a b k c d]
    refine bind_congr fun r => ?_
    rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- **R2.** B₁'s game with the function oracle answered by `PRF_msg(k, ·)` is the forgery game
of the keyed hybrid scheme. -/
theorem collapse_prfWorldGamePure (k : core.SkPrf)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) :
    simulateQ (collapse core k) (prfWorldGamePure core arg adv) =
      WSSHS.forgeExperiment (scheme := schemeWithKeySW core arg k) ⟨adv.main⟩ := by
  unfold prfWorldGamePure WSSHS.forgeExperiment WSSHS.runWithHwOracles
  simp only [prfOS_keygen, prfOS_hwBoot, prfOS_verify, schemeWithKeySW_keygen,
    schemeWithKeySW_hwBoot, schemeWithKeySW_verify, keygen, keygenWithKey, simulateQ_bind,
    simulateQ_pure, simulateQ_collapse_embed, bind_assoc, pure_bind,
    GeneralScheme.keygenInternalM]
  refine bind_congr fun skSeed => ?_
  refine bind_congr fun skPrf => ?_
  refine bind_congr fun pkSeed => ?_
  refine bind_congr fun root => ?_
  simp only [embedHwSW_eq, hwBoot_skPrf_irrelSW core skSeed skPrf k pkSeed root]
  refine bind_congr fun r₀ => ?_
  rcases r₀ with ⟨bm, hst₀⟩
  dsimp only
  rw [simulateQ_run_simulateQ, ← QueryImpl.simulateQ_compose]
  rw [collapsedHwSW_eq core arg k skSeed skPrf pkSeed root]

/-! ### R3 and E1: the real world is the forgery game of the hybrid scheme -/

open MeasureTheory in
/-- **R3.** Sampling the PRF key outside and running the keyed hybrid scheme is the forgery game
of the hybrid scheme (which samples its PRF key inside key generation). -/
theorem evalDist_keyed_eq_forgeSW
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (c : (hashSpec core).QueryCache) :
    𝒟[($ᵗ core.SkPrf : ProbComp core.SkPrf) >>= fun k =>
        (simulateQ (Hrom core) (WSSHS.forgeExperiment (scheme := schemeWithKeySW core arg k)
          ⟨adv.main⟩)).run' c] =
      𝒟[(simulateQ (Hrom core) (WSSHS.forgeExperiment (scheme := schemeHybPure core arg)
        ⟨adv.main⟩)).run' c] := by
  unfold WSSHS.forgeExperiment
  simp only [schemeWithKeySW_keygen, schemeWithKeySW_hwBoot, schemeWithKeySW_verify,
    schemeHybPure_keygenSW, schemeHybPure_hwBootSW, schemeHybPure_verifySW, keygenWithKey, keygen,
    simulateQ_bind, bind_assoc, roSim.run'_liftM_bind]
  rw [OracleComp.evalDist_bind_bind_swap]
  refine evalDist_bind_congr _ _ _ fun skSeed => ?_
  refine evalDist_bind_congr _ _ _ fun k => ?_
  exact OracleComp.evalDist_bind_const _ _

open MeasureTheory in
/-- **E1.** B₁'s real-world success probability is the forgery advantage against the hybrid
scheme. -/
theorem prfReal_eq_forgeAdvantageHyb
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (c : (hashSpec core).QueryCache) :
    𝒟[(prfMsg core).prfRealExperiment (prfReductionPure core arg adv c)] {true} =
      WSSHS.forgeAdvantage (romRuntime core c) (scheme := schemeHybPure core arg) ⟨adv.main⟩ := by
  unfold PRFScheme.prfRealExperiment WSSHS.forgeAdvantage romRuntime
  rw [ProbCompRuntime.rom_evalDist]
  simp only [prfReal_eq_collapseSW, collapse_prfWorldGamePure]
  have h := evalDist_keyed_eq_forgeSW core arg adv c
  simp only [prfMsg]
  rw [h]

end SphincsG.SW.Proof
