import SphincsG.HW.Proof.Common

/-!
# The PRF hop: B₁'s two worlds

`prfReduction adv` runs the forgery game with the grind seed obtained from its function oracle.

* In the **real** world the oracle is `PRF_msg(k, ·)` for a uniform key `k`. Answering it by the
  pure evaluation (`collapse k`) turns B₁'s game into the forgery game of the scheme whose secret
  PRF key is `k` (`schemeWithKey k`); since the real scheme samples its own PRF key uniformly, the
  two are the same distribution (`real_eq_forge`).
* In the **ideal** world the oracle is a lazily sampled random function; that is exactly the seed
  table of the joint game `J`, whose forge marginal B₁'s ideal world therefore equals
  (`ideal_eq_joint`).

Together with `Measure.apply_true_le_add_boolDist` this gives the PRF hop
`forgeAdvantage ≤ prfAdvantage (B₁ adv) + Pr[J forges]`.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.Proof

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The random-oracle handler of the scheme's world. -/
noncomputable abbrev Hrom :
    QueryImpl (romSpec core) (StateT (hashSpec core).QueryCache ProbComp) :=
  (hashSpec core).romImpl

/-- Answer function-oracle queries by the real PRF under key `k`, pass everything else through. -/
def collapse (k : core.SkPrf) :
    QueryImpl (romSpec core + prfSpec core) (OracleComp (romSpec core)) :=
  HAdd.hAdd (QueryImpl.id' (romSpec core))
    (fun d : core.Opt × List Byte => (pure (core.prfW k d.1 d.2) : OracleComp (romSpec core) core.W))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma collapse_inl (k : core.SkPrf) (t : (romSpec core).Domain) :
    collapse core k (.inl t) = QueryImpl.id' (romSpec core) t := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma collapse_inr (k : core.SkPrf) (d : core.Opt × List Byte) :
    collapse core k (.inr d) = pure (core.prfW k d.1 d.2) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Collapsing leaves embedded scheme-world programs unchanged. -/
@[simp] theorem simulateQ_collapse_embed (k : core.SkPrf) {α : Type}
    (x : OracleComp (romSpec core) α) :
    simulateQ (collapse core k) (embed core (prfSpec core) x) = x := by
  unfold embed
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' (spec := romSpec core) x]
  congr 1

/-- Key generation with a fixed PRF key `k` (the sample it replaces is kept, unused, so that the
sampling structure matches the scheme's key generation). -/
def keygenWithKey (k : core.SkPrf) :
    OracleComp (romSpec core) (PublicKeyCore core × SecretKeyCore core) := do
  let skSeed ← $ᵗ core.SkSeed
  let _ ← $ᵗ core.SkPrf
  let pkSeed ← $ᵗ core.PkSeed
  GeneralScheme.keygenInternalM gp.slh core skSeed k pkSeed

/-- The scheme with the PRF key fixed to `k`. -/
def schemeWithKey (k : core.SkPrf) :
    WSHS (OracleComp (romSpec core)) (List Byte) (PublicKeyCore core) (SecretKeyCore core)
      (HwState gp core) (SignatureCore gp.params.toParams core) where
  keygen := keygenWithKey core k
  boot := boot core
  signAndUpdate := signAndUpdate core
  verify := verify core

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeWithKey_keygen (k : core.SkPrf) :
    (schemeWithKey core k).keygen = keygenWithKey core k := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeWithKey_boot (k : core.SkPrf) (sk : SecretKeyCore core) :
    (schemeWithKey core k).boot sk = boot core sk := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeWithKey_verify (k : core.SkPrf) (pk : PublicKeyCore core) (msg : List Byte)
    (σ : SignatureCore gp.params.toParams core) :
    (schemeWithKey core k).verify pk msg σ = verify core pk msg σ := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeOracleSeed_keygen :
    (schemeOracleSeed core).keygen = embed core (prfSpec core) (keygen core) := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeOracleSeed_boot (sk : SecretKeyCore core) :
    (schemeOracleSeed core).boot sk = embed core (prfSpec core) (boot core sk) := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeOracleSeed_verify (pk : PublicKeyCore core) (msg : List Byte)
    (σ : SignatureCore gp.params.toParams core) :
    (schemeOracleSeed core).verify pk msg σ = embed core (prfSpec core) (verify core pk msg σ) :=
  rfl

omit [SampleableType core.SkSeed] [SampleableType core.PkSeed] in
/-- The composed real-world handler of B₁ is the ROM handler after collapsing the function
oracle. -/
theorem composeStateT_prfSim_real (k : core.SkPrf) :
    composeStateT (prfSimImpl core) ((prfMsg core).prfRealQueryImpl k) =
      Hrom core ∘ₛ collapse core k := by
  funext t
  rcases t with (n | h) | d <;> apply StateT.ext <;> intro c
  · simp only [composeStateT_run, prfSimImpl, collapse_inl, QueryImpl.compose, StateT.run_lift,
      simulateQ_bind, simulateQ_spec_query, PRFScheme.prfRealQueryImpl,
      QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply,unifFwdImpl, liftM_run_StateT', monadLift_self,
      simulateQ_pure]
    rfl
  · simp only [composeStateT_run, prfSimImpl, StateT.run_mk]
    rw [PRFScheme.simulateQ_prfRealQueryImpl_liftComp]
    simp only [QueryImpl.compose, collapse_inl, QueryImpl.id'_apply, simulateQ_spec_query,
      OracleSpec.romImpl_apply_inr]
  · simp only [composeStateT_run, prfSimImpl, collapse_inr, QueryImpl.compose, StateT.run_lift,
      simulateQ_bind, simulateQ_spec_query, PRFScheme.prfRealQueryImpl_apply_inr, pure_bind,
      simulateQ_pure, StateT.run_pure, prfMsg]

/-- **R1.** B₁'s real world is the collapsed game under the ROM handler. -/
theorem real_eq_collapse (k : core.SkPrf) (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    simulateQ ((prfMsg core).prfRealQueryImpl k) (prfReduction core adv) =
      (simulateQ (Hrom core) (simulateQ (collapse core k) (prfWorldGame core adv))).run' ∅ := by
  unfold prfReduction
  rw [StateT.run'_eq, simulateQ_map, simulateQ_run_simulateQ, composeStateT_prfSim_real,
    ← QueryImpl.simulateQ_compose, StateT.run'_eq]

/-! ### R2: collapsing the function oracle gives the keyed scheme -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `boot` does not read the PRF key. -/
theorem boot_skPrf_irrel (a : core.SkSeed) (b b' : core.SkPrf) (c : core.PkSeed) (d : core.Y) :
    (boot core ⟨a, b, c, d⟩ : OracleComp (romSpec core) _) = boot core ⟨a, b', c, d⟩ := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `signFromSeed` does not read the PRF key. -/
theorem signFromSeed_skPrf_irrel (a : core.SkSeed) (b b' : core.SkPrf) (c : core.PkSeed)
    (d : core.Y) (hst : HwState gp core) (msg : List Byte) (W : core.W) :
    (signFromSeed core ⟨a, b, c, d⟩ hst msg W : OracleComp (romSpec core) _) =
      signFromSeed core ⟨a, b', c, d⟩ hst msg W := rfl

/-- The query map of `embedHw`. -/
def hwMap {κ : Type} (X : OracleSpec κ) :
    QueryImpl (romSpec core + hwSpec' core) (OracleComp ((romSpec core + X) + hwSpec' core)) :=
  fun t => match t with
    | .inl t => liftM (((romSpec core + X) + hwSpec' core).query (.inl (.inl t)))
    | .inr t => liftM (((romSpec core + X) + hwSpec' core).query (.inr t))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem embedHw_eq {κ : Type} (X : OracleSpec κ) {α : Type}
    (oa : OracleComp (romSpec core + hwSpec' core) α) :
    embedHw core X oa = simulateQ (hwMap core X) oa := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- Collapsing the function oracle in B₁'s hardware handler gives the keyed scheme's hardware
handler. -/
theorem collapsedHw_eq (k : core.SkPrf) (a : core.SkSeed) (b : core.SkPrf) (c : core.PkSeed)
    (d : core.Y) :
    composeStateT ((prfWorldSpec core).passthrough +
        WSHS.hwOracles (schemeOracleSeed core) ⟨a, b, c, d⟩) (collapse core k) ∘ₛ
      hwMap core (prfSpec core) =
    (romSpec core).passthrough + WSHS.hwOracles (schemeWithKey core k) ⟨a, k, c, d⟩ := by
  funext t
  rcases t with t | ⟨⟩ | msg <;> apply StateT.ext <;> intro s
  · simp only [QueryImpl.compose, hwMap, simulateQ_spec_query, composeStateT_run,
      QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', simulateQ_bind, simulateQ_spec_query, collapse_inl,
      simulateQ_pure, monadLift_self]
    rfl
  · simp only [QueryImpl.compose, hwMap, simulateQ_spec_query, composeStateT_run,
      QueryImpl.passthrough_add, QueryImpl.add_apply_inr, WSHS.hwOracles, schemeOracleSeed,
      schemeWithKey, StateT.run_bind, StateT.run_modify, StateT.run_pure, liftM_run_StateT',
      simulateQ_bind, simulateQ_pure, simulateQ_collapse_embed, monadLift_self, bind_assoc,
      pure_bind, boot_skPrf_irrel core a b k c d]
  · simp only [QueryImpl.compose, hwMap, simulateQ_spec_query, composeStateT_run,
      QueryImpl.passthrough_add, QueryImpl.add_apply_inr, WSHS.hwOracles, schemeOracleSeed,
      schemeWithKey, signAndUpdate, signAndUpdateWith, seedOracle, seedPrf, StateT.run_bind,
      StateT.run_get,liftM_run_StateT', simulateQ_bind,simulateQ_spec_query, simulateQ_collapse_embed, collapse_inr,
      monadLift_self, bind_assoc, pure_bind, signFromSeed_skPrf_irrel core a b k c d]
    refine bind_congr fun Opt => ?_
    refine bind_congr fun r => ?_
    rcases r with _ | ⟨σ, hst'⟩ <;> simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- **R2.** B₁'s game with the function oracle answered by `PRF_msg(k, ·)` is the forgery game
of the keyed scheme. -/
theorem collapse_prfWorldGame (k : core.SkPrf)
    (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    simulateQ (collapse core k) (prfWorldGame core adv) =
      WSHS.forgeExperiment (scheme := schemeWithKey core k) ⟨adv.main⟩ := by
  unfold prfWorldGame WSHS.forgeExperiment WSHS.runWithHwOracles
  simp only [schemeOracleSeed_keygen, schemeOracleSeed_boot, schemeOracleSeed_verify,
    schemeWithKey_keygen, schemeWithKey_boot, schemeWithKey_verify, keygen, keygenWithKey,
    simulateQ_bind, simulateQ_pure, simulateQ_collapse_embed, bind_assoc, pure_bind,
    GeneralScheme.keygenInternalM]
  refine bind_congr fun skSeed => ?_
  refine bind_congr fun skPrf => ?_
  refine bind_congr fun pkSeed => ?_
  refine bind_congr fun root => ?_
  simp only [embedHw_eq, boot_skPrf_irrel core skSeed skPrf k pkSeed root]
  refine bind_congr fun hst₀ => ?_
  rw [simulateQ_run_simulateQ, ← QueryImpl.simulateQ_compose]
  rw [collapsedHw_eq core k skSeed skPrf pkSeed root]

/-! ### R3 and E1: the real world is the forgery game -/

open MeasureTheory in
/-- **R3.** Sampling the PRF key outside and running the keyed scheme is the forgery game of the
scheme (which samples its PRF key inside key generation). -/
theorem evalDist_keyed_eq_forge (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    𝒟[($ᵗ core.SkPrf : ProbComp core.SkPrf) >>= fun k =>
        (simulateQ (Hrom core) (WSHS.forgeExperiment (scheme := schemeWithKey core k)
          ⟨adv.main⟩)).run' ∅] =
      𝒟[(simulateQ (Hrom core) (WSHS.forgeExperiment adv)).run' ∅] := by
  unfold WSHS.forgeExperiment
  simp only [schemeWithKey_keygen, schemeWithKey_boot, schemeWithKey_verify, keygenWithKey,
    keygen, romScheme, scheme, simulateQ_bind, bind_assoc, roSim.run'_liftM_bind]
  rw [OracleComp.evalDist_bind_bind_swap]
  refine evalDist_bind_congr _ _ _ fun skSeed => ?_
  refine evalDist_bind_congr _ _ _ fun k => ?_
  exact OracleComp.evalDist_bind_const _ _

open MeasureTheory in
/-- **E1.** B₁'s real-world success probability is the forgery advantage. -/
theorem prfReal_eq_forgeAdvantage (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    𝒟[(prfMsg core).prfRealExperiment (prfReduction core adv)] {true} =
      WSHS.forgeAdvantage (runtime core) adv := by
  unfold PRFScheme.prfRealExperiment WSHS.forgeAdvantage runtime
  rw [ProbCompRuntime.rom_evalDist]
  simp only [real_eq_collapse, collapse_prfWorldGame]
  have h := evalDist_keyed_eq_forge core adv
  simp only [prfMsg]
  rw [h]

end SphincsG.Proof
