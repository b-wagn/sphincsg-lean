import SphincsG.HW.Proof.PrfIdeal
import SphincsG.HW.Proof.Correctness
import SphincsG.HW.Proof.QueryBounds.Reductions
import SphincsG.HW.Statements.Correctness

/-!
# Correctness bound, step 1: the PRF hop to the table world

The abort probability of the real scheme is compared with the abort probability of the scheme
whose grind seeds come from a lazily sampled random function (the *table world*), exactly as the
security proof's PRF hop (`PrfHop.lean`, `PrfIdeal.lean`) does for the forgery game:

* `prfCorrReduction msgs` runs the abort-free experiment of `schemeOracleSeed` with the scheme's
  hash oracles simulated lazily, and outputs the abort bit.
* Real world: answering the function oracle by `PRF_msg(k, ·)` gives the abort-free experiment of
  `schemeWithKey k`; sampling `k` outside is the scheme's own key generation
  (`prfReal_eq_abortProbability`).
* Ideal world: the lazily sampled function is the seed table, kept as explicit state in the
  scheme's world (`tableAbortFree`, `prfIdeal_eq_tableAbort`).

`Measure.apply_true_le_add_boolDist` then gives
`abortProbability ≤ prfAdvantage (prfCorrReduction msgs) + tableAbortProbability msgs`
(`abortProbability_le_table`). The file also proves the query bound of the distinguisher: one
function query per message (`prfCorrReduction_queryBound`).
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### The two worlds of the distinguisher, for an arbitrary program -/

omit [SampleableType core.SkSeed] [SampleableType core.PkSeed] in
/-- The real world of a distinguisher of the form `(simulateQ prfSimImpl x).run' ∅` is the
collapsed program under the ROM handler (generalizes `real_eq_collapse`). -/
theorem prfReal_prfSim_eq (k : core.SkPrf) (x : OracleComp (prfWorldSpec core) Bool) :
    simulateQ ((prfMsg core).prfRealQueryImpl k) ((simulateQ (prfSimImpl core) x).run' ∅) =
      (simulateQ (Hrom core) (simulateQ (collapse core k) x)).run' ∅ := by
  rw [StateT.run'_eq, simulateQ_map, simulateQ_run_simulateQ, composeStateT_prfSim_real,
    ← QueryImpl.simulateQ_compose, StateT.run'_eq]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The ideal world of a distinguisher of the form `(simulateQ prfSimImpl x).run' ∅` is the ROM
run of the program with the seed table as explicit state (generalizes `ideal_eq_mid`). -/
theorem prfIdeal_prfSim_eq (x : OracleComp (prfWorldSpec core) Bool) :
    PRFScheme.prfIdealExperiment ((simulateQ (prfSimImpl core) x).run' ∅) =
      (simulateQ (Hrom core) ((simulateQ (tableImpl core) x).run' ∅)).run' ∅ := by
  unfold PRFScheme.prfIdealExperiment
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map]
  rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, Hideal_run_eq]
  simp only [Functor.map_map]

/-! ### Real world: the keyed scheme -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeOracleSeed_signAndUpdate (sk : SecretKeyCore core) (hst : HwState gp core)
    (msg : List Byte) :
    (schemeOracleSeed core).signAndUpdate sk hst msg =
      seedOracle core msg >>= fun W => embed core (prfSpec core) (signFromSeed core sk hst msg W) :=
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeWithKey_signAndUpdate (k : core.SkPrf) (sk : SecretKeyCore core)
    (hst : HwState gp core) (msg : List Byte) :
    (schemeWithKey core k).signAndUpdate sk hst msg = signAndUpdate core sk hst msg := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- Collapsing the function oracle turns `signAll` of the oracle-seeded scheme into `signAll` of
the keyed scheme. -/
theorem collapse_signAll (k : core.SkPrf) (a : core.SkSeed) (b : core.SkPrf) (c : core.PkSeed)
    (d : core.Y) (hst : HwState gp core) (msgs : List (List Byte)) :
    simulateQ (collapse core k) ((schemeOracleSeed core).signAll ⟨a, b, c, d⟩ hst msgs) =
      (schemeWithKey core k).signAll ⟨a, k, c, d⟩ hst msgs := by
  induction msgs generalizing hst with
  | nil => simp [WSHS.signAll]
  | cons msg msgs ih =>
      simp only [WSHS.signAll, schemeOracleSeed_signAndUpdate, schemeWithKey_signAndUpdate,
        seedOracle, signAndUpdate, signAndUpdateWith, seedPrf, simulateQ_bind,
        simulateQ_spec_query, simulateQ_collapse_embed, collapse_inr, bind_assoc, pure_bind,
        signFromSeed_skPrf_irrel core a b k c d]
      refine bind_congr fun Opt => ?_
      refine bind_congr fun r => ?_
      rcases r with _ | ⟨σ, hst'⟩ <;> simp [ih]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- Collapsing the function oracle turns the abort-free experiment of the oracle-seeded scheme
into that of the keyed scheme. -/
theorem collapse_abortFree (k : core.SkPrf) (msgs : List (List Byte)) :
    simulateQ (collapse core k) ((schemeOracleSeed core).abortFreeExperiment msgs) =
      (schemeWithKey core k).abortFreeExperiment msgs := by
  unfold WSHS.abortFreeExperiment
  simp only [schemeOracleSeed_keygen, schemeOracleSeed_boot, schemeWithKey_keygen,
    schemeWithKey_boot, keygen, keygenWithKey, simulateQ_bind, simulateQ_pure,
    simulateQ_collapse_embed, bind_assoc, pure_bind, GeneralScheme.keygenInternalM]
  refine bind_congr fun skSeed => ?_
  refine bind_congr fun skPrf => ?_
  refine bind_congr fun pkSeed => ?_
  refine bind_congr fun root => ?_
  simp only [boot_skPrf_irrel core skSeed skPrf k pkSeed root]
  refine bind_congr fun hst₀ => ?_
  rw [collapse_signAll]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- `signAll` only uses `signAndUpdate`, which the keyed scheme shares with the scheme. -/
theorem schemeWithKey_signAll (k : core.SkPrf) (sk : SecretKeyCore core) (hst : HwState gp core)
    (msgs : List (List Byte)) :
    (schemeWithKey core k).signAll sk hst msgs = (scheme core).signAll sk hst msgs := by
  induction msgs generalizing hst with
  | nil => rfl
  | cons msg msgs ih =>
      simp only [WSHS.signAll]
      refine bind_congr fun r => ?_
      rcases r with _ | ⟨σ, hst'⟩ <;> simp [ih]

open MeasureTheory in
/-- Sampling the PRF key outside and running the keyed scheme's abort-free experiment is the
scheme's abort-free experiment. -/
theorem evalDist_keyed_eq_abortFree (msgs : List (List Byte)) :
    𝒟[($ᵗ core.SkPrf : ProbComp core.SkPrf) >>= fun k =>
        (simulateQ (Hrom core) ((schemeWithKey core k).abortFreeExperiment msgs)).run' ∅] =
      𝒟[(simulateQ (Hrom core) ((scheme core).abortFreeExperiment msgs)).run' ∅] := by
  unfold WSHS.abortFreeExperiment
  simp only [schemeWithKey_keygen, schemeWithKey_boot, schemeWithKey_signAll, keygenWithKey,
    keygen, scheme, simulateQ_bind, bind_assoc, roSim.run'_liftM_bind]
  rw [OracleComp.evalDist_bind_bind_swap]
  refine evalDist_bind_congr _ _ _ fun skSeed => ?_
  refine evalDist_bind_congr _ _ _ fun k => ?_
  exact OracleComp.evalDist_bind_const _ _

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Negating the output swaps the two singleton events. -/
theorem evalDist_not_map_true (x : ProbComp Bool) :
    𝒟[Bool.not <$> x] {true} = 𝒟[x] {false} := by
  have h1 := prEvent_eq_evalDist_singleton (α := Bool) (Bool.not <$> x) true
  have h2 := prEvent_eq_evalDist_singleton (α := Bool) x false
  rw [← h1, ← h2, prEvent_map]
  exact prEvent_congr _ _ _ fun b => by cases b <;> simp

/-- **The real world of the distinguisher is the abort probability of the scheme.** -/
theorem prfReal_eq_abortProbability (msgs : List (List Byte)) :
    𝒟[(prfMsg core).prfRealExperiment (prfCorrReduction core msgs)] {true} =
      abortProbability core ∅ msgs := by
  have h : ∀ k, simulateQ ((prfMsg core).prfRealQueryImpl k) (prfCorrReduction core msgs) =
      Bool.not <$>
        (simulateQ (Hrom core) ((schemeWithKey core k).abortFreeExperiment msgs)).run' ∅ := by
    intro k
    rw [prfCorrReduction, prfReal_prfSim_eq, simulateQ_map, simulateQ_map, collapse_abortFree]
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
  unfold PRFScheme.prfRealExperiment abortProbability
  rw [ProbCompRuntime.rom_evalDist]
  simp only [h]
  simp only [prfMsg]
  rw [← map_bind, evalDist_not_map_true, evalDist_keyed_eq_abortFree]

/-! ### Ideal world: the table world -/

/-- The abort-free experiment of the oracle-seeded scheme with the seed table as explicit state,
in the scheme's world. -/
noncomputable def tableAbortFree (msgs : List (List Byte)) : OracleComp (romSpec core) Bool :=
  (simulateQ (tableImpl core) ((schemeOracleSeed core).abortFreeExperiment msgs)).run' ∅

/-- The abort probability in the table world. -/
noncomputable def tableAbortProbability (msgs : List (List Byte)) : ℝ≥0∞ :=
  𝒟[(simulateQ (Hrom core) (tableAbortFree core msgs)).run' ∅] {false}

/-- **The ideal world of the distinguisher is the table world's abort probability.** -/
theorem prfIdeal_eq_tableAbortProbability (msgs : List (List Byte)) :
    𝒟[PRFScheme.prfIdealExperiment (prfCorrReduction core msgs)] {true} =
      tableAbortProbability core msgs := by
  unfold prfCorrReduction tableAbortProbability tableAbortFree
  rw [prfIdeal_prfSim_eq, ← evalDist_not_map_true]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-! ### The hop -/

open MeasureTheory in
/-- **The PRF hop of the correctness analysis.** -/
theorem abortProbability_le_table (msgs : List (List Byte)) :
    abortProbability core ∅ msgs ≤
      (prfMsg core).prfAdvantage (prfCorrReduction core msgs) + tableAbortProbability core msgs := by
  unfold PRFScheme.prfAdvantage
  rw [← prfReal_eq_abortProbability, ← prfIdeal_eq_tableAbortProbability, add_comm]
  exact Measure.apply_true_le_add_boolDist _ _

/-! ### Query bound of the distinguisher -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- `signAll` of the oracle-seeded scheme makes one function query per message. -/
theorem signAll_fnBound (sk : SecretKeyCore core) (hst : HwState gp core)
    (msgs : List (List Byte)) :
    IsQueryBoundP ((schemeOracleSeed core).signAll sk hst msgs) (IsFnQuery core) msgs.length := by
  induction msgs generalizing hst with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons msg msgs ih =>
      rw [List.length_cons, add_comm]
      simp only [WSHS.signAll, schemeOracleSeed_signAndUpdate, seedOracle, bind_assoc]
      refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _)
        fun Opt => ?_
      refine isQueryBoundP_bind (n := 1) (m := msgs.length)
        (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos) fun W _ => ?_
      refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _)
        fun r => ?_
      rcases r with _ | ⟨σ, hst'⟩
      · exact isQueryBoundP_bind_zero_right (ih hst) fun _ => isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_bind_zero_right (ih hst') fun _ => isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The abort-free experiment of the oracle-seeded scheme makes one function query per message. -/
theorem abortFree_fnBound (msgs : List (List Byte)) :
    IsQueryBoundP ((schemeOracleSeed core).abortFreeExperiment msgs) (IsFnQuery core)
      msgs.length := by
  unfold WSHS.abortFreeExperiment
  simp only [schemeOracleSeed_keygen, schemeOracleSeed_boot]
  refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _)
    fun pksk => ?_
  rcases pksk with ⟨pk, sk⟩
  dsimp only
  refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _)
    fun hst₀ => ?_
  refine isQueryBoundP_bind_zero_right (signAll_fnBound core sk hst₀ msgs) fun r => ?_
  rcases r with ⟨σs, _⟩
  exact isQueryBoundP_pure _ _ _

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- A query of `prfSimImpl`, run on a cache, costs one function query iff it is one. -/
theorem prfSimImpl_fnStep (t : (prfWorldSpec core).Domain) (s : (hashSpec core).QueryCache) :
    IsQueryBoundP ((prfSimImpl core t).run s) (IsPrfFnQuery core)
      (if IsFnQuery core t then 1 else 0) := by
  rcases t with (n | h) | d
  · show IsQueryBoundP _ _ 0
    simp only [prfSimImpl]
    exact isQueryBoundP_bind_zero_right
      (by rw [isQueryBoundP_query_iff]; exact fun h => nomatch h) fun _ =>
        isQueryBoundP_pure _ _ _
  · show IsQueryBoundP _ _ 0
    simp only [prfSimImpl, StateT.run_mk]
    exact isQueryBoundP_liftM_probComp _ (fun _ h => nomatch h) _
  · show IsQueryBoundP _ _ 1
    simp only [prfSimImpl]
    exact isQueryBoundP_bind_zero_right
      (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos) fun _ =>
        isQueryBoundP_pure _ _ _

/-- **The distinguisher makes one function query per message.** -/
theorem prfCorrReduction_queryBound (msgs : List (List Byte)) :
    (prfCorrReduction core msgs).IsQueryBoundP (· matches .inr _) msgs.length := by
  show (prfCorrReduction core msgs).IsQueryBoundP (IsPrfFnQuery core) msgs.length
  unfold prfCorrReduction
  rw [StateT.run'_eq, isQueryBoundP_map_iff, simulateQ_map, StateT.run_map, isQueryBoundP_map_iff]
  simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1) (abortFree_fnBound core msgs)
    (prfSimImpl_fnStep core) ∅

end SphincsG.Proof
