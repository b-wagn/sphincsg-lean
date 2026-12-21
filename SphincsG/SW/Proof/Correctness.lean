import SphincsG.SW.Scheme.SphincsGSW
import SphincsG.SW.Proof.GrindPure
import SphincsG.SW.Proof.Internalize.Bridge
import SphincsG.SW.Statements.Assumptions.ArgSoundness
import SphincsG.HW.Proof.Correctness

/-!
# Correctness of the software-assisted scheme

The counterpart of `SphincsG.HW.Proof.Correctness` for the software-assisted scheme
`scheme core aSpec arg` (`Scheme/SphincsGSW.lean`), under the runtime `argRuntime core aSpec c`
of the world with the argument's oracle (`Scheme/Runtime.lean`): the scheme's hash oracles are
the lazy random oracle started from any cache `c` (`c = ∅` is the random-oracle model,
`c = fullCache core f` the standard model with fixed hash functions `f`), the argument's oracle
is a random oracle.

* `WSSHS.abortFreeExperiment`: key generation, boot and the honest signing interactions of the
  message list as in the correctness experiment, outputting whether every interaction succeeded
  (no `⊥`).
* `correctnessExperiment_eq_abortFree` (**main statement**): the correctness experiment
  succeeds with exactly the probability that no interaction aborts. This holds for *every*
  argument system: a signature is only ever produced after the hardware recomputed the hit at
  the submitted counter, so whatever the prover and the verifier do, every signature the
  interaction outputs verifies and is the pair the hardware predicted.
* `correct`: the scheme has correctness error `correctnessError core aSpec arg c`, the largest
  abort probability over all lists of `ℓ` messages; `correct_rom` and `correct_fixed` are the
  instances for the random-oracle runtime and for fixed hash functions.
* `interact_abort` (**where completeness enters**): if the argument system is complete for the
  language of first hits in the sense of `CompleteOn` (every honest proof of a true statement is
  accepted, for the fixed oracles at hand), an interaction can only abort because a grind
  failed: whenever `⊥` is in the support of the interaction, there is a nonce for which the
  hardware-only grind `grindOf` on the same prepared list fails (`grindOf_eq_none_iff`), so
  `SignAndUpdate` of the hardware-only scheme can abort there too
  (`signAndUpdate_abort_of_interact_abort`). This is a statement about supports, not about the
  nonce of a particular run. `completeOn_of_complete` derives `CompleteOn` from the
  distributional completeness notion `NIArg.Complete` of `Statements/Assumptions/`.

The distributional statement, that for a complete argument system the correctness experiment of
the software-assisted scheme succeeds with exactly the probability of the hardware-only scheme's
(from any initial cache of the hash oracles, in particular for fixed hash functions), is
`Correctness/Hardware.lean` (`abortProbability_eq_hw`, `correctnessExperiment_eq_hw`), stated as
the headline theorem `SphincsG.SW.correctness` in `Statements/Correctness.lean`; `interact_abort`
is its support-level content.

## Method

Fix the scheme's hash functions `f` and the argument's oracle `g` (`fixedArgImpl core aSpec f g`:
uniform sampling passes through, every other query is answered by the function). Under this
handler every algorithm of the scheme is a pure function of its random choices
(`simulateQ_*` lemmas, reusing the hardware-only lemmas through `embed`), and an honest
interaction has three possible outcomes (`mem_support_interact`): the grind fails, the verifier
rejects the prover's proof, or the hardware signs the hit it recomputed and the software outputs
exactly the predicted pair, which verifies by `SphincsG.Proof.verifyInternal_sigOf`. The states of
both parties stay in sync and honest (`Inv`). The two-oracle version of VCVio's characterization
of probability-one events under the lazy random oracle
(`evalDist_argWorldImpl_run'_eq_one_iff`, via `Internalize/Bridge.lean`) lifts the support-level
facts to `argRuntime core aSpec c`.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW

/-! ### The abort-free experiment -/

namespace WSSHS

variable {m : Type → Type} [Monad m] {M PK SK S HSt BM SSt Sess P₁ P₂ P₃ : Type}

/-- The correctness experiment without the final checks: generate keys, boot both parties, sign
the given messages by honest interactions, and output whether every interaction succeeded. -/
def abortFreeExperiment (scheme : WSSHS m M PK SK S HSt BM SSt Sess P₁ P₂ P₃) (msgs : List M) :
    m Bool := do
  let (pk, sk) ← scheme.keygen
  let (bm, hst₀) ← scheme.hwBoot sk
  let sst₀ ← scheme.swBoot pk bm
  let (rs, _, _) ← scheme.signAll sk sst₀ hst₀ msgs
  return rs.all Option.isSome

/-- The correctness experiment together with the abort-free bit: the verdict of the correctness
experiment and whether every interaction succeeded. -/
def jointExperiment [DecidableEq M] [DecidableEq S]
    (scheme : WSSHS m M PK SK S HSt BM SSt Sess P₁ P₂ P₃) (msgs : List M) : m (Bool × Bool) := do
  let (pk, sk) ← scheme.keygen
  let (bm, hst₀) ← scheme.hwBoot sk
  let sst₀ ← scheme.swBoot pk bm
  let (rs, _, _) ← scheme.signAll sk sst₀ hst₀ msgs
  let results ← (msgs.zip rs).mapM fun (msg, r) => scheme.checkResult pk msg r
  return (results.all id, rs.all Option.isSome)

/-- The correctness experiment is the first component of the joint experiment. -/
theorem correctnessExperiment_eq_map_fst [LawfulMonad m] [DecidableEq M] [DecidableEq S]
    (scheme : WSSHS m M PK SK S HSt BM SSt Sess P₁ P₂ P₃) (msgs : List M) :
    scheme.correctnessExperiment msgs = Prod.fst <$> scheme.jointExperiment msgs := by
  simp only [correctnessExperiment, jointExperiment, map_bind, map_pure]

end WSSHS

namespace Proof

open SphincsG SphincsG.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]

/-! ### Fixed hash functions and a fixed argument oracle

`fixedArgImpl core aSpec f g` answers the scheme's hash oracles by `f` and the argument's oracle
by `g`. The bridge `evalDist_argWorldImpl_run'_eq_one_iff` characterizes probability-one events
under `argRuntime core aSpec c` by this handler, for all `f` agreeing with the cache `c` and all
`g`: the lazy random oracle of the argument is moved into the program by `roInImpl`
(`Internalize/Bridge.lean`), and VCVio's characterization is applied once per oracle family. -/

section handlers

variable (f : HashFns core) (g : QueryImpl aSpec Id)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The fixed-function handler of the scheme's world is VCVio's `unifFwdAnswerImpl f`. -/
theorem fixedImpl_eq_unifFwd : fixedImpl core f = unifFwdAnswerImpl f := by
  funext t
  rcases t with n | t
  · simp [fixedImpl, fixedImplOf, unifFwdAnswerImpl, QueryImpl.passthrough_add]
  · simp only [fixedImpl, fixedImplOf, unifFwdAnswerImpl, QueryImpl.passthrough_add,
      QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply]
    rfl

/-- The handler of the world with the argument's oracle for fixed hash functions `f` and a fixed
argument oracle `g`: uniform sampling passes through, every other query is answered by the
function. -/
def fixedArgImpl : QueryImpl (romSpec core + aSpec) ProbComp :=
  unifFwdAnswerImpl f + QueryImpl.liftTarget ProbComp g

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] in
theorem fixedArgImpl_inl (t : (romSpec core).Domain) :
    fixedArgImpl core aSpec f g (.inl t) = unifFwdAnswerImpl f t := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] in
theorem fixedArgImpl_inr (t : aSpec.Domain) :
    fixedArgImpl core aSpec f g (.inr t) = pure (g t) := by
  rw [fixedArgImpl, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply]
  rfl

/-- The scheme's world rewritten for the argument's oracle: a scheme query is answered by `f`
(uniform sampling passes through), a query to the argument's oracle is forwarded. -/
def toArg : QueryImpl (romSpec core + aSpec) (OracleComp (unifSpec + aSpec)) :=
  QueryImpl.liftTarget (OracleComp (unifSpec + aSpec)) (unifFwdAnswerImpl f) +
    fun t => (liftM ((unifSpec + aSpec).query (.inr t)) : OracleComp (unifSpec + aSpec) _)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] in
theorem toArg_inl (t : (romSpec core).Domain) :
    toArg core aSpec f (.inl t) = liftM (unifFwdAnswerImpl f t) := by
  rw [toArg, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] in
theorem toArg_inr (t : aSpec.Domain) :
    toArg core aSpec f (.inr t) = liftM ((unifSpec + aSpec).query (.inr t)) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Answering the scheme's oracles by `f` after moving the argument's lazy oracle into the
program (`roInImpl`) is the lazy oracle of the argument on the program rewritten by `toArg`. -/
theorem simulateQ_unifFwd_roInImpl_run {α : Type} (oa : OracleComp (romSpec core + aSpec) α)
    (a : aSpec.QueryCache) :
    simulateQ (unifFwdAnswerImpl f) ((simulateQ (roInImpl core aSpec) oa).run a) =
      (simulateQ aSpec.romImpl (simulateQ (toArg core aSpec f) oa)).run a := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      rcases t with t | t
      · rw [roInImpl_inl_run, toArg_inl, OracleSpec.simulateQ_romImpl_liftM_run]
        simp only [simulateQ_map, simulateQ_spec_query, bind_map_left]
        exact bind_congr fun u => ih u a
      · rw [roInImpl_inr_run, OracleComp.liftComp_eq_liftM, simulateQ_unifFwd_liftM, toArg_inr,
          simulateQ_spec_query, OracleSpec.romImpl_apply_inr]
        exact bind_congr fun p => ih p.1 p.2

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] in
/-- Answering the argument's oracle by `g` after `toArg` is the handler `fixedArgImpl f g`. -/
theorem simulateQ_unifFwd_toArg {α : Type} (oa : OracleComp (romSpec core + aSpec) α) :
    simulateQ (unifFwdAnswerImpl g) (simulateQ (toArg core aSpec f) oa) =
      simulateQ (fixedArgImpl core aSpec f g) oa := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  rcases t with t | t
  · rw [toArg_inl, simulateQ_unifFwd_liftM, fixedArgImpl_inl]
  · rw [toArg_inr, simulateQ_unifFwd_query, fixedArgImpl_inr]

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] in
/-- Every function agrees with the empty cache. -/
theorem agreesWithFn_empty : QueryCache.AgreesWithFn g ∅ := by
  intro t x h
  simp at h

/-- **The two-oracle bridge**: an event has probability one under the handler of the world with
the argument's oracle, started from the caches `(c, ∅)`, iff it has probability one under
`fixedArgImpl f g` for every `f` agreeing with `c` and every `g`. -/
theorem evalDist_argWorldImpl_run'_eq_one_iff (c : (hashSpec core).QueryCache) {α : Type}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (oa : OracleComp (romSpec core + aSpec) α)
    (p : α → Prop) :
    𝒟[(simulateQ (argWorldImpl core aSpec) oa).run' (c, ∅)] {x | p x} = 1 ↔
      ∀ f : HashFns core, QueryCache.AgreesWithFn f c → ∀ g : QueryImpl aSpec Id,
        𝒟[simulateQ (fixedArgImpl core aSpec f g) oa] {x | p x} = 1 := by
  rw [← argRuntime_evalDist, argRuntime_evalDist_eq, romRuntime, ProbCompRuntime.rom_evalDist,
    evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff]
  refine forall₂_congr fun f hf => ?_
  rw [StateT.run'_eq, simulateQ_map, simulateQ_unifFwd_roInImpl_run, ← StateT.run'_eq,
    evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff]
  constructor
  · intro h g
    rw [← simulateQ_unifFwd_toArg]
    exact h g (agreesWithFn_empty aSpec g)
  · intro h g _
    rw [simulateQ_unifFwd_toArg]
    exact h g

/-- The two-oracle bridge for `argRuntime core aSpec c`. -/
theorem argRuntime_evalDist_eq_one_iff (c : (hashSpec core).QueryCache) {α : Type}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (oa : OracleComp (romSpec core + aSpec) α)
    (p : α → Prop) :
    (argRuntime core aSpec c).evalDist oa {x | p x} = 1 ↔
      ∀ f : HashFns core, QueryCache.AgreesWithFn f c → ∀ g : QueryImpl aSpec Id,
        𝒟[simulateQ (fixedArgImpl core aSpec f g) oa] {x | p x} = 1 := by
  rw [argRuntime_evalDist]
  exact evalDist_argWorldImpl_run'_eq_one_iff core aSpec c oa p

/-! ### Evaluating programs of the two worlds under the handler -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] in
/-- A scheme-world program embedded in the larger world is evaluated by `f`. -/
theorem simulateQ_fixedArg_embed {α : Type} (oa : OracleComp (romSpec core) α) :
    simulateQ (fixedArgImpl core aSpec f g) (embed core aSpec oa) =
      simulateQ (unifFwdAnswerImpl f) oa := by
  rw [embed]
  exact QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by rw [simulateQ_spec_query]; rfl) oa

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] in
/-- A program of the argument's oracle alone, lifted to the world with the argument's oracle as
the scheme does (`liftComp … (romSpec core + aSpec)`), is simulated by the handler's answers to
the argument's oracle. (The lift instance Lean finds for this concrete world is not the generic
one, so VCVio's `QueryImpl.simulateQ_add_liftComp_right` does not apply syntactically; the lifted
queries are nevertheless the `.inr` queries, definitionally.) -/
theorem simulateQ_liftComp_arg {α : Type} (ob : OracleComp aSpec α)
    (impl : QueryImpl (romSpec core + aSpec) ProbComp) :
    simulateQ impl (liftComp ob (romSpec core + aSpec)) = simulateQ (fun t => impl (.inr t)) ob := by
  unfold liftComp
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) ob
  exact simulateQ_spec_query impl (.inr t)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] in
/-- A program of the argument's oracle alone (the verifier) is a deterministic function of `g`. -/
theorem simulateQ_fixedArg_liftComp_arg {α : Type} (ob : OracleComp aSpec α) :
    simulateQ (fixedArgImpl core aSpec f g) (liftComp ob (romSpec core + aSpec)) =
      pure (simulateQ g ob) := by
  rw [simulateQ_liftComp_arg]
  have h : (fun t => fixedArgImpl core aSpec f g (.inr t)) = QueryImpl.liftTarget ProbComp g := by
    funext t
    rw [fixedArgImpl_inr, QueryImpl.liftTarget_apply]
    rfl
  rw [h, simulateQ_liftTarget]
  rfl

end handlers

/-! ### The algorithms of the scheme under the handler -/

variable [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  {Pf : Type} (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)

section algorithms

variable (f : HashFns core) (g : QueryImpl aSpec Id)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
private theorem scheme_keygen :
    (scheme core aSpec arg).keygen = embed core aSpec (keygen (m := OracleComp (romSpec core)) core) :=
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
private theorem scheme_hwBoot (sk : SecretKeyCore core) :
    (scheme core aSpec arg).hwBoot sk =
      embed core aSpec (hwBoot (m := OracleComp (romSpec core)) core sk) :=
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
private theorem scheme_swBoot (pk : PublicKeyCore core) (bm : HwState gp core) :
    (scheme core aSpec arg).swBoot pk bm =
      embed core aSpec (swBoot (m := OracleComp (romSpec core)) core pk bm) :=
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
private theorem scheme_hwSign₀ (sk : SecretKeyCore core) (hst : HwStateSW gp core) (msg : List Byte) :
    (scheme core aSpec arg).hwSign₀ sk hst msg =
      embed core aSpec (hwSign₀ (m := OracleComp (romSpec core)) core sk hst msg) :=
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
private theorem scheme_swSign₀ : (scheme core aSpec arg).swSign₀ = swSign₀ core aSpec arg := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
private theorem scheme_hwSign₁ : (scheme core aSpec arg).hwSign₁ = hwSign₁ core aSpec arg := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
private theorem scheme_swSign₁ (sess : Session gp core) (p₃ : Msg₃ gp core) :
    (scheme core aSpec arg).swSign₁ sess p₃ =
      embed core aSpec (swSign₁ (m := OracleComp (romSpec core)) core sess p₃) :=
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
private theorem scheme_verify (pk : PublicKeyCore core) (msg : List Byte)
    (σ : SignatureCore gp.params.toParams core) :
    (scheme core aSpec arg).verify pk msg σ =
      embed core aSpec (verify (m := OracleComp (romSpec core)) core pk msg σ) :=
  rfl

/-! #### The grind -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem simulateQ_unifFwd_grindStep (pk : PublicKeyCore core) (Is : Instances gp)
    (msg : List Byte) (W : core.W) (ctr : ℕ) :
    simulateQ (unifFwdAnswerImpl f) (grindStep core pk Is msg W ctr) =
      pure (grindStepPure core f pk Is msg W ctr) := by
  rw [← fixedImpl_eq_unifFwd]
  exact simulateQ_fixedImpl_grindStep core f pk Is msg W ctr

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem simulateQ_unifFwd_grindFrom (pk : PublicKeyCore core) (Is : Instances gp)
    (msg : List Byte) (W : core.W) (ctr fuel : ℕ) :
    simulateQ (unifFwdAnswerImpl f) (grindFrom core pk Is msg W ctr fuel) =
      pure (grindFromPure core f pk Is msg W ctr fuel) := by
  rw [← fixedImpl_eq_unifFwd]
  exact simulateQ_fixedImpl_grindFrom core f pk Is msg W ctr fuel

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem simulateQ_unifFwd_grindLang (x : GrindStatement gp core) :
    simulateQ (unifFwdAnswerImpl f) (grindLang core x) = pure (grindLangPure core f x) := by
  rw [← fixedImpl_eq_unifFwd]
  exact simulateQ_fixedImpl_grindLang core f x

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- A hit of the grind is a hit of the single attempt at its counter, and its counter is in
range. -/
theorem grindStepPure_of_grindFromPure (pk : PublicKeyCore core) (Is : Instances gp)
    (msg : List Byte) (W : core.W) :
    ∀ ctr fuel ctr' i R d, grindFromPure core f pk Is msg W ctr fuel = some (ctr', i, R, d) →
      grindStepPure core f pk Is msg W ctr' = (R, d, some i) ∧ ctr' < ctr + fuel
  | _, 0, _, _, _, _, h => by simp [grindFromPure] at h
  | ctr, fuel + 1, ctr', i, R, d, h => by
      simp only [grindFromPure] at h
      rcases hstep : grindStepPure core f pk Is msg W ctr with ⟨R₀, d₀, _ | i₀⟩
      · rw [hstep] at h
        obtain ⟨h₁, h₂⟩ := grindStepPure_of_grindFromPure pk Is msg W (ctr + 1) fuel ctr' i R d h
        exact ⟨h₁, by omega⟩
      · rw [hstep] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨hstep, by omega⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The statement of a hit of the grind is in the language of first hits. -/
theorem grindLangPure_of_grindFromPure (pk : PublicKeyCore core) (Is : Instances gp)
    (msg : List Byte) (W : core.W) (ctr : ℕ) (i : Fin gp.params.B) (R : core.Y)
    (d : Bytes gp.params.toParams.m)
    (h : grindFromPure core f pk Is msg W 0 gp.params.L = some (ctr, i, R, d)) :
    grindLangPure core f ⟨W, msg, pk, Is, ctr⟩ = true := by
  simp [grindLangPure, h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The software's grind over the instances of a prepared list is the hardware-only grind over
the list, up to the counter it reports. -/
theorem grindFromPure_map (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) :
    ∀ ctr fuel, (grindFromPure core f pk (insts hst) msg W ctr fuel).map
      (fun h => (h.2.1, h.2.2.1, h.2.2.2)) = grindFromOf core f pk hst msg W ctr fuel
  | _, 0 => rfl
  | ctr, fuel + 1 => by
      simp only [grindFromPure, grindFromOf]
      rcases hstep : grindStepOf core f pk hst msg W ctr with ⟨R, d, _ | i⟩
      · rw [show grindStepPure core f pk (insts hst) msg W ctr = (R, d, none) from hstep]
        exact grindFromPure_map pk hst msg W (ctr + 1) fuel
      · rw [show grindStepPure core f pk (insts hst) msg W ctr = (R, d, some i) from hstep]
        rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- **The software's grind fails exactly when the hardware-only grind fails** on the same
prepared list, seed and message. -/
theorem grindOf_eq_none_iff (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) :
    grindOf core f pk hst msg W = none ↔
      grindFromPure core f pk (insts hst) msg W 0 gp.params.L = none := by
  rw [grindOf, ← grindFromPure_map, Option.map_eq_none_iff]

/-! #### The protocol moves -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- `HWSign₀` under `f`: `⊥` on a pending session, else a fresh nonce determines the seed. -/
theorem simulateQ_unifFwd_hwSign₀ (sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (msg : List Byte) :
    simulateQ (unifFwdAnswerImpl f) (hwSign₀ (m := OracleComp (romSpec core)) core sk hst msg) =
      (match hst.pending with
      | some _ => pure none
      | none => do
          let Opt ← $ᵗ core.Opt
          pure (some (core.prfW sk.skPrf Opt msg,
            ⟨hst.prep, some (msg, core.prfW sk.skPrf Opt msg)⟩))) := by
  rcases hst with ⟨prep, _ | p⟩
  · simp only [hwSign₀, hwSign₀With, seedPrf, simulateQ_bind, simulateQ_unifFwd_liftM, bind_assoc,
      pure_bind, simulateQ_pure]
  · simp [hwSign₀, hwSign₀With]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] [SampleableType core.SkSeed] [SampleableType core.SkPrf]
  [SampleableType core.PkSeed] in
/-- `SWSign₀` under `f` and `g`: `⊥` if the grind fails, else the first hitting counter with the
prover's proof. -/
theorem simulateQ_fixedArg_swSign₀ (sst : SwState gp core) (msg : List Byte) (W : core.W) :
    simulateQ (fixedArgImpl core aSpec f g) (swSign₀ core aSpec arg sst msg W) =
      (match grindFromPure core f sst.pk (insts sst.prep) msg W 0 gp.params.L with
      | none => pure none
      | some (ctr, i, _, _) => do
          let π ← simulateQ (fixedArgImpl core aSpec f g)
            (arg.prove ⟨W, msg, sst.pk, insts sst.prep, ctr⟩)
          pure (some ((ctr, π), ⟨sst, msg, W, i⟩))) := by
  simp only [swSign₀, grind, simulateQ_bind, simulateQ_fixedArg_embed, simulateQ_unifFwd_grindFrom,
    pure_bind]
  rcases grindFromPure core f sst.pk (insts sst.prep) msg W 0 gp.params.L with _ | ⟨ctr, i, R, d⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_pure]

/-- The hit located at the submitted counter under `f` (cf. `locateAt`). -/
def locateAtPure (x : GrindStatement gp core) : Option (Hit gp core) :=
  match grindStepPure core f x.pk x.insts x.msg x.W x.ctr with
  | (R, digest, slot?) => slot?.map fun i => (i, R, digest)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem simulateQ_unifFwd_locateAt (x : GrindStatement gp core) :
    simulateQ (unifFwdAnswerImpl f) (locateAt (m := OracleComp (romSpec core)) core x) =
      pure (locateAtPure core f x) := by
  simp only [locateAt, locateAtPure, simulateQ_bind, simulateQ_unifFwd_grindStep, pure_bind,
    simulateQ_pure]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- A hit located at a counter is a hit in the sense of the hardware-only analysis. -/
theorem isHit_of_locateAtPure (pk : PublicKeyCore core) (hst : HwState gp core)
    (msg : List Byte) (W : core.W) (ctr : ℕ) (h : Hit gp core)
    (hl : locateAtPure core f ⟨W, msg, pk, insts hst, ctr⟩ = some h) :
    IsHit core f pk hst msg h := by
  simp only [locateAtPure, grindStepPure, Option.map_eq_some_iff] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  exact ⟨rfl, hi⟩

/-- The output of a successful second hardware move under `f`, for the hit `h` and the
replacement instance `I'`: the third message, the predicted pair and the closed session. -/
def finishOf (sk : SecretKeyCore core) (hst : HwStateSW gp core) (msg : List Byte)
    (h : Hit gp core) (I' : ForsInstance gp.params.toParams) :
    Msg₃ gp core × (List Byte × SignatureCore gp.params.toParams core) × HwStateSW gp core :=
  (⟨h.2.1, (sigOf core f sk hst.prep h).fors, hst.prep[h.1].htSig, preparedOf core f sk I'⟩,
    (msg, sigOf core f sk hst.prep h), ⟨hst.prep.set h.1 (preparedOf core f sk I'), none⟩)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem simulateQ_unifFwd_hwFinish (sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (msg : List Byte) (x : GrindStatement gp core) :
    simulateQ (unifFwdAnswerImpl f)
      (hwFinish (m := OracleComp (romSpec core)) core (locateAt core) sk hst msg x) =
      (match locateAtPure core f x with
      | none => pure none
      | some h => do
          let I' ← $ᵗ ForsInstance gp.params.toParams
          pure (some (finishOf core f sk hst msg h I'))) := by
  simp only [hwFinish, simulateQ_bind, simulateQ_unifFwd_locateAt, pure_bind]
  rcases locateAtPure core f x with _ | ⟨i, R, digest⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_unifFwd_liftM, simulateQ_unifFwd_forsSign, pure_bind,
      simulateQ_unifFwd_prepare, simulateQ_pure, finishOf, sigOf]

/-- The gate of the second hardware move under `f` and `g`: the message and the hit it signs, or
`none` if no session is pending, the counter is out of range, the verifier rejects, or the
counter is not a hit. -/
def hwSign₁Of (sk : SecretKeyCore core) (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    Option (List Byte × Hit gp core) :=
  match hst.pending with
  | none => none
  | some (msg, W) =>
      if p₂.1 < gp.params.L then
        bif simulateQ g (arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, p₂.1⟩ p₂.2)
        then (locateAtPure core f ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, p₂.1⟩).map
          fun h => (msg, h)
        else none
      else none

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- `HWSign₁` under `f` and `g`. -/
theorem simulateQ_fixedArg_hwSign₁ (sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (p₂ : ℕ × Pf) :
    simulateQ (fixedArgImpl core aSpec f g) (hwSign₁ core aSpec arg sk hst p₂) =
      (match hwSign₁Of core aSpec arg f g sk hst p₂ with
      | none => pure none
      | some (msg, h) => do
          let I' ← $ᵗ ForsInstance gp.params.toParams
          pure (some (finishOf core f sk hst msg h I'))) := by
  rcases hst with ⟨prep, _ | ⟨msg, W⟩⟩
  · simp [hwSign₁, hwSign₁With, hwSign₁Of]
  · simp only [hwSign₁, hwSign₁With, hwSign₁Of]
    by_cases hL : p₂.1 < gp.params.L
    · simp only [hL, ↓reduceIte, simulateQ_bind, simulateQ_fixedArg_liftComp_arg, pure_bind]
      by_cases hok : simulateQ g
        (arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts prep, p₂.1⟩ p₂.2) = true
      · simp only [hok, ↓reduceIte, simulateQ_fixedArg_embed, simulateQ_unifFwd_hwFinish]
        rcases locateAtPure core f ⟨W, msg, SecretKeyCore.pk core sk, insts prep, p₂.1⟩ with _ | h
        · rfl
        · rfl
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, Bool.cond_false, simulateQ_pure]
    · simp only [hL, ↓reduceIte, simulateQ_pure]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed]
  [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- `SWSign₁` under `f`: assemble the signature and refill the slot. -/
theorem simulateQ_unifFwd_swSign₁ (sess : Session gp core) (p₃ : Msg₃ gp core) :
    simulateQ (unifFwdAnswerImpl f) (swSign₁ (m := OracleComp (romSpec core)) core sess p₃) =
      pure (some (⟨p₃.R, p₃.forsSig, p₃.htSig⟩,
        ⟨sess.sst.pk, sess.sst.prep.set sess.slot p₃.fresh⟩)) :=
  simulateQ_pure _ _

/-- The result of a successful interaction under `f`, for the hit `h` and the replacement instance
`I'`: the signature, the software state with the slot refilled, the predicted pair (the same
message and signature) and the hardware state with the slot refilled and no pending session. -/
def successOf (sk : SecretKeyCore core) (sst : SwState gp core) (msg : List Byte)
    (h : Hit gp core) (I' : ForsInstance gp.params.toParams) :
    SignatureCore gp.params.toParams core × SwState gp core ×
      (List Byte × SignatureCore gp.params.toParams core) × HwStateSW gp core :=
  (sigOf core f sk sst.prep h, ⟨sst.pk, sst.prep.set h.1 (preparedOf core f sk I')⟩,
    (msg, sigOf core f sk sst.prep h), ⟨sst.prep.set h.1 (preparedOf core f sk I'), none⟩)

end algorithms

/-! ### The honest interaction -/

section interaction

variable (f : HashFns core) (g : QueryImpl aSpec Id)

/-- The invariant of the honest execution under `f`: the software holds the public key and the
same prepared list as the hardware, no session is pending, and the prepared list is honest
(`SphincsG.Proof.HonestState`). -/
structure Inv (pk : PublicKeyCore core) (sk : SecretKeyCore core) (sst : SwState gp core)
    (hst : HwStateSW gp core) : Prop where
  /-- The software holds the public key. -/
  pk_eq : sst.pk = pk
  /-- Both parties hold the same prepared list. -/
  prep_eq : sst.prep = hst.prep
  /-- No session is pending. -/
  pending : hst.pending = none
  /-- The prepared list is honest. -/
  honest : HonestState core f sk hst.prep

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
/-- **The three outcomes of an honest interaction under `f` and `g`**, from states satisfying the
invariant: for the nonce `Opt` the hardware sampled, either the grind on the derived seed fails
and the interaction aborts; or it reports the first hit and the prover's proof is rejected by
the verifier and the interaction aborts; or the proof is accepted and the interaction succeeds
with `successOf`. -/
theorem mem_support_interact (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (hk : HonestKeys core f pk sk) (sst : SwState gp core) (hst : HwStateSW gp core)
    (hinv : Inv core f pk sk sst hst) (msg : List Byte)
    (r : Option (SignatureCore gp.params.toParams core × SwState gp core ×
      (List Byte × SignatureCore gp.params.toParams core) × HwStateSW gp core))
    (hr : r ∈ support (simulateQ (fixedArgImpl core aSpec f g)
      ((scheme core aSpec arg).interact sk sst hst msg))) :
    ∃ Opt : core.Opt,
      (grindFromPure core f pk (insts sst.prep) msg (core.prfW sk.skPrf Opt msg) 0 gp.params.L =
          none ∧ r = none) ∨
      ∃ ctr i R d, grindFromPure core f pk (insts sst.prep) msg (core.prfW sk.skPrf Opt msg) 0
          gp.params.L = some (ctr, i, R, d) ∧
        ∃ π ∈ support (simulateQ (fixedArgImpl core aSpec f g)
          (arg.prove ⟨core.prfW sk.skPrf Opt msg, msg, pk, insts sst.prep, ctr⟩)),
          (simulateQ g (arg.verify ⟨core.prfW sk.skPrf Opt msg, msg, pk, insts sst.prep, ctr⟩ π) =
              false ∧ r = none) ∨
          (simulateQ g (arg.verify ⟨core.prfW sk.skPrf Opt msg, msg, pk, insts sst.prep, ctr⟩ π) =
              true ∧ ∃ I', r = some (successOf core f sk sst msg (i, R, d) I')) := by
  obtain ⟨hpk, hprep, hpend, hhon⟩ := hinv
  obtain ⟨spk, sprep⟩ := sst
  obtain ⟨hprep', hpend'⟩ := hst
  dsimp only at hpk hprep hpend hhon ⊢
  subst hpk hprep hpend
  obtain ⟨hk₁, hk₂⟩ := hk
  subst hk₁
  simp only [WSSHS.interact, scheme_hwSign₀, simulateQ_bind, simulateQ_fixedArg_embed,
    simulateQ_unifFwd_hwSign₀, mem_support_bind_iff, mem_support_pure_iff] at hr
  obtain ⟨r₁, ⟨Opt, -, rfl⟩, hr⟩ := hr
  refine ⟨Opt, ?_⟩
  generalize core.prfW sk.skPrf Opt msg = W at hr ⊢
  simp only [scheme_swSign₀, simulateQ_bind, simulateQ_fixedArg_swSign₀,
    mem_support_bind_iff] at hr
  rcases hg : grindFromPure core f (SecretKeyCore.pk core sk) (insts sprep) msg W 0 gp.params.L
    with _ | ⟨ctr, i, R, d⟩
  · simp only [hg, mem_support_pure_iff, exists_eq_left, simulateQ_pure] at hr
    exact Or.inl ⟨rfl, hr⟩
  · simp only [hg, mem_support_bind_iff, mem_support_pure_iff] at hr
    obtain ⟨r₂, ⟨π, hπ, rfl⟩, hr⟩ := hr
    obtain ⟨hstep, hlt⟩ :=
      grindStepPure_of_grindFromPure core f _ _ msg W 0 gp.params.L ctr i R d hg
    have hL : ctr < gp.params.L := by omega
    refine Or.inr ⟨ctr, i, R, d, rfl, π, hπ, ?_⟩
    simp only [scheme_hwSign₁, simulateQ_bind, simulateQ_fixedArg_hwSign₁,
      mem_support_bind_iff] at hr
    obtain ⟨r₃, hr₃, hr⟩ := hr
    by_cases hok : simulateQ g
      (arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts sprep, ctr⟩ π) = true
    · have he : hwSign₁Of core aSpec arg f g sk ⟨sprep, some (msg, W)⟩ (ctr, π) =
          some (msg, (i, R, d)) := by
        simp [hwSign₁Of, hL, hok, locateAtPure, hstep]
      simp only [he, mem_support_bind_iff, mem_support_pure_iff] at hr₃
      obtain ⟨I', -, rfl⟩ := hr₃
      simp only [finishOf, scheme_swSign₁, simulateQ_bind, simulateQ_fixedArg_embed,
        simulateQ_unifFwd_swSign₁, pure_bind, simulateQ_pure, mem_support_pure_iff] at hr
      exact Or.inr ⟨hok, I', hr⟩
    · have he : hwSign₁Of core aSpec arg f g sk ⟨sprep, some (msg, W)⟩ (ctr, π) = none := by
        simp [hwSign₁Of, hL, hok]
      simp only [he, mem_support_pure_iff] at hr₃
      subst hr₃
      simp only [simulateQ_pure, mem_support_pure_iff] at hr
      exact Or.inl ⟨Bool.eq_false_iff.2 hok, hr⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
/-- **An honest interaction either aborts or outputs a verifying signature together with the
predicted pair, and keeps the invariant.** -/
theorem mem_support_interact_ok (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (hk : HonestKeys core f pk sk) (sst : SwState gp core) (hst : HwStateSW gp core)
    (hinv : Inv core f pk sk sst hst) (msg : List Byte)
    (r : Option (SignatureCore gp.params.toParams core × SwState gp core ×
      (List Byte × SignatureCore gp.params.toParams core) × HwStateSW gp core))
    (hr : r ∈ support (simulateQ (fixedArgImpl core aSpec f g)
      ((scheme core aSpec arg).interact sk sst hst msg))) :
    r = none ∨ ∃ σ sst' hst', r = some (σ, sst', (msg, σ), hst') ∧ Inv core f pk sk sst' hst' ∧
      GeneralScheme.verifyInternal gp.slh (prims core f) msg σ pk = true := by
  obtain ⟨Opt, ⟨-, rfl⟩ | ⟨ctr, i, R, d, hg, π, -, ⟨-, rfl⟩ | ⟨-, I', rfl⟩⟩⟩ :=
    mem_support_interact core aSpec arg f g pk sk hk sst hst hinv msg r hr
  · exact Or.inl rfl
  · exact Or.inl rfl
  · obtain ⟨hstep, -⟩ :=
      grindStepPure_of_grindFromPure core f _ _ msg _ 0 gp.params.L ctr i R d hg
    have hhit : IsHit core f pk sst.prep msg (i, R, d) :=
      isHit_of_locateAtPure core f pk sst.prep msg (core.prfW sk.skPrf Opt msg) ctr _
        (by simp [locateAtPure, hstep])
    refine Or.inr ⟨_, _, _, rfl, ⟨hinv.pk_eq, rfl, rfl, ?_⟩, ?_⟩
    · rw [hinv.prep_eq]
      exact honestState_set core f sk hst.prep hinv.honest i I'
    · rw [hinv.prep_eq] at hhit ⊢
      exact verifyInternal_sigOf core f pk sk hst.prep msg hk hinv.honest (i, R, d) hhit

/-- A list of results of `signAll` is good for `pk` and `msgs` under `f` if every signature it
carries verifies for its message and comes with the predicted pair of that message and
signature. -/
def AllOk (pk : PublicKeyCore core) (msgs : List (List Byte))
    (rs : List (Option (SignatureCore gp.params.toParams core ×
      (List Byte × SignatureCore gp.params.toParams core)))) : Prop :=
  ∀ p ∈ msgs.zip rs, ∀ σ pred, p.2 = some (σ, pred) →
    GeneralScheme.verifyInternal gp.slh (prims core f) p.1 σ pk = true ∧ pred = (p.1, σ)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
/-- **Signing keeps the invariant and only produces good results.** -/
theorem signAll_support (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (hk : HonestKeys core f pk sk) :
    ∀ (msgs : List (List Byte)) (sst : SwState gp core) (hst : HwStateSW gp core),
      Inv core f pk sk sst hst →
      ∀ x ∈ support (simulateQ (fixedArgImpl core aSpec f g)
        ((scheme core aSpec arg).signAll sk sst hst msgs)),
        Inv core f pk sk x.2.1 x.2.2 ∧ x.1.length = msgs.length ∧ AllOk core f pk msgs x.1
  | [], sst, hst, hinv, x, hx => by
      simp only [WSSHS.signAll, simulateQ_pure, mem_support_pure_iff] at hx
      subst hx
      exact ⟨hinv, rfl, fun p hp => by simp at hp⟩
  | msg :: msgs, sst, hst, hinv, x, hx => by
      simp only [WSSHS.signAll, simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨r, hr, hx⟩ := hx
      rcases mem_support_interact_ok core aSpec arg f g pk sk hk sst hst hinv msg r hr with
        rfl | ⟨σ, sst', hst', rfl, hinv', hv⟩
      · simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
          mem_support_pure_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨hy₁, hy₂, hy₃⟩ := signAll_support pk sk hk msgs sst hst hinv y hy
        refine ⟨hy₁, by simp [hy₂], fun p hp σ pred hσ => ?_⟩
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp at hσ
        · exact hy₃ p hp σ pred hσ
      · simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
          mem_support_pure_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨hy₁, hy₂, hy₃⟩ := signAll_support pk sk hk msgs sst' hst' hinv' y hy
        refine ⟨hy₁, by simp [hy₂], fun p hp σ' pred hσ => ?_⟩
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp only [Option.some.injEq, Prod.mk.injEq] at hσ
          obtain ⟨rfl, rfl⟩ := hσ
          exact ⟨hv, rfl⟩
        · exact hy₃ p hp σ' pred hσ

/-- The check of one result under `f` (cf. `WSSHS.checkResult`). -/
def checkResultOf (pk : PublicKeyCore core) (msg : List Byte) :
    Option (SignatureCore gp.params.toParams core ×
      (List Byte × SignatureCore gp.params.toParams core)) → Bool
  | none => false
  | some (σ, pred) =>
      GeneralScheme.verifyInternal gp.slh (prims core f) msg σ pk && decide (pred = (msg, σ))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_fixedArg_checkResult (pk : PublicKeyCore core) (msg : List Byte)
    (r : Option (SignatureCore gp.params.toParams core ×
      (List Byte × SignatureCore gp.params.toParams core))) :
    simulateQ (fixedArgImpl core aSpec f g) ((scheme core aSpec arg).checkResult pk msg r) =
      pure (checkResultOf core f pk msg r) := by
  rcases r with _ | ⟨σ, pred⟩
  · simp [WSSHS.checkResult, checkResultOf]
  · simp only [WSSHS.checkResult, scheme_verify, simulateQ_bind, simulateQ_fixedArg_embed,
      simulateQ_unifFwd_verify, pure_bind, simulateQ_pure, checkResultOf]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed] [SampleableType core.SkPrf]
  [SampleableType core.PkSeed] in
/-- The verdict of the correctness experiment on good results is the abort-free bit. -/
theorem all_checkResultOf_eq (pk : PublicKeyCore core) (msgs : List (List Byte))
    (rs : List (Option (SignatureCore gp.params.toParams core ×
      (List Byte × SignatureCore gp.params.toParams core))))
    (hlen : rs.length = msgs.length) (hv : AllOk core f pk msgs rs) :
    ((msgs.zip rs).map fun p => checkResultOf core f pk p.1 p.2).all id = rs.all Option.isSome := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_map, List.all_eq_true, Function.comp, id]
  constructor
  · intro hall r hr
    rw [← List.map_snd_zip (l₁ := msgs) hlen.le, List.mem_map] at hr
    obtain ⟨⟨m, r'⟩, hp, rfl⟩ := hr
    have := hall _ hp
    cases r' with
    | none => simp [checkResultOf] at this
    | some σ => rfl
  · intro hall ⟨m, r⟩ hp
    have hmem := (List.of_mem_zip hp).2
    rcases r with _ | ⟨σ, pred⟩
    · exact absurd (hall _ hmem) (by simp)
    · obtain ⟨h₁, h₂⟩ := hv _ hp σ pred rfl
      simp [checkResultOf, h₁, h₂]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
/-- **Under fixed oracles the correctness experiment succeeds exactly when no interaction
aborts**: on the support of the joint experiment the two bits agree. -/
theorem jointExperiment_support (msgs : List (List Byte)) (x : Bool × Bool)
    (hx : x ∈ support (simulateQ (fixedArgImpl core aSpec f g)
      ((scheme core aSpec arg).jointExperiment msgs))) :
    x.1 = x.2 := by
  simp only [WSSHS.jointExperiment, scheme_keygen, scheme_hwBoot, scheme_swBoot, hwBoot, swBoot,
    simulateQ_bind, simulateQ_fixedArg_embed, simulateQ_unifFwd_keygen, simulateQ_unifFwd_boot,
    simulateQ_pure, bind_assoc, pure_bind, mem_support_bind_iff] at hx
  obtain ⟨skSeed, -, skPrf, -, pkSeed, -, hx⟩ := hx
  generalize hkg : GeneralScheme.keygenInternal gp.slh (prims core f) skSeed skPrf pkSeed = kg at hx
  obtain ⟨pk, sk⟩ := kg
  have hk : HonestKeys core f pk sk := by
    have h := honestKeys_keygenInternal core f skSeed skPrf pkSeed
    rw [hkg] at h
    exact h
  dsimp only at hx
  obtain ⟨Is, -, y, hy, rs, hrs, hx⟩ := hx
  have hinv : Inv core f pk sk ⟨pk, prepareAllOf core f sk Is⟩ ⟨prepareAllOf core f sk Is, none⟩ :=
    ⟨rfl, rfl, rfl, honestState_prepareAllOf core f sk Is⟩
  obtain ⟨-, hlen, hv⟩ := signAll_support core aSpec arg f g pk sk hk msgs _ _ hinv y hy
  rw [simulateQ_list_mapM] at hrs
  simp only [simulateQ_fixedArg_checkResult, List.mapM_pure, mem_support_pure_iff] at hrs
  rw [mem_support_pure_iff] at hx
  subst hrs hx
  exact all_checkResultOf_eq core f pk msgs y.1 hlen hv

end interaction

/-! ### Correctness under the runtime with the argument's oracle -/

section rom

variable (c : (hashSpec core).QueryCache) (msgs : List (List Byte))

/-- The two bits of the joint experiment agree with probability one under
`argRuntime core aSpec c`, for every cache `c` and every argument system. -/
theorem jointExperiment_agree :
    (argRuntime core aSpec c).evalDist ((scheme core aSpec arg).jointExperiment msgs)
      {x | x.1 = x.2} = 1 := by
  refine (argRuntime_evalDist_eq_one_iff core aSpec c _ _).2 fun f _ g => ?_
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_iff]
  exact jointExperiment_support core aSpec arg f g msgs

/-- The abort-free experiment is the second component of the joint experiment, in distribution
under the handler of the world with the argument's oracle (the final checks are discarded). -/
theorem abortFreeExperiment_evalDistEq :
    (simulateQ (argWorldImpl core aSpec)
      ((scheme core aSpec arg).abortFreeExperiment msgs)).run' (c, ∅) =ᵈ
      (simulateQ (argWorldImpl core aSpec)
        (Prod.snd <$> (scheme core aSpec arg).jointExperiment msgs)).run' (c, ∅) := by
  simp only [WSSHS.abortFreeExperiment, WSSHS.jointExperiment, simulateQ_bind, simulateQ_pure,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  refine EvalDistEq.bind_congr_of_support _ fun a _ => ?_
  refine EvalDistEq.bind_congr_of_support _ fun b _ => ?_
  refine EvalDistEq.bind_congr_of_support _ fun d _ => ?_
  refine EvalDistEq.bind_congr_of_support _ fun e _ => ?_
  exact (EvalDistEq.bind_const _ _).symm

/-- **Main statement: the correctness experiment succeeds exactly with the probability that no
interaction aborts**, under `argRuntime core aSpec c` for every cache `c` and every argument
system `arg`. -/
theorem correctnessExperiment_eq_abortFree :
    (argRuntime core aSpec c).evalDist ((scheme core aSpec arg).correctnessExperiment msgs)
        {true} =
      (argRuntime core aSpec c).evalDist ((scheme core aSpec arg).abortFreeExperiment msgs)
        {true} := by
  have hagree := jointExperiment_agree core aSpec arg c msgs
  rw [argRuntime_evalDist, ← prEvent_eq_evalDist_of_discrete] at hagree
  rw [argRuntime_evalDist, argRuntime_evalDist,
    (abortFreeExperiment_evalDistEq core aSpec arg c msgs).evalDist_eq,
    WSSHS.correctnessExperiment_eq_map_fst, ← prEvent_eq_evalDist_singleton,
    ← prEvent_eq_evalDist_singleton]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map] at hagree ⊢
  rw [prEvent_eq_one_iff] at hagree
  exact prEvent_congr_of_support _ _ _ fun x hx => by rw [hagree x hx]

/-- The probability that some interaction aborts on the message list `msgs`. -/
noncomputable def abortProbability : ℝ≥0∞ :=
  (argRuntime core aSpec c).evalDist ((scheme core aSpec arg).abortFreeExperiment msgs) {false}

/-- The correctness error of the scheme: the largest abort probability over all lists of `ℓ`
messages. -/
noncomputable def correctnessError (ℓ : ℕ) : ℝ≥0∞ :=
  ⨆ (msgs : List (List Byte)) (_ : msgs.length = ℓ), abortProbability core aSpec arg c msgs

/-- **The software-assisted scheme has correctness error `correctnessError core aSpec arg c`**
under `argRuntime core aSpec c`, for every cache `c` and every argument system. -/
theorem correct :
    (scheme core aSpec arg).Correct (argRuntime core aSpec c)
      (correctnessError core aSpec arg c) := by
  intro msgs
  rw [correctnessExperiment_eq_abortFree]
  have hsplit : (argRuntime core aSpec c).evalDist
      ((scheme core aSpec arg).abortFreeExperiment msgs) {true} =
        1 - abortProbability core aSpec arg c msgs := by
    rw [abortProbability, argRuntime_evalDist, ← prEvent_eq_evalDist_singleton,
      ← prEvent_eq_evalDist_singleton, ← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ fun b => by cases b <;> simp
  rw [hsplit, correctnessError]
  exact tsub_le_tsub_left (le_iSup₂ (f := fun (l : List (List Byte))
    (_ : l.length = msgs.length) => abortProbability core aSpec arg c l) msgs rfl) 1

/-- The instance for the random-oracle runtime (`c = ∅`). -/
theorem correct_rom :
    (scheme core aSpec arg).Correct (argRuntime core aSpec ∅) (correctnessError core aSpec arg ∅) :=
  correct core aSpec arg ∅

/-- The instance for fixed hash functions `f` and a random argument oracle. -/
theorem correct_fixed (f : HashFns core) :
    (scheme core aSpec arg).Correct (fixedArgRuntime core aSpec f)
      (correctnessError core aSpec arg (fullCache core f)) :=
  correct core aSpec arg _

end rom

/-! ### Where completeness enters: aborts are grind failures

The statements above hold for every argument system. Completeness of the argument system is what
makes the abort probability of the software-assisted scheme that of the hardware-only scheme:
with a complete argument the verifier never rejects the honest proof of a true statement, so an
interaction aborts only if the grind fails, and the grind is the one of `SignAndUpdate` on the
same prepared list. This section proves the support-level version of that claim. -/

section completeness

variable (f : HashFns core) (g : QueryImpl aSpec Id)

/-- Completeness for the fixed oracles `f` and `g`: every proof the prover can produce for a
statement in the language of first hits is accepted by the verifier. -/
def CompleteOn : Prop :=
  ∀ x : GrindStatement gp core, grindLangPure core f x = true →
    ∀ π ∈ support (simulateQ (fixedArgImpl core aSpec f g) (arg.prove x)),
      simulateQ g (arg.verify x π) = true

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [∀ t, SampleableType (aSpec.Range t)] [SampleableType core.SkSeed] [SampleableType core.SkPrf]
  [SampleableType core.PkSeed] in
theorem simulateQ_fixedArg_completenessFailure (x : GrindStatement gp core) :
    simulateQ (fixedArgImpl core aSpec f g) (arg.completenessFailure (grindLang core) x) = (do
      let π ← simulateQ (fixedArgImpl core aSpec f g) (arg.prove x)
      pure (grindLangPure core f x && !simulateQ g (arg.verify x π))) := by
  simp only [NIArg.completenessFailure, simulateQ_bind]
  rw [fixedArgImpl, QueryImpl.simulateQ_add_liftComp_left, ← fixedArgImpl,
    simulateQ_unifFwd_grindLang, pure_bind]
  simp only [simulateQ_fixedArg_liftComp_arg, pure_bind, simulateQ_pure]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Completeness under `argRuntime core aSpec c` (`NIArg.Complete`) gives `CompleteOn f g` for
every `f` agreeing with `c` and every `g`. -/
theorem completeOn_of_complete (c : (hashSpec core).QueryCache)
    (h : arg.Complete (grindLang core) (argRuntime core aSpec c))
    (hf : QueryCache.AgreesWithFn f c) : CompleteOn core aSpec arg f g := by
  intro x hx π hπ
  have h1 := h x
  rw [argRuntime_evalDist, ← prEvent_eq_evalDist_singleton] at h1
  have h2 : Pr{let b ← (simulateQ (argWorldImpl core aSpec)
      (arg.completenessFailure (grindLang core) x)).run' (c, ∅)}[¬ b = true] = 1 := by
    rw [prEvent_not_eq_one_sub, h1, tsub_zero]
  rw [prEvent_eq_evalDist_of_discrete, evalDist_argWorldImpl_run'_eq_one_iff] at h2
  have h3 := h2 f hf g
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_iff,
    simulateQ_fixedArg_completenessFailure] at h3
  have h4 := h3 (grindLangPure core f x && !simulateQ g (arg.verify x π))
    (by rw [mem_support_bind_iff]; exact ⟨π, hπ, by simp⟩)
  simpa [hx] using h4

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
/-- **With a complete argument system, an honest interaction aborts only if a grind fails**: if
`⊥` is in the support of the interaction, there is a nonce for which the hardware-only grind
`grindOf` of `SignAndUpdate` on the same prepared list, message and derived seed fails. (The
proof takes the nonce of an aborting trace; the statement only records that one exists.) -/
theorem interact_abort (hc : CompleteOn core aSpec arg f g) (pk : PublicKeyCore core)
    (sk : SecretKeyCore core) (hk : HonestKeys core f pk sk) (sst : SwState gp core)
    (hst : HwStateSW gp core) (hinv : Inv core f pk sk sst hst) (msg : List Byte)
    (hr : none ∈ support (simulateQ (fixedArgImpl core aSpec f g)
      ((scheme core aSpec arg).interact sk sst hst msg))) :
    ∃ Opt : core.Opt,
      grindOf core f (SecretKeyCore.pk core sk) hst.prep msg (core.prfW sk.skPrf Opt msg) = none := by
  obtain ⟨Opt, ⟨hg, -⟩ | ⟨ctr, i, R, d, hg, π, hπ, ⟨hrej, -⟩ | ⟨-, I', hnone⟩⟩⟩ :=
    mem_support_interact core aSpec arg f g pk sk hk sst hst hinv msg none hr
  · refine ⟨Opt, ?_⟩
    rw [grindOf_eq_none_iff, ← hinv.prep_eq, ← hk.1]
    exact hg
  · exact absurd (hc _ (grindLangPure_of_grindFromPure core f _ _ msg _ ctr i R d hg) π hπ)
      (by simp [hrej])
  · exact absurd hnone (by simp)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [∀ t, SampleableType (aSpec.Range t)] in
/-- The same, as a statement about the hardware-only scheme: whenever the interaction can abort,
`SignAndUpdate` of the hardware-only scheme on the same prepared list can abort. -/
theorem signAndUpdate_abort_of_interact_abort (hc : CompleteOn core aSpec arg f g)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (hk : HonestKeys core f pk sk)
    (sst : SwState gp core) (hst : HwStateSW gp core) (hinv : Inv core f pk sk sst hst)
    (msg : List Byte)
    (hr : none ∈ support (simulateQ (fixedArgImpl core aSpec f g)
      ((scheme core aSpec arg).interact sk sst hst msg))) :
    none ∈ support (simulateQ (unifFwdAnswerImpl f)
      (signAndUpdate core sk hst.prep msg : OracleComp (romSpec core) _)) := by
  obtain ⟨Opt, hg⟩ := interact_abort core aSpec arg f g hc pk sk hk sst hst hinv msg hr
  rw [simulateQ_unifFwd_signAndUpdate, mem_support_bind_iff]
  refine ⟨Opt, by simp, ?_⟩
  rw [simulateQ_unifFwd_signFromSeed, hg]
  simp

end completeness

end Proof

end SphincsG.SW
