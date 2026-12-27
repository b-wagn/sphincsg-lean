import SphincsG.SW.Proof.Correctness
import SphincsG.SW.Proof.Pure.Replay
import SphincsG.SW.Proof.Internalize.Simulation

/-!
# Correctness (software-assisted), step 1: the verifier accepts almost surely

The correctness theorem of the software-assisted scheme (`Correctness/Hardware.lean`) reduces
the correctness experiment of the software-assisted scheme to that of the hardware-only scheme.
The one place where the argument system enters is the second hardware move: the hardware runs
the verifier on the proof the software produced and aborts if it rejects. This file shows that,
with an argument system complete relative to the current hash cache (`CompleteFrom`: complete
for every instantiation of the scheme's hash functions agreeing with the cache; for the total
cache of `f`, complete for the fixed functions `f`), the verifier accepts *almost surely* under
the lazy random oracles from that cache and any argument table, as long as the statement is in
the language for every such instantiation (`proveVerify_accepts`). The tool is the two-oracle
bridge of `Proof/Correctness.lean`, generalized from an empty argument table to an arbitrary one
(`evalDist_argWorldImpl_run'_eq_one_iff'`).

The premise on the statement is supplied by the grind: a run of the software's grind that
returned a hit has cached all of its queries, so every hash function agreeing with its final cache
evaluates the pure grind to the same hit (`grindFrom_agrees`), and the statement of the hit is in
the language of first hits under every such function.
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR.ITSRGRCS.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]

/-! ### The two-oracle bridge from arbitrary caches -/

/-- **The two-oracle bridge from arbitrary caches**: an event has probability one under the
handler of the world with the argument's oracle, started from the caches `(c, a)`, iff it has
probability one under `fixedArgImpl f g` for every `f` agreeing with `c` and every `g` agreeing
with `a`. (`evalDist_argWorldImpl_run'_eq_one_iff` is the case `a = ∅`.) -/
theorem evalDist_argWorldImpl_run'_eq_one_iff' (c : (hashSpec core).QueryCache)
    (a : aSpec.QueryCache) {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (oa : OracleComp (romSpec core + aSpec) α) (p : α → Prop) :
    𝒟[(simulateQ (argWorldImpl core aSpec) oa).run' (c, a)] {x | p x} = 1 ↔
      ∀ f : HashFns core, QueryCache.AgreesWithFn f c →
        ∀ g : QueryImpl aSpec Id, QueryCache.AgreesWithFn g a →
          𝒟[simulateQ (fixedArgImpl core aSpec f g) oa] {x | p x} = 1 := by
  have h : (simulateQ (argWorldImpl core aSpec) oa).run' (c, a) =
      (simulateQ (hashSpec core).romImpl ((simulateQ (roInImpl core aSpec) oa).run' a)).run' c := by
    simp only [StateT.run'_eq, argWorldImpl_run, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [h, evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff]
  refine forall₂_congr fun f hf => ?_
  rw [StateT.run'_eq, simulateQ_map, simulateQ_unifFwd_roInImpl_run, ← StateT.run'_eq,
    evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff]
  refine forall₂_congr fun g hg => ?_
  rw [simulateQ_unifFwd_toArg]

/-! ### The prover followed by the verifier -/

variable {Pf : Type} (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A hash function agreeing with a larger cache agrees with a smaller one. -/
theorem agreesWithFn_of_le {f : HashFns core} {c c' : (hashSpec core).QueryCache} (h : c ≤ c')
    (hf : QueryCache.AgreesWithFn f c') : QueryCache.AgreesWithFn f c :=
  fun _ _ ht => hf (h ht)

/-- **Completeness relative to a cache**: the argument system is complete (`CompleteOn`) for the
language of first hits under every instantiation `f` of the scheme's hash functions that agrees
with the cache `c`, and every argument oracle `g`. For `c = fullCache core f` this is
completeness for the fixed functions `f`. -/
def CompleteFrom (c : (hashSpec core).QueryCache) : Prop :=
  ∀ f : HashFns core, QueryCache.AgreesWithFn f c →
    ∀ g : QueryImpl aSpec Id, CompleteOn core aSpec arg f g

variable {core aSpec arg} in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [DecidableEq κ]
  [(t : κ) → SampleableType (aSpec.Range t)] in
theorem CompleteFrom.mono {c c' : (hashSpec core).QueryCache}
    (h : CompleteFrom core aSpec arg c) (hle : c ≤ c') : CompleteFrom core aSpec arg c' :=
  fun f hf g => h f (agreesWithFn_of_le core hle hf) g

/-- The prover followed by the verifier on its proof: the program of the world with the
argument's oracle that the second hardware move evaluates (after the first move and the grind)
before deciding whether to sign. -/
def proveVerify (x : GrindStatement gp core) : OracleComp (romSpec core + aSpec) Bool := do
  let π ← arg.prove x
  liftComp (arg.verify x π) (romSpec core + aSpec)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ]
  [(t : κ) → SampleableType (aSpec.Range t)] in
theorem simulateQ_fixedArg_proveVerify (f : HashFns core) (g : QueryImpl aSpec Id)
    (x : GrindStatement gp core) :
    simulateQ (fixedArgImpl core aSpec f g) (proveVerify core aSpec arg x) =
      simulateQ (fixedArgImpl core aSpec f g) (arg.prove x) >>= fun π =>
        pure (simulateQ g (arg.verify x π)) := by
  simp only [proveVerify, simulateQ_bind, simulateQ_fixedArg_liftComp_arg]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The prover followed by the verifier, interpreted in the scheme's world with the argument's
table as explicit state. -/
theorem roInImpl_proveVerify_run (x : GrindStatement gp core) (a : aSpec.QueryCache) :
    (simulateQ (roInImpl core aSpec) (proveVerify core aSpec arg x)).run a =
      (simulateQ (roInImpl core aSpec) (arg.prove x)).run a >>= fun p =>
        liftComp ((simulateQ aSpec.randomOracle (arg.verify x p.1)).run p.2) (romSpec core) := by
  simp only [proveVerify, simulateQ_bind, StateT.run_bind, roInImpl_liftComp_arg_run]

/-- **With a complete argument system the verifier accepts the honest proof almost surely**,
from any caches `(c, a)` of the two oracle families, for a statement in the language of first
hits under every hash function agreeing with `c`: every run of the prover followed by the
verifier (interpreted in the scheme's world and simulated by the lazy random oracle from `c`)
ends with the verdict `true`. -/
theorem proveVerify_accepts (x : GrindStatement gp core) (c : (hashSpec core).QueryCache)
    (a : aSpec.QueryCache) (hc : CompleteFrom core aSpec arg c)
    (hx : ∀ f : HashFns core, QueryCache.AgreesWithFn f c → grindLangPure core f x = true) :
    ∀ z ∈ support ((simulateQ (Hrom core)
      ((simulateQ (roInImpl core aSpec) (proveVerify core aSpec arg x)).run a)).run c),
      z.1.1 = true := by
  have h1 : 𝒟[(simulateQ (argWorldImpl core aSpec) (proveVerify core aSpec arg x)).run' (c, a)]
      {b | b = true} = 1 := by
    rw [evalDist_argWorldImpl_run'_eq_one_iff']
    intro f hf g _
    rw [OracleComp.evalDist_apply_setOf_eq_one_iff_forall_mem_support,
      simulateQ_fixedArg_proveVerify]
    intro b hb
    rw [mem_support_bind_iff] at hb
    obtain ⟨π, hπ, hb⟩ := hb
    rw [mem_support_pure_iff] at hb
    subst hb
    exact hc f hf g x (hx f hf) π hπ
  rw [StateT.run'_eq, argWorldImpl_run, Functor.map_map,
    OracleComp.evalDist_apply_setOf_eq_one_iff_forall_mem_support] at h1
  intro z hz
  exact h1 _ (by rw [support_map]; exact Set.mem_image_of_mem _ hz)

/-- Completeness under `argRuntime core aSpec c` gives `CompleteFrom c`. -/
theorem completeFrom_of_complete (c : (hashSpec core).QueryCache)
    (h : arg.Complete (grindLang core) (argRuntime core aSpec c)) :
    CompleteFrom core aSpec arg c :=
  fun f hf g => completeOn_of_complete core aSpec arg f g c h hf

/-! ### A run of the grind determines the pure grind -/

variable {core}

/-- Every hash function agreeing with the final cache of a grinding attempt evaluates the pure
attempt to the same result. -/
theorem grindStep_agrees {pk : PublicKeyCore core} {Is : Instances gp} {msg : List Byte}
    {W : core.W} {ctr : ℕ} {c : (hashSpec core).QueryCache}
    {z : (core.Y × Bytes gp.params.toParams.m × Option (Fin gp.params.B)) ×
      (hashSpec core).QueryCache}
    (hz : z ∈ support ((simulateQ (Hrom core) (grindStep core pk Is msg W ctr)).run c))
    {f : HashFns core} (hf : QueryCache.AgreesWithFn f z.2) :
    grindStepPure core f pk Is msg W ctr = z.1 := by
  simp only [grindStep, hgrind_eq, hmsg_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure] at hz
  obtain ⟨⟨R, c₁⟩, hR, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨⟨d, c₂⟩, hd, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rw [mem_support_pure_iff] at hz
  subst hz
  rw [simulateQ_spec_query, Hrom_inr] at hR hd
  simp only at hR hd hf
  have h₁ := randomOracle_replay.mem_support_randomOracle_run_generic hR
  have h₂ := randomOracle_replay.mem_support_randomOracle_run_generic hd
  have hfR : f (.inr (W, ctr)) = R := hf (QueryCache.le_def.1 h₂.2 h₁.1)
  have hfd : f (.inl (.hmsg R pk.pkSeed pk.pkRoot msg)) = d := hf h₂.1
  simp only [grindStepPure]
  rw [hfR, hfd]

/-- **A run of the grind determines the pure grind**: every hash function agreeing with the final
cache of a run of the software's grind evaluates the pure grind to the result of that run. -/
theorem grindFrom_agrees {pk : PublicKeyCore core} {Is : Instances gp} {msg : List Byte}
    {W : core.W} :
    ∀ (ctr fuel : ℕ) {c : (hashSpec core).QueryCache}
      {z : Option (ℕ × Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) ×
        (hashSpec core).QueryCache},
      z ∈ support ((simulateQ (Hrom core) (grindFrom core pk Is msg W ctr fuel)).run c) →
      ∀ {f : HashFns core}, QueryCache.AgreesWithFn f z.2 →
        grindFromPure core f pk Is msg W ctr fuel = z.1
  | _, 0, c, z, hz, f, _ => by
      simp only [grindFrom, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      rfl
  | ctr, fuel + 1, c, z, hz, f, hf => by
      simp only [grindFrom, simulateQ_bind, StateT.run_bind] at hz
      obtain ⟨⟨⟨R, d, slot?⟩, c₁⟩, hstep, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have hc₁ : c₁ ≤ z.2 := cache_le_of_mem core hz
      have hs := grindStep_agrees hstep (f := f) fun _ _ h => hf (QueryCache.le_def.1 hc₁ h)
      simp only [grindFromPure, hs]
      rcases slot? with _ | i
      · exact grindFrom_agrees (ctr + 1) fuel hz hf
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        rfl

/-! ### Key generation -/

variable (core) [SampleableType core.SkSeed] [SampleableType core.SkPrf]
  [SampleableType core.PkSeed] in
/-- Key generation returns the public key carried inside the secret key. -/
theorem keygen_run_pk (c : (hashSpec core).QueryCache) :
    ∀ z ∈ support ((simulateQ (Hrom core) (keygen core)).run c),
      z.1.1 = SecretKeyCore.pk core z.1.2 := by
  intro z hz
  simp only [keygen, GeneralScheme.keygenInternalM, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hz
  rfl

end SphincsG.SW.Proof
