import SphincsG.HW.Scheme.SphincsG

/-!
# Runtimes of the software-assisted analysis: programmed caches and fixed hash functions

The hardware-only development evaluates every experiment under the lazy random-oracle runtime
`runtime core = ProbCompRuntime.rom (hashSpec core)` (from the empty cache). The
software-assisted decomposition is proved for the same lazy handler started from an *arbitrary*
initial cache `c` (`romRuntime core c`). Two instances matter:

* `c = ∅`: the random-oracle model (`romRuntime_empty`);
* `c = fullCache core f`, the *total* cache of a function `f` answering every hash oracle: every
  query is answered from the cache and nothing is ever sampled, so this is the standard model
  with the hash functions instantiated by `f` (`fixedRuntime core f`). The sanity theorem
  `fixedRuntime_evalDist` checks this claim: under `fixedRuntime core f` an experiment has the
  distribution of its simulation by the fixed functions `f` (`fixedImpl`), with no cache at all.

Why two runtimes (manuscript notes §2.1, decided 2026-10-29 and 2026-11-05): the argument system
is sound for the *concrete* language of first hits, i.e. under `fixedRuntime core f` for the
deployed hash `f`; the ITSR-GRCS bound is proved in the random-oracle model, i.e. under
`romRuntime core ∅`. The decomposition theorem is stated for the fixed-function runtime
(`SW/Statements/Security.lean`), the ITSR-GRCS bound for the random-oracle runtime
(`SW/Statements/RomTerm.lean`), and `SW/Proof/Main.lean` explains why the two cannot be combined
inside Lean.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

open SphincsG

/-! ### Generic: the lazy random oracle on a total cache is a fixed function -/

section generic

variable {ι : Type} [DecidableEq ι] (hashSpec : OracleSpec ι)
  [∀ t : hashSpec.Domain, SampleableType (hashSpec.Range t)]

/-- The total cache of a function `f`: every point is programmed. -/
def fullCacheOf (f : (t : hashSpec.Domain) → hashSpec.Range t) : hashSpec.QueryCache :=
  QueryCache.ofFn fun t => some (f t)

omit [DecidableEq ι] [(t : hashSpec.Domain) → SampleableType (hashSpec.Range t)] in
@[simp] lemma fullCacheOf_apply (f : (t : hashSpec.Domain) → hashSpec.Range t)
    (t : hashSpec.Domain) : fullCacheOf hashSpec f t = some (f t) := rfl

/-- The fixed-function implementation of `unifSpec + hashSpec` in `ProbComp`: uniform sampling
passes through, a hash query `t` is answered by `f t`. -/
def fixedImplOf (f : (t : hashSpec.Domain) → hashSpec.Range t) :
    QueryImpl (unifSpec + hashSpec) ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp +
    (fun t => (pure (f t) : ProbComp (hashSpec.Range t)) : QueryImpl hashSpec ProbComp)

omit [DecidableEq ι] [(t : hashSpec.Domain) → SampleableType (hashSpec.Range t)] in
@[simp] lemma fixedImplOf_inl (f : (t : hashSpec.Domain) → hashSpec.Range t) (n : ℕ) :
    fixedImplOf hashSpec f (.inl n) = (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp [fixedImplOf]

omit [DecidableEq ι] [(t : hashSpec.Domain) → SampleableType (hashSpec.Range t)] in
@[simp] lemma fixedImplOf_inr (f : (t : hashSpec.Domain) → hashSpec.Range t)
    (t : hashSpec.Domain) : fixedImplOf hashSpec f (.inr t) = pure (f t) := by
  simp [fixedImplOf]

/-- **The lazy random oracle on a total cache is the fixed function.** Simulating `oa` with
`hashSpec.romImpl` from the total cache of `f` never samples a hash value and leaves the cache
unchanged: it is the simulation of `oa` by the fixed functions `f`. -/
theorem simulateQ_romImpl_run_fullCacheOf (f : (t : hashSpec.Domain) → hashSpec.Range t)
    {α : Type} (oa : OracleComp (unifSpec + hashSpec) α) :
    (simulateQ hashSpec.romImpl oa).run (fullCacheOf hashSpec f) =
      (·, fullCacheOf hashSpec f) <$> simulateQ (fixedImplOf hashSpec f) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      rcases t with n | t
      · rw [roSim.run_apply_inl, fixedImplOf_inl]
        simp only [bind_map_left]
        exact bind_congr fun u => ih u
      · rw [OracleSpec.romImpl_apply_inr, randomOracle.run_eq, fullCacheOf_apply, fixedImplOf_inr]
        simp only [pure_bind]
        exact ih (f t)

end generic

/-! ### The runtimes of SPHINCS-G -/

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The lazy random-oracle runtime for all SPHINCS-G hash oracles, started from the initial cache
`c` (the random oracle *programmed* at the points of `c`). -/
noncomputable abbrev romRuntime (c : (hashSpec core).QueryCache) :
    ProbCompRuntime (OracleComp (romSpec core)) :=
  ProbCompRuntime.rom (hashSpec core) c

/-- From the empty cache, `romRuntime` is the random-oracle runtime of the hardware-only
development. -/
lemma romRuntime_empty : romRuntime core ∅ = runtime core := rfl

/-- A fixed instantiation of all hash oracles of the scheme (`T_ℓ`, `H_msg`, `H^grind`): one
function per hash oracle. (`PRF`/`PRF_msg` are pure fields of `core`, not oracles.) -/
abbrev HashFns := (t : (hashSpec core).Domain) → (hashSpec core).Range t

/-- The total cache of the hash functions `f`. -/
def fullCache (f : HashFns core) : (hashSpec core).QueryCache := fullCacheOf (hashSpec core) f

/-- **The fixed-function runtime**: the hash oracles are answered by the fixed functions `f`.
It is the lazy random-oracle runtime on the total cache of `f`, so every statement proved for
`romRuntime core c` with an arbitrary `c` applies to it. -/
noncomputable abbrev fixedRuntime (f : HashFns core) : ProbCompRuntime (OracleComp (romSpec core)) :=
  romRuntime core (fullCache core f)

/-- The fixed-function implementation of the scheme's world: uniform sampling passes through,
hash queries are answered by `f`. -/
def fixedImpl (f : HashFns core) : QueryImpl (romSpec core) ProbComp :=
  fixedImplOf (hashSpec core) f

/-- **Sanity: the fixed-function runtime is function evaluation.** Under `fixedRuntime core f`
an experiment has the distribution of its simulation by the fixed functions `f`. -/
theorem fixedRuntime_evalDist (f : HashFns core) {α : Type} [MeasurableSpace α]
    (oa : OracleComp (romSpec core) α) :
    (fixedRuntime core f).evalDist oa = 𝒟[simulateQ (fixedImpl core f) oa] := by
  rw [fixedRuntime, romRuntime, ProbCompRuntime.rom_evalDist, StateT.run'_eq, fullCache,
    simulateQ_romImpl_run_fullCacheOf, Functor.map_map]
  simp [fixedImpl]

end SphincsG.SW
