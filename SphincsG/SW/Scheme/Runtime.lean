import SphincsG.HW.Scheme.SphincsG

/-!
# Runtimes of the software-assisted analysis: programmed caches, fixed hash functions, and the
argument's random oracle

Two oracle worlds occur in the software-assisted development:

* the **scheme's world** `romSpec core`: uniform sampling and the scheme's hash oracles (`T_ℓ`,
  `H_msg`, `H^grind`). The games of PRF_msg, ITSR-GRCS and FORS-HT live here;
* the **world with the argument's oracle** `romSpec core + aSpec`, which adds the random oracle
  `aSpec` of the argument system (`Scheme/Argument.lean`). The scheme, the forgery game and the
  soundness game live here.

## The scheme's hash oracles: `romRuntime`, `fixedRuntime`

`romRuntime core c` answers the scheme's hash oracles by the lazy random-oracle handler started
from an *arbitrary* initial cache `c`. Two instances matter:

* `c = ∅`: the random-oracle model (`romRuntime_empty`), the runtime of the hardware-only
  development and of the random-oracle bound on ITSR-GRCS;
* `c = fullCache core f`, the *total* cache of a function `f` answering every hash oracle: every
  query is answered from the cache and nothing is ever sampled, so this is the standard model
  with the hash functions instantiated by `f` (`fixedRuntime core f`). The sanity theorem
  `fixedRuntime_evalDist` checks this claim: under `fixedRuntime core f` an experiment has the
  distribution of its simulation by the fixed functions `f` (`fixedImpl`), with no cache at all.

## The argument's oracle: `argRuntime`, `fixedArgRuntime`

`argRuntime core aSpec c` evaluates an experiment of the world `romSpec core + aSpec` by
answering the scheme's hash oracles as `romRuntime core c` does, and the argument's oracle by a
lazy random oracle with a table of its own, started from the **empty** table. So the argument's
oracle is a uniformly random function, independent of the scheme's hash functions, and the same
for all parties of an experiment (adversary, hardware, final checks).
`fixedArgRuntime core aSpec f := argRuntime core aSpec (fullCache core f)`: the scheme's hash
functions are the fixed functions `f`, the argument's oracle is a random oracle.

That the argument's oracle is independent of the scheme's hash functions is a modelling
assumption: in a deployment both are built from concrete hash functions and have to be
domain-separated.

## Which runtime is used where

The decomposition theorem (`Statements/Security.lean`, `Proof/Main.lean`) is stated for fixed
hash functions `f`: its forgery and soundness terms are read under `fixedArgRuntime core aSpec f`,
its PRF, ITSR-GRCS and FORS-HT terms under `fixedRuntime core f` (the reductions simulate the
argument's oracle themselves). It is proved from an arbitrary initial cache `c`. The
random-oracle bound on ITSR-GRCS (`Statements/RomTerm.lean`) is stated under `romRuntime core ∅`.
`Proof/Main.lean` explains why the scheme's hash functions are fixed in the first theorem and
random in the second, and why the two cannot be combined inside Lean.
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
noncomputable abbrev fixedRuntime (f : HashFns core) : ProbCompRuntime (OracleComp
    (romSpec core)) :=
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

/-! ### The runtime of the world with the argument's oracle -/

section argRuntime

variable {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]

/-- The handler of the world with the argument's oracle: the scheme's world is handled by the
lazy random-oracle handler on the first cache, the argument's oracle by a lazy random oracle on
the second cache. -/
def argWorldImpl :
    QueryImpl (romSpec core + aSpec)
      (StateT ((hashSpec core).QueryCache × aSpec.QueryCache) ProbComp) :=
  (hashSpec core).romImpl.parallelStateT aSpec.randomOracle

/-- **The runtime of the world with the argument's oracle**: the scheme's hash oracles are the
lazy random oracle started from the initial cache `c`, the argument's oracle is a lazy random
oracle started from the empty cache. -/
noncomputable def argRuntime (c : (hashSpec core).QueryCache) :
    ProbCompRuntime (OracleComp (romSpec core + aSpec)) where
  toMeasureSemanticsVia :=
    { Sem := StateT ((hashSpec core).QueryCache × aSpec.QueryCache) ProbComp
      instMonadSem := inferInstance
      interpret := simulateQ' (argWorldImpl core aSpec)
      observe := fun mx => 𝒟[StateT.run' mx (c, ∅)]
      observe_apply_univ_le_one := fun mx => _root_.evalDist_apply_univ_le_one (StateT.run' mx (c,
      ∅)) }
  toProbCompLift := ProbCompLift.ofMonadLift _
  evalDist_map_eq f hf mx := by
    change 𝒟[StateT.run' (simulateQ (argWorldImpl core aSpec) (f <$> mx)) (c, ∅)] =
      (𝒟[StateT.run' (simulateQ (argWorldImpl core aSpec) mx) (c, ∅)]).map f
    simp only [simulateQ_map, StateT.run'_map', evalDist_map _ hf]

/-- The runtime observes the simulation by `argWorldImpl` from the caches `(c, ∅)`. -/
lemma argRuntime_evalDist (c : (hashSpec core).QueryCache) {α : Type} [MeasurableSpace α]
    (oa : OracleComp (romSpec core + aSpec) α) :
    (argRuntime core aSpec c).evalDist oa =
      𝒟[(simulateQ (argWorldImpl core aSpec) oa).run' (c, ∅)] :=
  rfl

/-- **The runtime with fixed hash functions and a random argument oracle**: the scheme's hash
oracles are answered by the fixed functions `f`, the argument's oracle is a random oracle. -/
noncomputable abbrev fixedArgRuntime (f : HashFns core) :
    ProbCompRuntime (OracleComp (romSpec core + aSpec)) :=
  argRuntime core aSpec (fullCache core f)

end argRuntime

end SphincsG.SW
