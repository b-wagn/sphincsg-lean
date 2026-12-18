import SphincsG.SW.Scheme.Runtime
import SphincsG.HW.Proof.Infrastructure

/-!
# The argument's oracle inside the scheme's world

The runtime of the world with the argument's oracle (`argRuntime`, `Scheme/Runtime.lean`)
answers the argument's oracle by a lazy random oracle next to the scheme's hash oracles. This
file moves that lazy sampling *into the program*: `roInImpl` interprets a program of the world
`romSpec core + aSpec` as a program of the scheme's world `romSpec core` that carries the table
of the argument's oracle as explicit state and samples fresh entries with the uniform-sampling
oracle. `argRuntime_evalDist_eq` states that evaluating the original program under `argRuntime`
is evaluating the interpreted program, started from the empty table, under `romRuntime`.

This is what lets the decomposition for `scheme` be derived from the pure-gate decomposition
(`Proof/Pure/`), which lives in the scheme's world.
-/

open OracleComp OracleSpec SLHDSA MeasureTheory

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]

/-- The lazy random oracle of the argument as a handler in the scheme's world: the table is the
state, fresh entries are sampled with the uniform-sampling oracle. -/
def argLazy : QueryImpl aSpec (StateT aSpec.QueryCache (OracleComp (romSpec core))) :=
  fun t => StateT.mk fun a => liftComp ((aSpec.randomOracle t).run a) (romSpec core)

/-- Interpret a program of the world with the argument's oracle in the scheme's world: scheme
queries are forwarded, queries to the argument's oracle are answered by `argLazy`. -/
def roInImpl :
    QueryImpl (romSpec core + aSpec) (StateT aSpec.QueryCache (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + argLazy core aSpec

/-- A scheme-world query under `argWorldImpl`. -/
lemma argWorldImpl_inl_run (t : (romSpec core).Domain) (c : (hashSpec core).QueryCache)
    (a : aSpec.QueryCache) :
    (argWorldImpl core aSpec (.inl t)).run (c, a) =
      (fun p : (romSpec core).Range t × (hashSpec core).QueryCache => (p.1, (p.2, a))) <$>
        ((hashSpec core).romImpl t).run c := rfl

/-- A query to the argument's oracle under `argWorldImpl`. -/
lemma argWorldImpl_inr_run (t : aSpec.Domain) (c : (hashSpec core).QueryCache)
    (a : aSpec.QueryCache) :
    (argWorldImpl core aSpec (.inr t)).run (c, a) =
      (fun p : aSpec.Range t × aSpec.QueryCache => (p.1, (c, p.2))) <$>
        (aSpec.randomOracle t).run a := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A scheme-world query under `roInImpl` is forwarded. -/
lemma roInImpl_inl_run (t : (romSpec core).Domain) (a : aSpec.QueryCache) :
    (roInImpl core aSpec (.inl t)).run a =
      (fun u => (u, a)) <$> (liftM ((romSpec core).query t) : OracleComp (romSpec core) _) := by
  simp [roInImpl, map_eq_bind_pure_comp]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A query to the argument's oracle under `roInImpl` is answered by lazy sampling. -/
lemma roInImpl_inr_run (t : aSpec.Domain) (a : aSpec.QueryCache) :
    (roInImpl core aSpec (.inr t)).run a =
      liftComp ((aSpec.randomOracle t).run a) (romSpec core) := rfl

/-- The handler of the world with the argument's oracle factors through `roInImpl`: simulating
with `argWorldImpl` is interpreting with `roInImpl` and then simulating the scheme's world. -/
theorem argWorldImpl_run {α : Type} (oa : OracleComp (romSpec core + aSpec) α)
    (c : (hashSpec core).QueryCache) (a : aSpec.QueryCache) :
    (simulateQ (argWorldImpl core aSpec) oa).run (c, a) =
      (fun p : (α × aSpec.QueryCache) × (hashSpec core).QueryCache => (p.1.1, (p.2, p.1.2))) <$>
        (simulateQ (hashSpec core).romImpl ((simulateQ (roInImpl core aSpec) oa).run a)).run c := by
  induction oa using OracleComp.inductionOn generalizing c a with
  | pure x => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      rcases t with t | t
      · rw [argWorldImpl_inl_run, roInImpl_inl_run]
        simp only [simulateQ_map, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_map, bind_map_left]
        exact bind_congr fun p => ih p.1 p.2 a
      · rw [argWorldImpl_inr_run, roInImpl_inr_run, OracleComp.liftComp_eq_liftM,
          OracleSpec.simulateQ_romImpl_liftM_run]
        simp only [bind_map_left]
        exact bind_congr fun p => ih p.1 c p.2

/-- **The runtime of the world with the argument's oracle is the scheme's runtime on the
interpreted program**: evaluating `oa` under `argRuntime core aSpec c` is evaluating, under
`romRuntime core c`, the program that carries the argument's table as state, from the empty
table. -/
theorem argRuntime_evalDist_eq (c : (hashSpec core).QueryCache) {α : Type} [MeasurableSpace α]
    (oa : OracleComp (romSpec core + aSpec) α) :
    (argRuntime core aSpec c).evalDist oa =
      (romRuntime core c).evalDist ((simulateQ (roInImpl core aSpec) oa).run' ∅) := by
  rw [argRuntime_evalDist, romRuntime, ProbCompRuntime.rom_evalDist]
  simp only [StateT.run'_eq, argWorldImpl_run, simulateQ_map, StateT.run_map, Functor.map_map]

end SphincsG.SW.Proof
