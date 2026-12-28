import SphincsG.Core.Primitives

/-!
# The hash oracles of SPHINCS-G

The oracle specifications shared by every part of the development: the SLH-DSA public hash
collection `publicHashSpec core` (`T_ℓ`, `H_msg`), the grind oracle `H^grind` (`grindSpec`),
their sum `hashSpec`, and the ambient specification `romSpec` of every experiment (uniform
sampling plus all hash oracles). `runtime` is the lazy random-oracle runtime for `romSpec`, `Hrom`
its handler. The predicates `IsHmsgQuery`, `IsThashQuery`, `IsGrindQuery` single out the three
kinds of hash queries for the query budgets, and `embed`/`ambientImpl` forward scheme-world
programs and queries unchanged into a reduction's world `romSpec core + X`.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### Oracles -/

/-- The grind random oracle `H^grind : Y × ℕ → Y`, applied to the grind seed and a counter. -/
abbrev grindSpec : OracleSpec (core.W × ℕ) := (core.W × ℕ) →ₒ core.Y

/-- All hash oracles of SPHINCS-G: the SLH-DSA public hash collection and the grind oracle. -/
abbrev hashSpec := publicHashSpec core + grindSpec core

/-- The ambient specification of every SPHINCS-G experiment: uniform sampling plus all hash
oracles. -/
abbrev romSpec := unifSpec + hashSpec core

/-- Issue an explicit `H^grind` query. -/
def hgrind {m : Type → Type} [HasQuery (grindSpec core) m] (W : core.W) (ctr : ℕ) : m core.Y :=
  query (spec := grindSpec core) (W, ctr)

/-! ### Kinds of hash queries -/

/-- The index of an `H_msg` query among the ambient SPHINCS-G oracles, extended by an arbitrary
game-oracle index type `κ`. -/
def IsHmsgQuery {κ : Type} : (romSpec core).Domain ⊕ κ → Prop
  | .inl (.inr (.inl (.hmsg _ _ _ _))) => True
  | _ => False

instance {κ : Type} : DecidablePred (IsHmsgQuery core (κ := κ)) := by
  intro q
  unfold IsHmsgQuery
  split <;> infer_instance

/-- The index of a `T_ℓ` (tweakable hash) query among the ambient SPHINCS-G oracles, extended by
an arbitrary game-oracle index type `κ`. -/
def IsThashQuery {κ : Type} : (romSpec core).Domain ⊕ κ → Prop
  | .inl (.inr (.inl (.thash _ _ _))) => True
  | _ => False

instance {κ : Type} : DecidablePred (IsThashQuery core (κ := κ)) := by
  intro q
  unfold IsThashQuery
  split <;> infer_instance

/-- The index of an `H^grind` query among the ambient SPHINCS-G oracles, extended by an arbitrary
game-oracle index type `κ`. -/
def IsGrindQuery {κ : Type} : (romSpec core).Domain ⊕ κ → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

instance {κ : Type} : DecidablePred (IsGrindQuery core (κ := κ)) := by
  intro q
  unfold IsGrindQuery
  split <;> infer_instance

/-! ### Embedding scheme-world programs into a reduction's world -/

/-- Run a program of the scheme's oracle world inside a reduction's world `romSpec core + X`,
forwarding every query unchanged. -/
def embed {κ : Type} (X : OracleSpec κ) {α : Type} (x : OracleComp (romSpec core) α) :
    OracleComp (romSpec core + X) α :=
  simulateQ (fun t => liftM ((romSpec core + X).query (.inl t))) x

/-- Forward a query to the scheme's oracles unchanged, from a reduction's local state monad into
its world `romSpec core + X`. -/
def ambientImpl {κ : Type} (X : OracleSpec κ) {σ : Type} :
    QueryImpl (romSpec core) (StateT σ (OracleComp (romSpec core + X))) :=
  fun t => StateT.lift (liftM ((romSpec core + X).query (.inl t)))

/-! ### The random-oracle runtime -/

section runtime

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- Every SPHINCS-G hash oracle has a sampleable range. -/
instance : (q : (hashSpec core).Domain) → SampleableType ((hashSpec core).Range q)
  | .inl q => by cases q <;> infer_instance
  | .inr _ => by infer_instance

/-- The lazy random-oracle runtime for all SPHINCS-G hash oracles, with one shared cache for
key generation, the adversary, every hardware-oracle call, and final verification. -/
noncomputable def runtime : ProbCompRuntime (OracleComp (romSpec core)) :=
  ProbCompRuntime.rom (hashSpec core)

/-- The random-oracle handler of the scheme's world. -/
noncomputable abbrev Hrom :
    QueryImpl (romSpec core) (StateT (hashSpec core).QueryCache ProbComp) :=
  (hashSpec core).romImpl

end runtime

end SphincsG
