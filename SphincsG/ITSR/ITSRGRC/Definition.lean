import VCVio

/-!
# Interleaved target-subset resilience with grind, reset, and counter (ITSR-GRC)

The hash-function property that isolates the *novel* part of the SPHINCS-G analysis compared
with SPHINCS+ (manuscript, Definition "Interleaved Target-Subset Resilience with Grind and Reset
and Counter"). It is the notion SPHINCS-G reduces to and the one analysed in the random-oracle
model (`RomBound.lean`); the manuscript's intermediate notion with fresh randomizers (ITSR-GR)
is not needed as a step and is not defined.

## Setting

A hash `H : K × X → Y` (randomizer `R ∈ K`, message `M ∈ X`) whose outputs are read as sets
`{(I, 1, J₁), …, (I, k, J_k)}`: `inst y = I ∈ {0,1}^h` is the FORS instance and
`leaves y = [(1, J₁), …, (k, J_k)]` are the selected FORS leaves. We keep these two projections
abstract (`Problem.inst`, `Problem.leaves`); the SLH-DSA instantiation is in
`SphincsG.ITSR.Instantiation`. A counter hash `G : 𝒲 × ℕ → K` derives the randomizers of
the grinding attempts from a per-query grind seed `W ∈ 𝒲`.

The hashes are *monadic* programs in the ambient monad, so the same game serves the random-oracle
model (they query oracles) and the standard model (they are pure functions). The game is generic
over an ambient oracle specification `spec`, whose queries the adversary may issue freely and
which are forwarded unchanged; this is what makes the reduction from SPHINCS-G a pure forwarding
argument.

## The game `ITSR-GRC_{A, L, q₁, q₂, B}`

* A prepared list `Prep` of `B` independent uniform instances is sampled and given to `A`.
* `Reset()` resamples `Prep` and returns it.
* `Target(M)` samples a fresh seed `W ← 𝒲` and grinds: for `ctr = 0, …, L - 1` it derives
  `R := G(W, ctr)`, computes `y := H(R, M)` and, if `inst y` occurs in `Prep`, records `(R, M, y)`
  in `Q`, replaces the first matching slot `i` by a fresh uniform instance `I'`, and returns
  `(R, y, i, I')`. If all `L` attempts miss it returns `none`.
* `A` outputs `(R*, M*)` and wins if `(R*, M*)` is fresh and every leaf of `H(R*, M*)` (paired with
  its instance) occurs among the leaves of the recorded targets.

## Seed

The target oracle samples a fresh uniform seed `W` for every query, as in the manuscript. The
SPHINCS-G signer instead derives `W := PRF_msg(SK.prf, Opt, m)`; after the PRF hop this is
`W := f(Opt, m)` for a random function `f` and a fresh `Opt`, which coincides with a fresh seed
unless a pair `(Opt, m)` repeats. That collision is charged in the security theorem
(`Proof/SeedSwitch.lean`), not here. Returning `R` rather than the seed `W` matches the signer,
which keeps `W` internal and places only `R` in the signature; the failed attempts' randomizers
stay hidden, which the random-oracle analysis exploits.

## Deviations from the manuscript

* The prepared list is positional (`Vector Inst B`) and `Target` returns the hit slot and its
  replacement rather than the whole updated list; the two are interconvertible and the positional
  form is what the SPHINCS-G reduction needs to keep hypertree pre-signatures aligned.
* The transcript `Q` records the hash output `y` alongside `(R, M)` so that the winning condition
  need not re-query the hash on old targets (the two agree for a random oracle and for a
  function).
* The query bounds `q₁` (resets) and `q₂` (targets) are structural hypotheses on the adversary.
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.ITSR.ITSRGRC

/-- An ITSR-GRC problem: the hash program, the two projections of a hash output, the seed sampler
`W ← 𝒲` and the counter hash `G : 𝒲 × ℕ → K`. -/
structure Problem (m : Type → Type) (W K X Y Inst Leaf : Type) where
  /-- The hash `H(R, M)`. -/
  hash : K → X → m Y
  /-- The FORS instance `I` selected by a hash output. -/
  inst : Y → Inst
  /-- The FORS leaves `(1, J₁), …, (k, J_k)` selected by a hash output. -/
  leaves : Y → List Leaf
  /-- Sample the per-query grind seed `W`. -/
  sampleSeed : m W
  /-- The counter hash `G(W, ctr)`. -/
  grind : W → ℕ → m K

variable {ι : Type} {spec : OracleSpec ι} {W K X Y Inst Leaf : Type}

/-- The prepared list of `B` instances. -/
abbrev Prepared (Inst : Type) (B : ℕ) := Vector Inst B

/-- A recorded target: the randomizer, the message, and the hash output. -/
abbrev Target (K X Y : Type) := K × X × Y

/-- The transcript `Q` of recorded targets, in query order. -/
abbrev Transcript (K X Y : Type) := List (Target K X Y)

/-- Result of a successful `Target` query: the randomizer, the hash output, the consumed slot,
and the fresh instance placed into that slot. -/
abbrev Hit (K Y Inst : Type) (B : ℕ) := K × Y × Fin B × Inst

/-- The reset oracle. -/
abbrev resetSpec (Inst : Type) (B : ℕ) : OracleSpec Unit := Unit →ₒ Prepared Inst B

/-- The target (grinding) oracle. -/
abbrev targetSpec (K X Y Inst : Type) (B : ℕ) : OracleSpec X := X →ₒ Option (Hit K Y Inst B)

/-- Both game oracles. -/
abbrev oracleSpec (K X Y Inst : Type) (B : ℕ) : OracleSpec (Unit ⊕ X) :=
  resetSpec Inst B + targetSpec K X Y Inst B

/-- Oracle state: the prepared list and the transcript. -/
abbrev State (K X Y Inst : Type) (B : ℕ) := Prepared Inst B × Transcript K X Y

variable (prob : Problem (OracleComp spec) W K X Y Inst Leaf) (B L : ℕ)

/-- Sample a fresh prepared list of `B` independent uniform instances. -/
def samplePrepared [SampleableType Inst] [MonadLiftT ProbComp (OracleComp spec)] :
    OracleComp spec (Prepared Inst B) :=
  $ᵗ Prepared Inst B

/-- The first slot of the prepared list holding instance `I`, if any. -/
def Prepared.findSlot [DecidableEq Inst] (Prep : Prepared Inst B) (I : Inst) : Option (Fin B) :=
  Prep.findFinIdx? fun J => decide (J = I)

/-- An ITSR-GRC adversary: given the initial prepared list, it interacts with the ambient oracles
and the game oracles and outputs a candidate `(R*, M*)`. -/
structure Adversary (_prob : Problem (OracleComp spec) W K X Y Inst Leaf) (B L : ℕ) where
  /-- The adversary's program. -/
  main (Prep₀ : Prepared Inst B) : OracleComp (spec + oracleSpec K X Y Inst B) (K × X)

/-- The covering condition: every leaf of the candidate's hash output, paired with the
candidate's instance, is selected by some recorded target. -/
def Covered [DecidableEq Inst] [DecidableEq Leaf] (Q : Transcript K X Y) (y : Y) : Prop :=
  ∀ l ∈ prob.leaves y, ∃ t ∈ Q, prob.inst t.2.2 = prob.inst y ∧ l ∈ prob.leaves t.2.2

instance [DecidableEq Inst] [DecidableEq Leaf] (Q : Transcript K X Y) (y : Y) :
    Decidable (Covered prob Q y) := by
  unfold Covered; infer_instance

/-- The winning relation: pair freshness and covering. -/
def Wins [DecidableEq K] [DecidableEq X] [DecidableEq Inst] [DecidableEq Leaf]
    (Q : Transcript K X Y) (R : K) (M : X) (y : Y) : Prop :=
  (∀ t ∈ Q, (t.1, t.2.1) ≠ (R, M)) ∧ Covered prob Q y

instance [DecidableEq K] [DecidableEq X] [DecidableEq Inst] [DecidableEq Leaf]
    (Q : Transcript K X Y) (R : K) (M : X) (y : Y) : Decidable (Wins prob Q R M y) := by
  unfold Wins; infer_instance

variable {prob B L} in
/-- Structural query bounds: at most `q₁` resets and `q₂` target queries. -/
def Adversary.QueryBound (adv : Adversary prob B L) (q₁ q₂ : ℕ) : Prop :=
  ∀ Prep₀,
    (adv.main Prep₀).IsQueryBoundP (· matches .inr (.inl _)) q₁ ∧
    (adv.main Prep₀).IsQueryBoundP (· matches .inr (.inr _)) q₂

/-! ### The game -/

variable [MonadLiftT ProbComp (OracleComp spec)]

/-- The grinding loop with counter: attempts `ctr, ctr + 1, …` for at most `fuel` attempts,
each with randomizer `G(W, ctr)`. -/
def grindLoop [DecidableEq Inst] [SampleableType Inst] (M : X) (w : W) :
    (ctr fuel : ℕ) → StateT (State K X Y Inst B) (OracleComp spec) (Option (Hit K Y Inst B))
  | _, 0 => pure none
  | ctr, fuel + 1 => do
      let R ← prob.grind w ctr
      let y ← prob.hash R M
      let (Prep, Q) ← get
      match Prepared.findSlot B Prep (prob.inst y) with
      | some i =>
          let I' ← ($ᵗ Inst : OracleComp spec Inst)
          set (Prep.set i I', Q ++ [(R, M, y)])
          return some (R, y, i, I')
      | none => grindLoop M w (ctr + 1) fuel

/-- The oracles `Reset` and `Target` of the ITSR-GRC game. -/
def oracles [DecidableEq Inst] [SampleableType Inst] :
    QueryImpl (oracleSpec K X Y Inst B) (StateT (State K X Y Inst B) (OracleComp spec))
  | .inl () => do
      let Prep ← samplePrepared (spec := spec) (Inst := Inst) B
      modify fun s => (Prep, s.2)
      return Prep
  | .inr M => do
      let w ← prob.sampleSeed
      grindLoop prob B M w 0 L

variable {prob B L}

/-- The ITSR-GRC experiment. -/
def experiment [DecidableEq K] [DecidableEq X] [DecidableEq Inst] [DecidableEq Leaf]
    [SampleableType Inst] (adv : Adversary prob B L) :
    OracleComp spec Bool := do
  let Prep₀ ← samplePrepared (spec := spec) (Inst := Inst) B
  let ((R, M), (_, Q)) ←
    (simulateQ (spec.passthrough + oracles prob B L) (adv.main Prep₀)).run (Prep₀, [])
  let y ← prob.hash R M
  return decide (Wins prob Q R M y)

/-- The ITSR-GRC advantage under `runtime`. -/
noncomputable def advantage [DecidableEq K] [DecidableEq X] [DecidableEq Inst]
    [DecidableEq Leaf] [SampleableType Inst]
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : Adversary prob B L) : ℝ≥0∞ :=
  runtime.evalDist (experiment adv) {true}

end SphincsG.ITSR.ITSRGRC
