import SphincsG.HW.Proof.ITSR.GrindResetCounter

/-!
# Interleaved target-subset resilience with grind, reset, counter, and sessions (ITSR-GRCS)

The hash-function property the software-assisted SPHINCS-G scheme reduces to (manuscript,
Definition "Interleaved Target-Subset Resilience with Grind, Reset, Counter, and Sessions"). It
is ITSR-GRC (`SphincsG.HW.Proof.ITSR.GrindResetCounter`) with the target query split into two
oracles, so that the adversary learns the grind seed *before* the grinding happens and may
discard the session instead of completing it.

Everything that is not about sessions is reused from ITSR-GRC: the problem (`ITSRGRC.Problem`),
the prepared list, the transcript, the covering relation and the winning condition, and the
grinding loop itself. `Finish` *is* the target query of ITSR-GRC run on the open session.

## The game `ITSR-GRCS_{A, L, q₁, q₂, q₃, B}`

* A prepared list `Prep` of `B` independent uniform instances is sampled and given to `A`; no
  session is open.
* `Reset()` resamples `Prep`, closes the session, and returns `Prep`.
* `Start(M)` is refused (`none`) while a session is open; otherwise it samples a fresh seed
  `W ← 𝒲`, opens the session `(M, W)`, and returns `W`.
* `Finish()` is refused while no session is open; otherwise it closes the session and grinds on
  it exactly as `Target(M)` of ITSR-GRC would with seed `W`: the first counter whose randomizer
  `G(W, ctr)` selects a prepared instance is recorded in `Q`, its slot is refilled, and
  `(R, y, i, I')` is returned; if all `L` attempts miss, `none` is returned and nothing else
  changes (the session is closed in both cases).
* `A` outputs `(R*, M*)` and wins under the ITSR-GRC winning condition.

## Sessions (manuscript, Remark "Sessions")

Refusing `Start` while a session is open means the adversary can discard a session it does not
like only through `Reset`, which also discards the prepared list; this mirrors the hardware,
which refuses a new session while one is pending. `Finish` closes the session even without a
hit, as `⊥` of ITSR-GRC leaves the state unchanged. The grinding loop sits inside `Finish`
because, in the security proof of the scheme, verification of the software's proof of first hit
is first replaced by local grinding on the hardware (the soundness hop), after which a completed
session is exactly a `Finish` call.

The query bounds `q₁` (resets), `q₂` (starts) and `q₃` (finishes) are structural hypotheses on
the adversary; the random-oracle bound (`ItsrgrcsRomBound`, proved in `Proof/ITSR/RomBound.lean`)
does not depend on `q₃`.
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.ITSRGRCS

open ITSRGRC

variable {ι : Type} {spec : OracleSpec ι} {W K X Y Inst Leaf : Type}

/-- The open session, if any: the message and the seed sent for it. -/
abbrev Session (W X : Type) := Option (X × W)

/-- The start oracle: a message is answered with a fresh seed, or `none` while a session is
open. -/
abbrev startSpec (W X : Type) : OracleSpec X := X →ₒ Option W

/-- The finish oracle: a trivial query answered like the ITSR-GRC target query on the open
session, or `none` while no session is open. -/
abbrev finishSpec (K Y Inst : Type) (B : ℕ) : OracleSpec Unit := Unit →ₒ Option (Hit K Y Inst B)

/-- The three game oracles. -/
abbrev oracleSpec (W K X Y Inst : Type) (B : ℕ) : OracleSpec (Unit ⊕ (X ⊕ Unit)) :=
  resetSpec Inst B + (startSpec W X + finishSpec K Y Inst B)

/-- Oracle state: the prepared list, the transcript, and the open session. -/
abbrev State (W K X Y Inst : Type) (B : ℕ) := Prepared Inst B × Transcript K X Y × Session W X

variable (prob : Problem (OracleComp spec) W K X Y Inst Leaf) (B L : ℕ)

/-- An ITSR-GRCS adversary: given the initial prepared list, it interacts with the ambient
oracles and the game oracles and outputs a candidate `(R*, M*)`. -/
structure Adversary (_prob : Problem (OracleComp spec) W K X Y Inst Leaf) (B L : ℕ) where
  /-- The adversary's program. -/
  main (Prep₀ : Prepared Inst B) : OracleComp (spec + oracleSpec W K X Y Inst B) (K × X)

variable {prob B L} in
/-- Structural query bounds: at most `q₁` resets, `q₂` starts and `q₃` finishes. -/
def Adversary.QueryBound (adv : Adversary prob B L) (q₁ q₂ q₃ : ℕ) : Prop :=
  ∀ Prep₀,
    (adv.main Prep₀).IsQueryBoundP (· matches .inr (.inl _)) q₁ ∧
    (adv.main Prep₀).IsQueryBoundP (· matches .inr (.inr (.inl _))) q₂ ∧
    (adv.main Prep₀).IsQueryBoundP (· matches .inr (.inr (.inr _))) q₃

/-! ### The game -/

variable [MonadLiftT ProbComp (OracleComp spec)]

/-- The oracles `Reset`, `Start` and `Finish` of the ITSR-GRCS game. `Finish` runs the ITSR-GRC
grinding loop (`ITSRGRC.grindLoop`) on the open session, over the prepared list and the
transcript. -/
def oracles [DecidableEq Inst] [SampleableType Inst] :
    QueryImpl (oracleSpec W K X Y Inst B) (StateT (State W K X Y Inst B) (OracleComp spec))
  | .inl () => do
      let Prep ← samplePrepared (spec := spec) (Inst := Inst) B
      modify fun s => (Prep, s.2.1, (none : Session W X))
      return Prep
  | .inr (.inl M) => do
      let (_, _, open?) ← get
      match open? with
      | some _ => return none
      | none =>
          let w ← prob.sampleSeed
          modify fun s => (s.1, s.2.1, some (M, w))
          return some w
  | .inr (.inr ()) => do
      let (Prep, Q, open?) ← get
      match open? with
      | none => return none
      | some (M, w) =>
          let (r, (Prep', Q')) ← (grindLoop prob B M w 0 L).run (Prep, Q)
          set (Prep', Q', (none : Session W X))
          return r

variable {prob B L}

/-- The ITSR-GRCS experiment. -/
def experiment [DecidableEq K] [DecidableEq X] [DecidableEq Inst] [DecidableEq Leaf]
    [SampleableType Inst] (adv : Adversary prob B L) :
    OracleComp spec Bool := do
  let Prep₀ ← samplePrepared (spec := spec) (Inst := Inst) B
  let ((R, M), (_, Q, _)) ←
    (simulateQ (spec.passthrough + oracles prob B L) (adv.main Prep₀)).run (Prep₀, [], (none : Session W X))
  let y ← prob.hash R M
  return decide (Wins prob Q R M y)

/-- The ITSR-GRCS advantage under `runtime`. -/
noncomputable def advantage [DecidableEq K] [DecidableEq X] [DecidableEq Inst]
    [DecidableEq Leaf] [SampleableType Inst]
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : Adversary prob B L) : ℝ≥0∞ :=
  runtime.evalDist (experiment adv) {true}

end SphincsG.ITSRGRCS
