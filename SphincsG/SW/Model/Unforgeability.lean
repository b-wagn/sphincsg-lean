import SphincsG.SW.Model.Syntax

/-!
# Unforgeability of weakly stateful software-hardware signature schemes

The security game of the manuscript (Definition "Unforgeability" for `WSSHS`, game `FORGE`).
The adversary plays the (fully corrupted) software: it receives the public key, the boot message
and the initial hardware state, and interacts with three oracles that model the hardware:

* `Boot()` reboots: samples a fresh boot message and hardware state and returns both;
* `Sig₀(m)` runs the first hardware move on `m` and returns the protocol message and the new
  hardware state, or `⊥`;
* `Sig₁(spm₂)` runs the second hardware move, records the pair predicted by the hardware in `Q`,
  and returns the protocol message and the new hardware state, or `⊥`.

The hardware state is handed to the adversary after every call, as in the hardware-only game.

## Freshness and bookkeeping

Pair freshness: the adversary wins if `(m*, σ*)` verifies and is not among the pairs predicted
by the hardware when completing a session (decided 2026-10-29; see the manuscript's Remark
"Bookkeeping and User Confirmation"). A message whose session was started but never completed
is *not* recorded.

## Modelling choices

* `⊥` from a hardware algorithm is answered by `none` and leaves the oracle state unchanged.
* The query bounds `q_B`, `q_S`, `q_F` on the three oracles are structural hypotheses on the
  adversary (`QueryBound`), as for the hardware-only game. The bound on `Sig₁` exists because a
  rejected second move may still let the hardware evaluate hash functions.
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.SW.WSSHS

variable {ι : Type} {spec : OracleSpec ι} {M PK SK S HSt BM SSt Sess P₁ P₂ P₃ : Type}

/-- The boot oracle: a trivial query returning the boot message and the fresh hardware state. -/
abbrev bootSpec (BM HSt : Type) : OracleSpec Unit := Unit →ₒ (BM × HSt)

/-- The first signing oracle `Sig₀`: a message is answered with the first protocol message and
the updated hardware state, or `none`. -/
abbrev sig₀Spec (M P₁ HSt : Type) : OracleSpec M := M →ₒ Option (P₁ × HSt)

/-- The second signing oracle `Sig₁`: the software's protocol message is answered with the third
protocol message and the updated hardware state, or `none`. -/
abbrev sig₁Spec (P₂ P₃ HSt : Type) : OracleSpec P₂ := P₂ →ₒ Option (P₃ × HSt)

/-- The three hardware oracles available to the adversary. -/
abbrev hwSpec (M BM P₁ P₂ P₃ HSt : Type) : OracleSpec (Unit ⊕ (M ⊕ P₂)) :=
  bootSpec BM HSt + (sig₀Spec M P₁ HSt + sig₁Spec P₂ P₃ HSt)

/-- The state of the hardware oracles: the current hardware state and the list `Q` of predicted
`(message, signature)` pairs, in query order. -/
abbrev HwOracleState (M S HSt : Type) := HSt × List (M × S)

/-- Implementation of the hardware oracles for `scheme` under secret key `sk`. -/
def hwOracles (scheme : WSSHS (OracleComp spec) M PK SK S HSt BM SSt Sess P₁ P₂ P₃) (sk : SK) :
    QueryImpl (hwSpec M BM P₁ P₂ P₃ HSt)
      (StateT (HwOracleState M S HSt) (OracleComp spec))
  | .inl () => do
      let (bm, hst') ← scheme.hwBoot sk
      modify fun s => (hst', s.2)
      return (bm, hst')
  | .inr (.inl msg) => do
      let (hst, _) ← get
      let r ← scheme.hwSign₀ sk hst msg
      match r with
      | none => return none
      | some (p₁, hst') =>
          modify fun s => (hst', s.2)
          return some (p₁, hst')
  | .inr (.inr p₂) => do
      let (hst, Q) ← get
      let r ← scheme.hwSign₁ sk hst p₂
      match r with
      | none => return none
      | some (p₃, pred, hst') =>
          set (hst', Q ++ [pred])
          return some (p₃, hst')

/-- Run an adversary computation with the ambient oracles forwarded unchanged and the hardware
oracles implemented by `hwOracles`, starting from hardware state `hst₀`. Returns the output and
the final oracle state. -/
def runWithHwOracles (scheme : WSSHS (OracleComp spec) M PK SK S HSt BM SSt Sess P₁ P₂ P₃)
    (sk : SK) (hst₀ : HSt) {α : Type}
    (oa : OracleComp (spec + hwSpec M BM P₁ P₂ P₃ HSt) α) :
    OracleComp spec (α × HwOracleState M S HSt) :=
  (simulateQ (spec.passthrough + scheme.hwOracles sk) oa).run (hst₀, [])

/-- An unforgeability adversary: given the public key, the boot message and the initial hardware
state, it interacts with the ambient and the hardware oracles and outputs a forgery attempt. -/
structure UnforgeableAdversary
    (_scheme : WSSHS (OracleComp spec) M PK SK S HSt BM SSt Sess P₁ P₂ P₃) where
  /-- The adversary's program. -/
  main (pk : PK) (bm : BM) (hst : HSt) :
    OracleComp (spec + hwSpec M BM P₁ P₂ P₃ HSt) (M × S)

variable {scheme : WSSHS (OracleComp spec) M PK SK S HSt BM SSt Sess P₁ P₂ P₃}

/-- The unforgeability game `FORGE`: the adversary wins if its signature verifies and the exact
pair `(m*, σ*)` was never predicted by the hardware (pair freshness). -/
def forgeExperiment [DecidableEq M] [DecidableEq S]
    (adv : UnforgeableAdversary scheme) : OracleComp spec Bool := do
  let (pk, sk) ← scheme.keygen
  let (bm, hst₀) ← scheme.hwBoot sk
  let ((msg, σ), (_, Q)) ← scheme.runWithHwOracles sk hst₀ (adv.main pk bm hst₀)
  let verified ← scheme.verify pk msg σ
  return !decide ((msg, σ) ∈ Q) && verified

/-- The advantage `Adv^forge` under `runtime`: the probability that `FORGE` outputs `1`. -/
noncomputable def forgeAdvantage [DecidableEq M] [DecidableEq S]
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : UnforgeableAdversary scheme) : ℝ≥0∞ :=
  runtime.evalDist (forgeExperiment adv) {true}

/-- Structural query bounds of the manuscript: at most `qB` boot queries, `qS` first-move
queries and `qF` second-move queries, for every input the adversary may receive. Ambient queries
are unrestricted. -/
def UnforgeableAdversary.QueryBound (adv : UnforgeableAdversary scheme) (qB qS qF : ℕ) : Prop :=
  ∀ pk bm hst,
    (adv.main pk bm hst).IsQueryBoundP (· matches .inr (.inl _)) qB ∧
    (adv.main pk bm hst).IsQueryBoundP (· matches .inr (.inr (.inl _))) qS ∧
    (adv.main pk bm hst).IsQueryBoundP (· matches .inr (.inr (.inr _))) qF

end SphincsG.SW.WSSHS
