import VCVio

/-!
# Weakly stateful hardware signature schemes (syntax and correctness)

This file gives the *syntax* of a weakly stateful hardware signature scheme (manuscript,
Definition "Weakly Stateful Hardware Signature Scheme") and its correctness notion.

A scheme consists of four algorithms in an ambient monad `m` (typically an `OracleComp` over
uniform sampling and random oracles):

* `keygen : m (PK × SK)`;
* `boot sk : m HSt`, sampling a fresh hardware state;
* `signAndUpdate sk hst msg : m (Option (S × HSt))`, producing a signature and the updated state,
  or `none` (the abort symbol `⊥`);
* `verify pk msg σ : m Bool`, deterministic up to its oracle queries.

## Modelling choices

* `⊥` is modelled by `Option`. When `signAndUpdate` returns `none`, the correctness experiment
  treats the missing signature as invalid (the manuscript's "`Verify` outputs `0` on `⊥`"), and
  the security game (see `SphincsG.Security`) leaves the hardware state unchanged.
* The manuscript quantifies correctness over *every* key pair in the support of `keygen`. In the
  random-oracle model, key generation itself queries the oracle, so we instead sample the key
  pair inside the correctness experiment (as `SignatureAlg.Complete` does in VCVio). This is the
  standard averaged form.
* Messages have a fixed type `M`; the manuscript's `{0,1}^meslen` is one instance (the scheme
  uses byte lists of any length).
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.HW

/-- A weakly stateful hardware signature scheme with algorithms in the monad `m`.
`M` is the message space, `PK`/`SK` the key spaces, `HSt` the hardware state, and `S` the
signature space. -/
structure WSHS (m : Type → Type) [Monad m] (M PK SK HSt S : Type) where
  /-- `Gen(par) → (pk, sk)`. -/
  keygen : m (PK × SK)
  /-- `Boot(sk) → hst`: sample a fresh hardware state. The state need not be kept secret. -/
  boot (sk : SK) : m HSt
  /-- `SignAndUpdate(sk, hst, m) → (σ, hst') / ⊥`. -/
  signAndUpdate (sk : SK) (hst : HSt) (msg : M) : m (Option (S × HSt))
  /-- `Verify(pk, m, σ) → b`. -/
  verify (pk : PK) (msg : M) (σ : S) : m Bool

namespace WSHS

variable {m : Type → Type} [Monad m] {M PK SK HSt S : Type}

/-- Sign a list of messages sequentially, threading the hardware state. Returns the list of
(optional) signatures in message order together with the final state. -/
def signAll (scheme : WSHS m M PK SK HSt S) (sk : SK) :
    HSt → List M → m (List (Option S) × HSt)
  | hst, [] => pure ([], hst)
  | hst, msg :: msgs => do
      let r ← scheme.signAndUpdate sk hst msg
      match r with
      | none =>
          let (σs, hst') ← scheme.signAll sk hst msgs
          return (none :: σs, hst')
      | some (σ, hst') =>
          let (σs, hst'') ← scheme.signAll sk hst' msgs
          return (some σ :: σs, hst'')

/-- Verify an optional signature; `none` (the abort symbol) never verifies. -/
def verifyOpt (scheme : WSHS m M PK SK HSt S) (pk : PK) (msg : M) : Option S → m Bool
  | none => pure false
  | some σ => scheme.verify pk msg σ

/-- The correctness experiment of the manuscript: generate keys, boot, sign the given messages
in order, and check that every signature verifies. -/
def correctnessExperiment (scheme : WSHS m M PK SK HSt S) (msgs : List M) : m Bool := do
  let (pk, sk) ← scheme.keygen
  let hst₀ ← scheme.boot sk
  let (σs, _) ← scheme.signAll sk hst₀ msgs
  let results ← (msgs.zip σs).mapM fun (msg, σ?) => scheme.verifyOpt pk msg σ?
  return results.all id

/-- The scheme has correctness error at most `δ` when, for every list of `ℓ` messages, the
correctness experiment succeeds with probability at least `1 - δ ℓ` under `runtime`. -/
def Correct (scheme : WSHS m M PK SK HSt S) (runtime : ProbCompRuntime m)
    (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ msgs : List M,
    1 - δ msgs.length ≤ runtime.evalDist (scheme.correctnessExperiment msgs) {true}

/-- Perfect correctness: correctness error `0`. -/
def PerfectlyCorrect (scheme : WSHS m M PK SK HSt S) (runtime : ProbCompRuntime m) : Prop :=
  scheme.Correct runtime 0

end WSHS

end SphincsG.HW


/-!
# Unforgeability of weakly stateful hardware signature schemes

This file defines the security game of the manuscript (Definition "Unforgeability" for weakly
stateful hardware signature schemes, game `FORGE`).

The adversary receives the public key and the initial hardware state, and interacts with two
oracles that model the hardware:

* `Boot()` resamples the hardware state and returns it;
* `SigUpd(m)` signs `m` with the current state, updates the state, records `(m, σ)` in `Q`, and
  returns the signature together with the new state.

The hardware state is handed to the adversary after every call: the state is *not* secret (it is
only weakly stateful, see the manuscript's Remark "Weak Statefulness"). Modification of the state
by the adversary is not covered.

## Freshness

The game uses pair freshness (`(m*, σ*) ∉ Q`, strong unforgeability), as in the manuscript.

## Modelling choices

* If `signAndUpdate` returns `none` (`⊥`), the oracle returns `none` and leaves the hardware state
  unchanged; nothing is recorded in the list `Q`.
* Query bounds `q_B` and `q_S` are not enforced by the oracles. They are stated as structural
  hypotheses on the adversary (`QueryBound`), following the VCVio idiom for Fiat–Shamir.
* Uniform sampling and random oracles of the scheme are the ambient specification `spec`; the
  adversary has unrestricted access to them (their query count is bounded separately where a
  theorem needs it).
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.HW.WSHS

variable {ι : Type} {spec : OracleSpec ι} {M PK SK HSt S : Type}

/-- The boot oracle `Boot`: a trivial query returning the fresh hardware state `hst`. -/
abbrev bootSpec (HSt : Type) : OracleSpec Unit := Unit →ₒ HSt

/-- The signing oracle `SigUpd`: a message is answered with the (optional) signature and the
updated hardware state. -/
abbrev sigUpdSpec (M S HSt : Type) : OracleSpec M := M →ₒ (Option S × HSt)

/-- The two hardware oracles available to the adversary. -/
abbrev hwSpec (M S HSt : Type) : OracleSpec (Unit ⊕ M) := bootSpec HSt + sigUpdSpec M S HSt

/-- The state of the hardware oracles: the current hardware state and the list `Q` of
returned `(message, signature)` pairs, in query order. -/
abbrev HwOracleState (M HSt S : Type) := HSt × List (M × S)

/-- Implementation of the hardware oracles for `scheme` under secret key `sk`. -/
def hwOracles (scheme : WSHS (OracleComp spec) M PK SK HSt S) (sk : SK) :
    QueryImpl (hwSpec M S HSt) (StateT (HwOracleState M HSt S) (OracleComp spec))
  | .inl () => do
      let hst' ← scheme.boot sk
      modify fun s => (hst', s.2)
      return hst'
  | .inr msg => do
      let (hst, Q) ← get
      let r ← scheme.signAndUpdate sk hst msg
      match r with
      | none => return (none, hst)
      | some (σ, hst') =>
          set (hst', Q ++ [(msg, σ)])
          return (some σ, hst')

/-- Run an adversary computation with the ambient oracles forwarded unchanged and the hardware
oracles implemented by `hwOracles`, starting from hardware state `hst₀`. Returns the output and
the final oracle state. -/
def runWithHwOracles (scheme : WSHS (OracleComp spec) M PK SK HSt S) (sk : SK) (hst₀ : HSt)
    {α : Type} (oa : OracleComp (spec + hwSpec M S HSt) α) :
    OracleComp spec (α × HwOracleState M HSt S) :=
  (simulateQ (spec.passthrough + scheme.hwOracles sk) oa).run (hst₀, [])

/-- An unforgeability adversary: given the public key and the initial hardware state, it
interacts with the ambient oracles and the hardware oracles and outputs a forgery attempt. -/
structure UnforgeableAdversary (_scheme : WSHS (OracleComp spec) M PK SK HSt S) where
  /-- The adversary's program. -/
  main (pk : PK) (hst : HSt) : OracleComp (spec + hwSpec M S HSt) (M × S)

variable {scheme : WSHS (OracleComp spec) M PK SK HSt S}

/-- The unforgeability game `FORGE`: the adversary wins if its signature verifies and the exact
pair `(m*, σ*)` was never returned by the hardware (pair freshness). -/
def forgeExperiment [DecidableEq M] [DecidableEq S]
    (adv : UnforgeableAdversary scheme) : OracleComp spec Bool := do
  let (pk, sk) ← scheme.keygen
  let hst₀ ← scheme.boot sk
  let ((msg, σ), (_, Q)) ← scheme.runWithHwOracles sk hst₀ (adv.main pk hst₀)
  let verified ← scheme.verify pk msg σ
  return !decide ((msg, σ) ∈ Q) && verified

/-- The advantage `Adv^forge` under `runtime`: the probability that `FORGE` outputs `1`. -/
noncomputable def forgeAdvantage [DecidableEq M] [DecidableEq S]
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : UnforgeableAdversary scheme) : ℝ≥0∞ :=
  runtime.evalDist (forgeExperiment adv) {true}

/-- Structural query bounds of the manuscript: at most `qB` boot queries and at most `qS`
signing queries, for every input the adversary may receive. Ambient queries are unrestricted. -/
def UnforgeableAdversary.QueryBound (adv : UnforgeableAdversary scheme) (qB qS : ℕ) : Prop :=
  ∀ pk hst,
    (adv.main pk hst).IsQueryBoundP (· matches .inr (.inl _)) qB ∧
    (adv.main pk hst).IsQueryBoundP (· matches .inr (.inr _)) qS

end SphincsG.HW.WSHS
