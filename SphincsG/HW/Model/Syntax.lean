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
* Messages have a fixed type `M`; the manuscript's `{0,1}^ℓ` is one instance.
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG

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

/-- The abort-free experiment: key generation, boot and signing of the message list as in the
correctness experiment, outputting whether every call of `signAndUpdate` succeeded (no `⊥`).
The correctness analysis shows that the correctness experiment succeeds exactly when this bit is
set, and bounds the probability that it is not. -/
def abortFreeExperiment (scheme : WSHS m M PK SK HSt S) (msgs : List M) : m Bool := do
  let (_, sk) ← scheme.keygen
  let hst₀ ← scheme.boot sk
  let (σs, _) ← scheme.signAll sk hst₀ msgs
  return σs.all Option.isSome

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

end SphincsG
