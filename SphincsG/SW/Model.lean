import VCVio

/-!
# Weakly stateful software-hardware signature schemes (syntax and correctness)

This file gives the *syntax* of a weakly stateful software-hardware signature scheme (manuscript,
Definition "Weakly Stateful Software-Hardware Signature Scheme", `WSSHS`) and its correctness
notion. It is the software-assisted counterpart of `SphincsG.HW.Model.Syntax`, which stays
untouched: nothing here is shared with the hardware-only development.

Booting is a one-message protocol from the hardware to the software; signing is a four-move
protocol started by the software:

* `keygen : m (PK × SK)`;
* `hwBoot sk : m (BM × HSt)`, the boot message and a fresh hardware state;
* `swBoot pk bm : m SSt`, the software state prepared from the boot message;
* `hwSign₀ sk hst msg : m (Option (P₁ × HSt))`, first hardware move on the message;
* `swSign₀ sst msg p₁ : m (Option (P₂ × Sess))`, the software's reply and its session state;
* `hwSign₁ sk hst p₂ : m (Option (P₃ × (M × S) × HSt))`, second hardware move together with the
  message-signature pair the hardware *predicts* the software will output;
* `swSign₁ sess p₃ : m (Option (S × SSt))`, the signature and the updated software state;
* `verify pk msg σ : m Bool`.

## Modelling choices

* `⊥` is modelled by `Option`, as in the hardware-only syntax. There is a single hardware state
  `HSt`, passed to and returned by every hardware algorithm; a pending session is part of it
  (manuscript, Remark "State Management"). How a new session interacts with a pending one is
  specified by `hwSign₀`, not by the model.
* The honest interaction `interact` returns `none` as soon as one move returns `none`. The
  correctness experiment then counts the message as failed and continues with the states from
  *before* the session. Since the experiment requires every message to succeed, what happens
  after a failure does not influence the correctness error.
* Correctness is the strong form of the manuscript: every signature verifies *and* the pair
  predicted by the hardware equals the pair the software outputs. Key generation is sampled
  inside the experiment (averaged form), as for the hardware-only scheme.
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.SW

/-- A weakly stateful software-hardware signature scheme with algorithms in the monad `m`.
`M` is the message space, `PK`/`SK` the key spaces, `S` the signature space, `HSt` the hardware
state, `BM` the boot message, `SSt` the software state, `Sess` the software's session state, and
`P₁`, `P₂`, `P₃` the three protocol messages of a signing session. -/
structure WSSHS (m : Type → Type) [Monad m] (M PK SK S HSt BM SSt Sess P₁ P₂ P₃ : Type) where
  /-- `Gen(par) → (pk, sk)`. -/
  keygen : m (PK × SK)
  /-- `HWBoot(sk) → (bm, hst)`: the boot message and a fresh hardware state. -/
  hwBoot (sk : SK) : m (BM × HSt)
  /-- `SWBoot(pk, bm) → sst`: the software state. -/
  swBoot (pk : PK) (bm : BM) : m SSt
  /-- `HWSign₀(sk, hst, m) → (spm₁, hst') / ⊥`. -/
  hwSign₀ (sk : SK) (hst : HSt) (msg : M) : m (Option (P₁ × HSt))
  /-- `SWSign₀(sst, m, spm₁) → (spm₂, st) / ⊥`. -/
  swSign₀ (sst : SSt) (msg : M) (p₁ : P₁) : m (Option (P₂ × Sess))
  /-- `HWSign₁(sk, hst, spm₂) → (spm₃, (m̃, σ̃), hst') / ⊥`, with the predicted pair `(m̃, σ̃)`. -/
  hwSign₁ (sk : SK) (hst : HSt) (p₂ : P₂) : m (Option (P₃ × (M × S) × HSt))
  /-- `SWSign₁(st, spm₃) → (σ, sst') / ⊥`. -/
  swSign₁ (sess : Sess) (p₃ : P₃) : m (Option (S × SSt))
  /-- `Verify(pk, m, σ) → b`. -/
  verify (pk : PK) (msg : M) (σ : S) : m Bool

namespace WSSHS

variable {m : Type → Type} [Monad m] {M PK SK S HSt BM SSt Sess P₁ P₂ P₃ : Type}

/-- The honest signing interaction `SignAndUpdate((sst, m), (sk, hst))`: the four moves in
order. Returns what the software learns (`σ`, `sst'`) and what the hardware learns (the predicted
pair and `hst'`), or `none` if any move aborts. -/
def interact (scheme : WSSHS m M PK SK S HSt BM SSt Sess P₁ P₂ P₃) (sk : SK) (sst : SSt)
    (hst : HSt) (msg : M) : m (Option (S × SSt × (M × S) × HSt)) := do
  match ← scheme.hwSign₀ sk hst msg with
  | none => return none
  | some (p₁, hst₁) =>
  match ← scheme.swSign₀ sst msg p₁ with
  | none => return none
  | some (p₂, sess) =>
  match ← scheme.hwSign₁ sk hst₁ p₂ with
  | none => return none
  | some (p₃, pred, hst') =>
  match ← scheme.swSign₁ sess p₃ with
  | none => return none
  | some (σ, sst') => return some (σ, sst', pred, hst')

/-- Sign a list of messages sequentially by honest interactions, threading both states. A
failed session leaves both states unchanged. Returns, per message, the signature and the
predicted pair (or `none`), together with the final states. -/
def signAll (scheme : WSSHS m M PK SK S HSt BM SSt Sess P₁ P₂ P₃) (sk : SK) :
    SSt → HSt → List M → m (List (Option (S × (M × S))) × SSt × HSt)
  | sst, hst, [] => pure ([], sst, hst)
  | sst, hst, msg :: msgs => do
      let r ← scheme.interact sk sst hst msg
      match r with
      | none =>
          let (rs, sst', hst') ← scheme.signAll sk sst hst msgs
          return (none :: rs, sst', hst')
      | some (σ, sst', pred, hst') =>
          let (rs, sst'', hst'') ← scheme.signAll sk sst' hst' msgs
          return (some (σ, pred) :: rs, sst'', hst'')

/-- Check one result of `signAll`: the signature exists and verifies, and the predicted pair is
the pair the software output. -/
def checkResult [DecidableEq M] [DecidableEq S]
    (scheme : WSSHS m M PK SK S HSt BM SSt Sess P₁ P₂ P₃) (pk : PK) (msg : M) :
    Option (S × (M × S)) → m Bool
  | none => pure false
  | some (σ, pred) => do
      let ok ← scheme.verify pk msg σ
      return ok && decide (pred = (msg, σ))

/-- The correctness experiment of the manuscript: generate keys, boot both parties, sign the
given messages in order by honest interactions, and check every result. -/
def correctnessExperiment [DecidableEq M] [DecidableEq S]
    (scheme : WSSHS m M PK SK S HSt BM SSt Sess P₁ P₂ P₃) (msgs : List M) : m Bool := do
  let (pk, sk) ← scheme.keygen
  let (bm, hst₀) ← scheme.hwBoot sk
  let sst₀ ← scheme.swBoot pk bm
  let (rs, _, _) ← scheme.signAll sk sst₀ hst₀ msgs
  let results ← (msgs.zip rs).mapM fun (msg, r) => scheme.checkResult pk msg r
  return results.all id

/-- The scheme has correctness error at most `δ` when, for every list of `ℓ` messages, the
correctness experiment succeeds with probability at least `1 - δ ℓ` under `runtime`. -/
def Correct [DecidableEq M] [DecidableEq S] (scheme : WSSHS m M PK SK S HSt BM SSt Sess P₁ P₂ P₃)
    (runtime : ProbCompRuntime m) (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ msgs : List M,
    1 - δ msgs.length ≤ runtime.evalDist (scheme.correctnessExperiment msgs) {true}

end WSSHS

end SphincsG.SW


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
