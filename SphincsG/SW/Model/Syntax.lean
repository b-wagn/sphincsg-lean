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
