import SphincsG.SW.Statements.Assumptions.ArgSoundness
import SphincsG.SW.Statements.Reductions.Itsr
import SphincsG.SW.Statements.Reductions.ForsHt
import SphincsG.SW.Statements.Reductions.Soundness
import SphincsG.HW.Statements.Security
import SphincsG.HW.Statements.Assumptions.PrfMsg
import SphincsG.SW.Statements.RomTerm

/-!
# SPHINCS-G software-assisted: the security (decomposition) statement

The decomposition theorem for the software-assisted SPHINCS-G scheme, as a proposition
(`SecurityStatementSW`): **for every fixed instantiation `f` of the hash functions**
(`fixedRuntime core f`, `Scheme/Runtime.lean`), for every argument system `arg` and every forgery
adversary `A` within a budget `q` (`q.boot` boots, `q.sig0` first moves, `q.sig1` second moves,
`q.hmsg`/`q.grind`/`q.thash` hash queries),

  Adv^forge(A) ≤ Adv^sound(S(A)) + Adv^PRF_msg(B₁(A)) + C(q_S, 2)/|𝒪|
                 + Adv^ITSR-GRCS(B₂(A)) + Adv^ForsHt(B₃(A)),

together with the query bounds of the four reductions: `S` makes at most `q_H + q_F (L + 1)`
`H_msg` queries and `q_G + q_F (L + 1)` `H^grind` queries (the adversary's, the simulated
hardware's, and a dead grind of at most `L` attempts per second move), `B₁` at most `q_S`
function queries, `B₂` forwards the hash queries one-to-one within `(q_B, q_S, q_F)` game
queries, `B₃` within `(B (q_B + 1) + q_F, q_F)` signing queries and `q_T` `T_ℓ` queries.
`q_S := q.sig0` is the number of first moves, where the grind seed is drawn; the nonce-collision
term `C(q_S, 2)/|𝒪|` and the seed switch read that count.

## Why a fixed instantiation

All five terms are read under the same runtime, in which every hash oracle is the fixed function
`f`. Then

* `Adv^sound(S(A))` is the standard-model soundness of `arg` for the *concrete* language of first
  hits under `f` (`grindLang core` evaluated by `f`, a pure predicate: `Proof/FixedSanity.lean`),
  the assumption on a succinct argument for a fixed circuit, read as a named-reduction
  assumption on the explicit reduction `S(A)` (`Proof/Main.lean`; the verifier is a pure
  function, so it is sound for one concrete language, not for a language that changes with a
  random oracle);
* `Adv^ITSR-GRCS(B₂(A))` and `Adv^ForsHt(B₃(A))` are standard-model assumptions on the concrete
  hash functions `f` (`T_ℓ`, `H_msg`, `H^grind`); `Adv^PRF_msg(B₁(A))` is the keyed PRF
  assumption on `PRF_msg`, which is a pure field of `core` and independent of `f` (only the
  reduction `B₁` evaluates `f`).

The query bounds count oracle queries; under a fixed `f` they are to be read as counts of hash
evaluations, see `Proof/Main.lean`.

The random-oracle bound on ITSR-GRCS (`Statements/RomTerm.lean`, proved in
`Proof/ITSR/RomBound.lean`) is a separate theorem, under the random-oracle runtime. The two are
combined only heuristically (ITSR-GRCS with the concrete hash is assumed no easier than with a
random one); `Proof/Main.lean` states that step as an explicit hypothesis and explains why it
cannot be discharged in Lean (manuscript notes §2.1, decided 2026-10-29 and 2026-11-05).

The decomposition is in fact proved for the lazy random-oracle runtime from an arbitrary initial
cache (`DecompositionSW core arg c`, `Proof/Decomposition.lean`); the fixed-function statement is
its instance at the total cache of `f`, the random-oracle reading its instance at the empty
cache. `arg.verify` is a pure gate, so it never contributes a query to any reduction's budget.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW

open SphincsG SphincsG.SW.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

section statements

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- A query budget for a software-assisted forgery adversary: the three hardware-oracle counts
`q_B`, `q_S` (first move), `q_F` (second move), and the hash-query counts. -/
structure QueryBudgetSW where
  /-- Boot queries `q_B`. -/
  boot : ℕ
  /-- First-move queries `q_S` (seeds are drawn here). -/
  sig0 : ℕ
  /-- Second-move queries `q_F`. -/
  sig1 : ℕ
  /-- `H_msg` queries `q_H`. -/
  hmsg : ℕ
  /-- `H^grind` queries `q_G`. -/
  grind : ℕ
  /-- `T_ℓ` queries `q_T`. -/
  thash : ℕ

variable {core} in
/-- The adversary stays within the budget `q` on every input: at most `q.boot` boots, `q.sig0`
first moves, `q.sig1` second moves, and `q.hmsg`/`q.grind`/`q.thash` hash queries. -/
def WSSHS.UnforgeableAdversary.WithinBudgetSW
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (q : QueryBudgetSW) : Prop :=
  adv.QueryBound q.boot q.sig0 q.sig1 ∧
  ∀ pk bm hst,
    (adv.main pk bm hst).IsQueryBoundP (IsHmsgQuery core) q.hmsg ∧
    (adv.main pk bm hst).IsQueryBoundP (IsGrindQuery core) q.grind ∧
    (adv.main pk bm hst).IsQueryBoundP (IsThashQuery core) q.thash

/-- **The decomposition at an initial cache `c`**, as a proposition: under the lazy
random-oracle runtime started from `c` (`romRuntime core c`), for every forgery adversary within
the budget `q`, the forgery advantage is bounded by the soundness advantage of `S`, the PRF
advantage of `B₁` (which simulates the hash oracles from `c`), the nonce-collision term, the
ITSR-GRCS advantage of `B₂` and the FORS-HT advantage of `B₃`, with the four reductions' query
bounds (`S`: `H_msg` and `H^grind` queries, its `T_ℓ` queries are not tracked; `B₁`: function
queries; `B₂`: game and hash queries; `B₃`: signing and `T_ℓ` queries). Proved for every `c` in
`SphincsG.SW.Proof.Decomposition`/`Main`. -/
def DecompositionSW [Nonempty Pf]
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (c : (hashSpec core).QueryCache) : Prop :=
  ∀ (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (q : QueryBudgetSW),
    adv.WithinBudgetSW arg q →
    WSSHS.forgeAdvantage (romRuntime core c) adv ≤
      arg.soundAdvantage (grindLang core) (romRuntime core c) (soundnessAdvSW core arg adv) +
      (prfMsg core).prfAdvantage (prfReductionSW core arg adv c) +
      (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      ITSRGRCS.advantage (romRuntime core c) (itsrsReductionSW core arg adv) +
      ForsHt.advantage core (romRuntime core c) (forsHtReductionSW core arg adv) ∧
    (soundnessAdvSW core arg adv).main.IsQueryBoundP (IsHmsgQuery₀ core)
      (q.hmsg + q.sig1 * (gp.params.L + 1)) ∧
    (soundnessAdvSW core arg adv).main.IsQueryBoundP (IsGrindQuery₀ core)
      (q.grind + q.sig1 * (gp.params.L + 1)) ∧
    (prfReductionSW core arg adv c).IsQueryBoundP (· matches .inr _) q.sig0 ∧
    (itsrsReductionSW core arg adv).QueryBound q.boot q.sig0 q.sig1 ∧
    SW.ITSR.HmsgQueryBound (itsrsReductionSW core arg adv) q.hmsg ∧
    SW.ITSR.GrindQueryBound (itsrsReductionSW core arg adv) q.grind ∧
    (forsHtReductionSW core arg adv).QueryBound
      (gp.params.B * (q.boot + 1) + q.sig1) q.sig1 ∧
    ∀ pk, ((forsHtReductionSW core arg adv).main pk).IsQueryBoundP (IsThashQuery core) q.thash

/-- **The decomposition theorem, as a proposition**: for every fixed instantiation `f` of the hash
functions, the decomposition holds under the fixed-function runtime `fixedRuntime core f`. All
five terms are then standard-model quantities for the concrete hashes `f`; in particular the
soundness term is soundness of `arg` for the concrete language of first hits. Proved in
`SphincsG.SW.Proof.Main` (`security`). -/
def SecurityStatementSW [Nonempty Pf]
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) : Prop :=
  ∀ f : HashFns core, DecompositionSW core arg (fullCache core f)

end statements

end SphincsG.SW
