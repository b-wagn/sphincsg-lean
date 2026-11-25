import SphincsG.SW.Proof.Pure.ArgSoundness
import SphincsG.SW.Proof.Pure.Reductions.Itsr
import SphincsG.SW.Proof.Pure.Reductions.ForsHt
import SphincsG.SW.Proof.Pure.Reductions.Soundness
import SphincsG.HW.Statements.Security
import SphincsG.HW.Statements.Assumptions.PrfMsg
import SphincsG.SW.Statements.RomTerm

/-!
# The decomposition statement for the pure-gate scheme (internal to the proof)

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13), an intermediate game of the proof of the main theorem (`Proof/Main.lean`).
The security statement of the development is `SecurityStatementSW` in `Statements/Security.lean`.

`DecompositionPure core arg c`: for the pure-gate scheme `schemePure core arg` with an arbitrary
pure gate `arg`, under the lazy random-oracle runtime for the scheme's hash functions started
from the initial cache `c` (`romRuntime core c`), for every forgery adversary `A` within a
budget `q` (`q.boot` boots, `q.sig0` first moves, `q.sig1` second moves, `q.hmsg`/`q.grind`/
`q.thash` hash queries),

  Adv^forge(A) ≤ Adv^sound(S(A)) + Adv^PRF_msg(B₁(A)) + C(q_S, 2)/|𝒪|
                 + Adv^ITSR-GRCS(B₂(A)) + Adv^ForsHt(B₃(A)),

together with the query bounds of the four pure-gate reductions: `S` makes at most
`q_H + q_F (L + 1)` `H_msg` queries and `q_G + q_F (L + 1)` `H^grind` queries, `B₁` at most `q_S`
function queries, `B₂` forwards the hash queries one-to-one within `(q_B, q_S, q_F)` game
queries, `B₃` stays within `(B (q_B + 1) + q_F, q_F)` signing queries and `q_T` `T_ℓ` queries.

All five terms are read under the same runtime `romRuntime core c`; `Adv^sound(S(A))` is the
soundness advantage of the pure gate (`Proof/Pure/ArgSoundness.lean`). The gate is a pure gate,
so it never contributes a query to any reduction's budget. Proved in
`SphincsG.SW.Proof.Pure.Decomposition` and `SphincsG.SW.Proof.Pure.Main` (`decompositionPure`).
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
structure QueryBudgetPure where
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
def WSSHS.UnforgeableAdversary.WithinBudgetPure
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (q : QueryBudgetPure) : Prop :=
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
`SphincsG.SW.Proof.Pure.Decomposition`/`Pure.Main`. -/
def DecompositionPure [Nonempty Pf]
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (c : (hashSpec core).QueryCache) : Prop :=
  ∀ (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (q : QueryBudgetPure),
    adv.WithinBudgetPure arg q →
    WSSHS.forgeAdvantage (romRuntime core c) adv ≤
      arg.soundAdvantage (grindLang core) (romRuntime core c) (soundnessAdvPure core arg adv) +
      (prfMsg core).prfAdvantage (prfReductionPure core arg adv c) +
      (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      ITSRGRCS.advantage (romRuntime core c) (itsrsReductionPure core arg adv) +
      ForsHt.advantage core (romRuntime core c) (forsHtReductionPure core arg adv) ∧
    (soundnessAdvPure core arg adv).main.IsQueryBoundP (IsHmsgQuery₀ core)
      (q.hmsg + q.sig1 * (gp.params.L + 1)) ∧
    (soundnessAdvPure core arg adv).main.IsQueryBoundP (IsGrindQuery₀ core)
      (q.grind + q.sig1 * (gp.params.L + 1)) ∧
    (prfReductionPure core arg adv c).IsQueryBoundP (· matches .inr _) q.sig0 ∧
    (itsrsReductionPure core arg adv).QueryBound q.boot q.sig0 q.sig1 ∧
    SW.ITSR.HmsgQueryBound (itsrsReductionPure core arg adv) q.hmsg ∧
    SW.ITSR.GrindQueryBound (itsrsReductionPure core arg adv) q.grind ∧
    (forsHtReductionPure core arg adv).QueryBound
      (gp.params.B * (q.boot + 1) + q.sig1) q.sig1 ∧
    ∀ pk, ((forsHtReductionPure core arg adv).main pk).IsQueryBoundP (IsThashQuery core) q.thash

end statements

end SphincsG.SW
