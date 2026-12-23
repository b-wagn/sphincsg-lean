import SphincsG.SW.Statements.Reductions.Itsr
import SphincsG.SW.Statements.Reductions.ForsHt
import SphincsG.SW.Statements.Reductions.Soundness
import SphincsG.HW.Statements.Terms
import SphincsG.HW.Statements.Assumptions.PrfMsg
import SphincsG.SW.Statements.ItsrgrcsBound

/-!
# SPHINCS-G software-assisted: the quantities of the statements

The query budget of a software-assisted forgery adversary (`QueryBudgetSW`, `WithinBudgetSW`)
and the query predicates with which the headline theorems of `Statements/Security.lean` are
stated. The reductions are explicit programs (`Statements/Reductions*.lean`); the closed form of
the random-oracle bound on ITSR-GRCS is `itsrgrcsBound` (`Statements/ItsrgrcsBound.lean`).
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- A predicate on the queries of an oracle world, read in a world extended on the right: the
additional oracles (here: the hardware oracles) never satisfy it. -/
def inWorld {ι κ : Type} (P : ι → Prop) : ι ⊕ κ → Prop
  | .inl t => P t
  | .inr _ => False

instance {ι κ : Type} (P : ι → Prop) [DecidablePred P] : DecidablePred (inWorld (κ := κ) P) := by
  intro t
  unfold inWorld
  split <;> infer_instance

/-- Queries to the right summand of an oracle world (here: to the argument's oracle, in the
world `romSpec core + aSpec`). -/
def IsArgQuery {ι κ : Type} : ι ⊕ κ → Prop
  | .inl _ => False
  | .inr _ => True

instance {ι κ : Type} : DecidablePred (IsArgQuery (ι := ι) (κ := κ)) := by
  intro t
  unfold IsArgQuery
  split <;> infer_instance

section statements

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-- A query budget for a software-assisted forgery adversary: the three hardware-oracle counts
`q_B`, `q_S` (first move), `q_F` (second move), the hash-query counts, and the number of queries
to the argument's oracle. -/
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
  /-- Queries to the argument's oracle `q_ρ`. -/
  arg : ℕ

variable {core aSpec} in
/-- The adversary stays within the budget `q` on every input: at most `q.boot` boots, `q.sig0`
first moves, `q.sig1` second moves, `q.hmsg`/`q.grind`/`q.thash` queries to the scheme's hash
functions and `q.arg` queries to the argument's oracle. -/
def WSSHS.UnforgeableAdversary.WithinBudgetSW
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (q : QueryBudgetSW) : Prop :=
  adv.QueryBound q.boot q.sig0 q.sig1 ∧
  ∀ pk bm hst,
    (adv.main pk bm hst).IsQueryBoundP (inWorld (IsHmsgQuery core)) q.hmsg ∧
    (adv.main pk bm hst).IsQueryBoundP (inWorld (IsGrindQuery core)) q.grind ∧
    (adv.main pk bm hst).IsQueryBoundP (inWorld (IsThashQuery core)) q.thash ∧
    (adv.main pk bm hst).IsQueryBoundP (inWorld IsArgQuery) q.arg

end statements

end SphincsG.SW
