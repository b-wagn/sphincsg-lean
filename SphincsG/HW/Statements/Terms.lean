import SphincsG.HW.Model.Unforgeability
import SphincsG.HW.Scheme.SphincsG
import SphincsG.HW.Statements.Assumptions.PrfMsg
import SphincsG.HW.Statements.Assumptions.ForsHtCoverage
import SphincsG.HW.Statements.Reductions
import SphincsG.HW.Statements.ItsrgrcBound

/-!
# SPHINCS-G: the quantities of the statements

The query budget of a forgery adversary (`QueryBudget`, `WithinBudget`), the random-oracle term
of the main theorem (`romTerm`) and the closed-form correctness bound (`correctnessBound`), with
which the headline theorems `security` (`Statements/Security.lean`) and `correctness`
(`Statements/Correctness.lean`) are stated. The reductions are explicit programs
(`Statements/Reductions.lean`); the closed forms of the random-oracle analysis are in
`Statements/ItsrgrcBound.lean`.

## Resource accounting

Adversary types carry no resource bound, so an inequality alone would be vacuous if the
reductions could be arbitrary. The headline theorems therefore also assert the reductions' query
counts in terms of the budget of `A` (proved as `prfReduction_queryBound`,
`forsHtReduction_queryBound`, `forsHtReduction_thashQueryBound`, `prfCorrReduction_queryBound`).
Running time is not formalized: the assumed PRF and FORS-HT advantages are to be read for the
*explicit* programs `B₁(A)`, `B₃(A)`, whose cost is one run of `A` plus the simulation; query
budgets alone do not make the assumptions meaningful, since a computationally unbounded
`OracleComp` program can brute-force `PRF` keys from a single revealed value.

## Parameter agnosticism

Every statement is for an arbitrary `gp : ValidatedParams` and arbitrary query counts.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### Hash-query bounds -/

/-- The index of an `H_msg` query among the ambient SPHINCS-G oracles, extended by an arbitrary
game-oracle index type `κ`. -/
def IsHmsgQuery {κ : Type} : (romSpec core).Domain ⊕ κ → Prop
  | .inl (.inr (.inl (.hmsg _ _ _ _))) => True
  | _ => False

instance {κ : Type} : DecidablePred (IsHmsgQuery core (κ := κ)) := by
  intro q
  unfold IsHmsgQuery
  split <;> infer_instance

/-- The index of a `T_ℓ` (tweakable hash) query among the ambient SPHINCS-G oracles, extended by
an arbitrary game-oracle index type `κ`. -/
def IsThashQuery {κ : Type} : (romSpec core).Domain ⊕ κ → Prop
  | .inl (.inr (.inl (.thash _ _ _))) => True
  | _ => False

instance {κ : Type} : DecidablePred (IsThashQuery core (κ := κ)) := by
  intro q
  unfold IsThashQuery
  split <;> infer_instance

/-- The index of an `H^grind` query among the ambient SPHINCS-G oracles, extended by an arbitrary
game-oracle index type `κ`. -/
def IsGrindQuery {κ : Type} : (romSpec core).Domain ⊕ κ → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

instance {κ : Type} : DecidablePred (IsGrindQuery core (κ := κ)) := by
  intro q
  unfold IsGrindQuery
  split <;> infer_instance

section statements

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The hardware-only scheme in the random-oracle world. -/
abbrev romScheme := scheme (gp := gp) core (m := OracleComp (romSpec core))

/-- A query budget for a forgery adversary: bounds on every oracle except uniform sampling. -/
structure QueryBudget where
  /-- Boot queries `q_B`. -/
  boot : ℕ
  /-- Signing queries `q_S`. -/
  sigUpd : ℕ
  /-- `H_msg` queries `q_H`. -/
  hmsg : ℕ
  /-- `H^grind` queries `q_G`. -/
  grind : ℕ
  /-- `T_ℓ` queries `q_T`. -/
  thash : ℕ

/-- **The random-oracle term** of the main theorem: the tight ITSR-GRC bound `itsrgrcBoundTight`
(`SphincsG.HW.Statements.ItsrgrcBound`) at the adversary's budget, with `q₁ := q.boot` resets and
`q₂ := q.sigUpd` target queries; `q.thash` plays no role. -/
noncomputable def romTerm (gp : ValidatedParams) (cardY cardW : ℕ) (q : QueryBudget) : ℝ≥0∞ :=
  itsrgrcBoundTight gp.params.toParams gp.params.B gp.params.L q.boot q.sigUpd q.hmsg q.grind
    cardY cardW

variable {core} in
/-- The adversary stays within the budget `q` on every input: at most `q.boot` boot queries,
`q.sigUpd` signing queries, and `q.hmsg`, `q.grind`, `q.thash` queries to the respective random
oracles. Uniform sampling is unrestricted. -/
def WSHS.UnforgeableAdversary.WithinBudget (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) : Prop :=
  adv.QueryBound q.boot q.sigUpd ∧
  ∀ pk hst,
    (adv.main pk hst).IsQueryBoundP (IsHmsgQuery core) q.hmsg ∧
    (adv.main pk hst).IsQueryBoundP (IsGrindQuery core) q.grind ∧
    (adv.main pk hst).IsQueryBoundP (IsThashQuery core) q.thash

/-! ### Resource accounting of the reductions

The reductions `prfReduction` (B₁) and `forsHtReduction` (B₃) are defined in
`SphincsG.Statements.Reductions`, B₂ in `SphincsG.Proof.Reductions.Itsr`. Adversary types carry
no resource bound, so the inequality alone would be vacuous if the reductions could be
arbitrary; the companion theorems in `SphincsG.Proof.QueryBounds.Reductions` pin their query
counts to the budget of `A`:

* `prfReduction_queryBound`: B₁ makes at most `q.sigUpd` function queries;
* `itsrReduction_queryBound`: B₂ makes at most `q.boot` resets and `q.sigUpd` target queries,
  and (`itsrReduction_hmsgQueryBound`, `itsrReduction_grindQueryBound`) forwards `H_msg` and
  `H^grind` queries one-to-one;
* `forsHtReduction_queryBound`: B₃ makes at most `B · (q.boot + 1) + q.sigUpd` hypertree and
  `q.sigUpd` FORS signing queries, and (`forsHtReduction_thashQueryBound`) forwards `T_ℓ` queries
  one-to-one, which is the budget at which the FORS-HT assumption is read.

The `+ 1` in B₃'s budget is the forgery game's initial `Boot`: the FORS-HT game provides no
initial state, so B₃ builds it with `B` `HtSign` queries. B₂ instead pre-signs the ITSR game's
initial prepared list. -/

/-! ### The correctness bound -/

/-- The closed-form part of the correctness bound for `ℓ` signatures:
`C(ℓ,2)/|𝒪| + C(ℓ,2)/|𝒲| + C(ℓL,2)/|Y| + (B + ℓ)(B - 1)/2^h + ℓ (1 - B/2^h)^L`
(`Statements/Correctness.lean`). -/
noncomputable def correctnessBound (gp : ValidatedParams) (cardOpt cardW cardY : ℕ) (ℓ : ℕ) :
    ℝ≥0∞ :=
  (ℓ.choose 2 : ℝ≥0∞) / cardOpt + (ℓ.choose 2 : ℝ≥0∞) / cardW +
    ((ℓ * gp.params.L).choose 2 : ℝ≥0∞) / cardY +
    ((gp.params.B + ℓ : ℕ) : ℝ≥0∞) * ((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h +
    (ℓ : ℝ≥0∞) * (1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h) ^ gp.params.L

end statements

end SphincsG
