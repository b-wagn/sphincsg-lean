import SphincsG.HW.Model.Unforgeability
import SphincsG.HW.Scheme.SphincsG
import SphincsG.HW.Statements.Assumptions.PrfMsg
import SphincsG.HW.Statements.Assumptions.ForsHtCoverage
import SphincsG.HW.Statements.Reductions
import SphincsG.HW.Statements.RomTerm

/-!
# SPHINCS-G: the security statement

The main theorem for the hardware-only SPHINCS-G scheme in the random-oracle model, as a
proposition (`SecurityStatement`). The reductions are explicit programs
(`SphincsG.Statements.Reductions`); the random-oracle term is the closed form
`romTerm` (`SphincsG.Statements.RomTerm`). The proof is `SphincsG.Proof.Main`.

## The statement

For every adversary `A` against `SphincsG.scheme` within a query budget `q` (at most `q.boot`
boot queries, `q.sigUpd` signing queries, and `q.hmsg`, `q.grind`, `q.thash` queries to the
random oracles `H_msg`, `H^grind`, `T_ℓ`; uniform sampling is free),

  Adv^forge(A) ≤ Adv^PRF_msg(B₁(A)) + C(q_S,2)/|𝒪| + romTerm(gp, |Y|, |𝒲|, q) + Adv^ForsHt(B₃(A)),

together with the query bounds of `B₁(A)` and `B₃(A)` (`q_S` function queries; `B(q_B+1)+q_S`
`HtSign`, `q_S` `ForsSign`, `q_T` `T_ℓ` queries).

* `Adv^PRF_msg` is the PRF assumption on `PRF_msg` (`Statements/Assumptions/PrfMsg.lean`).
* `Adv^ForsHt` is the coverage-unforgeability assumption on FORS + hypertree, the part of the
  analysis shared with SPHINCS+ (`Statements/Assumptions/ForsHtCoverage.lean`).
* `romTerm` is a closed-form function of the parameters `h, a, k, B, L`, of `|Y|`, `|𝒲|` and of the
  query budget (`SphincsG.Statements.RomTerm`, `itsrgrcBoundTight`). It is what the random-oracle
  analysis of the *novel* part (interleaved target-subset resilience with grind and reset,
  `Proof/ITSR/Union/`) produces. It does not depend on `q.thash`: the `T_ℓ` queries only matter
  for the FORS-HT assumption, which is read at B₃'s budget.

The standard SPHINCS+ bound has the same shape with the ITSR term in place of `romTerm` and the
same FORS-HT assumption.

## Resource accounting

Adversary types carry no resource bound, so the inequality alone would be vacuous if the
reductions could be arbitrary. `SecurityStatement` therefore also asserts the reductions' query
counts in terms of the budget of `A` (proved as `prfReduction_queryBound`,
`forsHtReduction_queryBound`, `forsHtReduction_thashQueryBound`). Running time is not
formalized: the assumed PRF and FORS-HT advantages are to be read for the *explicit* programs
`B₁(A)`, `B₃(A)`, whose cost is one run of `A` plus the simulation; query budgets alone do not
make the assumptions meaningful, since a computationally unbounded `OracleComp` program can
brute-force `PRF` keys from a single revealed value.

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
(`SphincsG.Statements.RomTerm`) at the adversary's budget, with `q₁ := q.boot` resets and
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

/-! ### Main theorem -/

/-- **Theorem A (main theorem), as a proposition.** For every adversary within the budget `q`,

  Adv^forge(A) ≤ Adv^PRF_msg(B₁(A)) + C(q_S, 2)/|𝒪| + romTerm(gp, |Y|, |𝒲|, q) + Adv^ForsHt(B₃(A)),

where `B₁(A)` makes at most `q_S` function queries and `B₃(A)` at most `B(q_B+1)+q_S` `HtSign`,
`q_S` `ForsSign` and `q_T` `T_ℓ` queries. The term `C(q_S, 2) / |𝒪|` is the probability that two
signing queries sample the same nonce `Opt ∈ 𝒪 = core.Opt` (after which the grind seeds are no longer
independent); the nonce never leaves the signer, so `𝒪` can be larger than `Y`.
Proved in `SphincsG.Proof.Main` (`forgeAdvantage_le`, `security`). -/
def SecurityStatement : Prop :=
  ∀ (adv : WSHS.UnforgeableAdversary (romScheme core)) (q : QueryBudget),
    adv.WithinBudget q →
    WSHS.forgeAdvantage (runtime core) adv ≤
      (prfMsg core).prfAdvantage (prfReduction core adv) +
      (q.sigUpd.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      romTerm gp (Nat.card core.Y) (Nat.card core.W) q +
      ForsHt.advantage core (runtime core) (forsHtReduction core adv) ∧
    (prfReduction core adv).IsQueryBoundP (· matches .inr _) q.sigUpd ∧
    (forsHtReduction core adv).QueryBound (gp.params.B * (q.boot + 1) + q.sigUpd) q.sigUpd ∧
    ∀ pk, ((forsHtReduction core adv).main pk).IsQueryBoundP (IsThashQuery core) q.thash

end statements

end SphincsG
