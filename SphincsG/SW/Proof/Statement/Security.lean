import SphincsG.SW.Proof.Reductions.Itsr
import SphincsG.SW.Proof.Reductions.ForsHt
import SphincsG.SW.Proof.Reductions.Soundness
import SphincsG.HW.Statements.Security
import SphincsG.HW.Statements.Assumptions.PrfMsg

/-!
# SPHINCS-G software-assisted: the security (decomposition) statement

The decomposition theorem for the software-assisted SPHINCS-G scheme, as a proposition
(`SecurityStatementSW`). Unlike the hardware-only statement, the ITSR term is kept as the
*assumption* `Adv^ITSR-GRCS(B₂(A))`: the closed-form random-oracle bound is plugged in separately
(`Proof/Main.lean`, via `Proof/ItsrRom/Bound.lean`'s `itsrgrcs_rom_bound`), so the two
idealizations stay in different steps (decided 2026-10-29).

For every argument system `arg` and every forgery adversary `A` within a budget `q` (`q.boot`
boots, `q.sig0` first moves, `q.sig1` second moves, `q.hmsg`/`q.grind`/`q.thash` random-oracle
queries),

  Adv^forge(A) ≤ Adv^sound(S(A)) + Adv^PRF_msg(B₁(A)) + C(q_S, 2)/|𝒪|
                 + Adv^ITSR-GRCS(B₂(A)) + Adv^ForsHt(B₃(A)),

together with the query bounds of the four reductions. `q_S := q.sig0` is the number of first
moves, where the grind seed is drawn; the nonce-collision term `C(q_S, 2)/|𝒪|` and the seed switch
read that count. The soundness advantage is read under the same ambient runtime; `arg.verify` is a
pure gate, so it never contributes a query to any reduction's budget.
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
`q_B`, `q_S` (first move), `q_F` (second move), and the random-oracle counts. -/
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
first moves, `q.sig1` second moves, and `q.hmsg`/`q.grind`/`q.thash` random-oracle queries. -/
def WSSHS.UnforgeableAdversary.WithinBudgetSW
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (q : QueryBudgetSW) : Prop :=
  adv.QueryBound q.boot q.sig0 q.sig1 ∧
  ∀ pk bm hst,
    (adv.main pk bm hst).IsQueryBoundP (IsHmsgQuery core) q.hmsg ∧
    (adv.main pk bm hst).IsQueryBoundP (IsGrindQuery core) q.grind ∧
    (adv.main pk bm hst).IsQueryBoundP (IsThashQuery core) q.thash

/-- **The decomposition theorem, as a proposition.** For every forgery adversary within the
budget `q`, the forgery advantage is bounded by the soundness advantage of `S`, the PRF advantage
of `B₁`, the nonce-collision term, the ITSR-GRCS advantage of `B₂` and the FORS-HT advantage of
`B₃`, with the four reductions' query bounds. Proved in `SphincsG.SW.Proof.Main`. -/
def SecurityStatementSW [Nonempty Pf]
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) : Prop :=
  ∀ (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (q : QueryBudgetSW),
    adv.WithinBudgetSW arg q →
    WSSHS.forgeAdvantage (runtime core) adv ≤
      arg.soundAdvantage (grindLang core) (runtime core) (soundnessAdvSW core arg adv) +
      (prfMsg core).prfAdvantage (prfReductionSW core arg adv) +
      (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      ITSRGRCS.advantage (runtime core) (itsrsReductionSW core arg adv) +
      ForsHt.advantage core (runtime core) (forsHtReductionSW core arg adv) ∧
    (prfReductionSW core arg adv).IsQueryBoundP (· matches .inr _) q.sig0 ∧
    (itsrsReductionSW core arg adv).QueryBound q.boot q.sig0 q.sig1 ∧
    SW.ITSR.HmsgQueryBound (itsrsReductionSW core arg adv) q.hmsg ∧
    SW.ITSR.GrindQueryBound (itsrsReductionSW core arg adv) q.grind ∧
    (forsHtReductionSW core arg adv).QueryBound
      (gp.params.B * (q.boot + 1) + q.sig1) q.sig1 ∧
    ∀ pk, ((forsHtReductionSW core arg adv).main pk).IsQueryBoundP (IsThashQuery core) q.thash

end statements

/-! ### The random-oracle bound on ITSR-GRCS

The random-oracle bound on ITSR-GRCS (manuscript, Conjecture on ITSR-GRCS) is the first ITSR-GRC
bound: `F · LCov` with `F = q_H + 1 + L q₂` candidates, plus the seed terms
`C(q₂, 2)/|𝒲| + q₂ q_G/|𝒲|`. The hidden-key analysis of ITSR-GRC does not apply, since the seed
`W` is handed to the adversary by `Start`; the bound is proved in `Proof/ItsrRom/`
(`itsrgrcs_rom_bound : ItsrgrcsRomBound core`) by an eager-game reduction and a ghost potential.
It is stated here as a proposition so that the decomposition and the random-oracle bound remain
separate steps. -/

/-- The ITSR-GRCS bound in the random-oracle model (closed form). -/
noncomputable def itsrgrcsBound (p : SLHDSA.Params) (B L q₁ q₂ qH qG : ℕ) (cardY cardW : ℕ) :
    ℝ≥0∞ :=
  (candCount L q₂ qH : ℝ≥0∞) *
      landingCover (candCount L q₂ qH)
        (((2 : ℝ≥0∞) ^ p.h)⁻¹ * ((L : ℝ≥0∞) * q₂ / (cardY : ℝ≥0∞)))
        (presenceCount B q₁ q₂) p.k ((2 : ℝ≥0∞) ^ p.h)⁻¹ ((2 : ℝ≥0∞) ^ p.a)⁻¹ +
    ((q₂.choose 2 : ℝ≥0∞) / (cardW : ℝ≥0∞) + (q₂ : ℝ≥0∞) * qG / (cardW : ℝ≥0∞))

section conjecture

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- **The random-oracle bound on ITSR-GRCS**, as a proposition: every adversary within the
budget `(q₁, q₂, q₃, q_H, q_G)` has advantage at most `itsrgrcsBound` (the bound does not depend
on the number `q₃` of `Finish` queries). Proved in `Proof/ItsrRom/Bound.lean`. -/
def ItsrgrcsRomBound : Prop :=
  ∀ (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L) (q₁ q₂ q₃ qH qG : ℕ),
    adv.QueryBound q₁ q₂ q₃ → SW.ITSR.HmsgQueryBound adv qH → SW.ITSR.GrindQueryBound adv qG →
    ITSRGRCS.advantage (runtime core) adv ≤
      itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
        (Nat.card core.W)

end conjecture

end SphincsG.SW
