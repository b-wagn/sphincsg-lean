import SphincsG.HW.Proof.Faithful.Itsr
import SphincsG.HW.Proof.Faithful.ForsHt
import SphincsG.HW.Proof.PrfIdeal
import SphincsG.HW.Proof.UnionBound
import SphincsG.HW.Proof.SeedSwitch
import SphincsG.HW.Proof.QueryBounds.Reductions

/-!
# Decomposition of the forgery advantage

The first step of the proof of the main theorem: the forgery advantage is bounded by the PRF
advantage, the `Opt` collision probability, the ITSR-GRC advantage, and the FORS-HT coverage
advantage of three explicit reductions,

  Adv^forge(A) ≤ Adv^PRF_msg(B₁A) + C(q_S, 2)/|Y| + Adv^ITSR-GRC(B₂A) + Adv^ForsHt(B₃A).

The statistical term is the seed switch (`Proof/SeedSwitch.lean`): after the PRF hop the seed is
`W = f(Opt, m)` for a random function `f`, which is a fresh uniform seed, as in the ITSR-GRC
target oracle, unless a pair `(Opt, m)` repeats.

The main theorem (`Proof/Main.lean`) follows by bounding the ITSR-GRC summand with the
random-oracle bound `itsrgrc_rom_bound` (`ITSR/ITSRGRC/Proof/RomBound.lean`) at B₂'s query budget,
which is the statement's `romTerm`.

## Proof structure

Everything is read off one joint game `J` (`Proof/Games.lean`) in the scheme's own oracle world,
which outputs the triple of win bits `(forge, itsr, forsHt)`:

* `Proof/PrfHop.lean`, `Proof/PrfIdeal.lean`: B₁'s real world is the forgery game (E1), its
  ideal world is the forge marginal of the table world `J` (E2); so
  `Adv^forge(A) ≤ Adv^PRF(B₁A) + Pr[forge bit of J]`.
* `Proof/SeedSwitch.lean`: the forge bit of `J` is at most that of the fresh-seed world `J_W`
  plus `C(q_S, 2)/|Y|`.
* `Proof/UnionBound.lean`: on the support of `J_W`, the forge bit implies the ITSR-GRC bit or the
  FORS-HT bit (the case analysis below), so
  `Pr[forge bit] ≤ Pr[itsr bit] + Pr[forsHt bit]`.
* `Proof/Faithful/Itsr.lean`, `Proof/Faithful/ForsHt.lean`: the ITSR-GRC experiment with B₂ and
  the FORS-HT experiment with B₃ are exactly the corresponding marginals of `J_W`.

The query budget enters the decomposition only through the collision term (the number of
signing queries) and, via the companion query-bound theorems of the reductions
(`Proof/QueryBounds/Reductions.lean`), through the random-oracle bound `itsrgrc_rom_bound`.

## The case analysis

Let `(m*, σ* = (R*, σ_F*, σ_HT*))` be a valid forgery not returned by the signing oracle and let
`(md*, I*) := split(H_msg(R*, pk, m*))`.

* `(R*, m*)` was never a successful signing query, and every FORS leaf of `(I*, md*)` is
  covered by the leaves revealed by successful signing queries on `I*`: ITSR-GRC win (message
  freshness of `(R*, m*)` is pair freshness of the ITSR candidate).
* `(R*, m*)` was never a successful signing query and some leaf is uncovered: FORS-HT win, since
  B₃'s `ForsSign` log is exactly the `(I, md)` projection of the ITSR transcript.
* `(R*, m*)` was a successful signing query: then `(I*, md*)` was `ForsSign`-queried and `I*`
  was `HtSign`-queried, and `σ*` differs from the returned signature, so `σ_F*` or `σ_HT*` is a
  second valid answer: FORS-HT win (`Mismatch`).

-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR

namespace SphincsG.HW.Proof

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

open MeasureTheory in
/-- **Decomposition.** -/
theorem forgeAdvantage_le_sum (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) (hq : adv.WithinBudget q) :
    WSHS.forgeAdvantage (runtime core) adv ≤
      (prfMsg core).prfAdvantage (prfReduction core adv) +
      (q.sigUpd.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      ITSRGRC.advantage (runtime core) (itsrReduction core adv) +
      ForsHt.advantage core (runtime core) (forsHtReduction core adv) := by
  unfold PRFScheme.prfAdvantage
  rw [itsr_advantage_eq, fh_advantage_eq, ← prfReal_eq_forgeAdvantage]
  refine (Measure.apply_true_le_add_boolDist _
    𝒟[PRFScheme.prfIdealExperiment (prfReduction core adv)]).trans ?_
  have h2 := (prfIdeal_eq_jointForge core adv).trans_le
    ((seedSwitch core adv q hq).trans (add_le_add (jointForge_le core adv) le_rfl))
  refine (add_le_add h2 le_rfl).trans ?_
  exact le_of_eq (by ac_rfl)

end SphincsG.HW.Proof
