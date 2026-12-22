import SphincsG.HW.Proof.Decomposition
import SphincsG.HW.Proof.ITSR.Union.Bound
import SphincsG.HW.Proof.Correctness.Bound

/-!
# The main theorem

The proofs of the headline theorems `security` (`Statements/Security.lean`) and `correctness`
(`Statements/Correctness.lean`), whose statements are written out there. Theorem A assembled: the decomposition `forgeAdvantage_le_sum` (PRF hop, seed switch, union
bound) with the ITSR-GRC summand bounded by the tight random-oracle bound
`itsrgrc_rom_bound_tight` (`SphincsG.Proof.ITSR.Union`), applied to the reduction B₂ at the
adversary's budget (`itsrReduction_queryBound`, `itsrReduction_hmsgQueryBound`,
`itsrReduction_grindQueryBound`). The first, non-tight random-oracle bound `itsrgrc_rom_bound`
(`SphincsG.Proof.ITSR.RomBound`) is kept as an independent result and is not used here.

The correctness bound (`correctnessExperiment_ge`): the correctness experiment succeeds exactly
when no signing aborts (`correctnessExperiment_eq_abortFree`), the abort probability is at most
the PRF advantage of `prfCorrReduction` plus the abort probability of the table world
(`abortProbability_le_table`), and the latter is within `correctnessBound`
(`tableAbortProbability_le`, `Proof/Correctness/`).
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.Proof

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- **Theorem A (main theorem).** -/
theorem forgeAdvantage_le (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) (hq : adv.WithinBudget q) :
    WSHS.forgeAdvantage (runtime core) adv ≤
      (prfMsg core).prfAdvantage (prfReduction core adv) +
      (q.sigUpd.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      romTerm gp (Nat.card core.Y) (Nat.card core.W) q +
      ForsHt.advantage core (runtime core) (forsHtReduction core adv) := by
  let : Fintype core.Y := Fintype.ofFinite core.Y
  let : Fintype core.W := Fintype.ofFinite core.W
  exact (forgeAdvantage_le_sum core adv q hq).trans
    (add_le_add (add_le_add le_rfl (Union.itsrgrc_rom_bound_tight core (itsrReduction core adv)
      q.boot q.sigUpd q.hmsg q.grind (itsrReduction_queryBound core adv q hq)
      (itsrReduction_hmsgQueryBound core adv q hq) (itsrReduction_grindQueryBound core adv q hq)))
      le_rfl)

/-- The function-query bound of B₁ with the predicate of the statement. -/
theorem prfReduction_fnQueryBound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) (hq : adv.WithinBudget q) :
    (prfReduction core adv).IsQueryBoundP (· matches .inr _) q.sigUpd :=
  (isQueryBoundP_congr_pred fun t => by rcases t with _ | _ <;> simp [IsPrfFnQuery]).1
    (prfReduction_queryBound core adv q hq)

/-- **The correctness bound.** The correctness experiment succeeds with probability at least
`1 - Adv^PRF(B(msgs)) - correctnessBound(ℓ)`. -/
theorem correctnessExperiment_ge (msgs : List (List Byte)) :
    1 - ((prfMsg core).prfAdvantage (prfCorrReduction core msgs) +
        correctnessBound gp (Nat.card core.Opt) (Nat.card core.W) (Nat.card core.Y)
          msgs.length) ≤
      (runtime core).evalDist ((romScheme core).correctnessExperiment msgs) {true} := by
  show 1 - _ ≤ (ProbCompRuntime.rom (hashSpec core) ∅).evalDist
    ((scheme core).correctnessExperiment msgs) {true}
  rw [correctnessExperiment_eq_abortFree, Corr.abortFree_true_eq]
  exact tsub_le_tsub_left ((abortProbability_le_table core msgs).trans
    (add_le_add le_rfl (Corr.tableAbortProbability_le core msgs))) 1

end SphincsG.Proof
