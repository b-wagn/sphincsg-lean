import SphincsG.SW.Proof.Decomposition
import SphincsG.SW.Proof.QueryBounds.Reductions
import SphincsG.SW.Proof.ITSR.RomBound

/-!
# The main theorem (software-assisted)

The security statement `SecurityStatementSW` holds: the decomposition `forgeAdvantage_le_sum`
(soundness hop, PRF hop, seed switch, union bound, faithful reductions) together with the
reductions' query bounds (`Proof/QueryBounds/Reductions.lean`).

The random-oracle corollary `forgeAdvantage_le_rom` replaces the ITSR-GRCS summand by the
closed form `itsrgrcsBound`, using the random-oracle bound on ITSR-GRCS
(`SphincsG.SW.Proof.ITSR.itsrgrcs_rom_bound`, `Proof/ITSR/Rom/`).
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- **The security statement holds**: the decomposition inequality together with the reductions'
query bounds. -/
theorem security [Nonempty Pf] (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) :
    SecurityStatementSW core arg := fun adv q hq =>
  ⟨forgeAdvantage_le_sum core arg adv q hq,
    (isQueryBoundP_congr_pred fun t => by rcases t with _ | _ <;> simp [IsPrfFnQuerySW]).1
      (prfReductionSW_queryBound core arg adv q hq),
    itsrsReductionSW_queryBound core arg adv q hq,
    itsrsReductionSW_hmsgQueryBound core arg adv q hq,
    itsrsReductionSW_grindQueryBound core arg adv q hq,
    forsHtReductionSW_queryBound core arg adv q hq,
    forsHtReductionSW_thashQueryBound core arg adv q hq⟩

/-- **The random-oracle corollary**: the forgery advantage is at most the soundness advantage of
`S`, the PRF advantage of `B₁`, the nonce-collision term, the closed-form ITSR-GRCS term at
`B₂`'s budget (`itsrgrcs_rom_bound`), and the FORS-HT advantage of `B₃`. -/
theorem forgeAdvantage_le_rom [Nonempty Pf]
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (q : QueryBudgetSW)
    (hq : adv.WithinBudgetSW arg q) :
    WSSHS.forgeAdvantage (runtime core) adv ≤
      arg.soundAdvantage (grindLang core) (runtime core) (soundnessAdvSW core arg adv) +
      (prfMsg core).prfAdvantage (prfReductionSW core arg adv) +
      (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q.boot q.sig0 q.hmsg q.grind
        (Nat.card core.Y) (Nat.card core.W) +
      ForsHt.advantage core (runtime core) (forsHtReductionSW core arg adv) :=
  (forgeAdvantage_le_sum core arg adv q hq).trans
    (add_le_add (add_le_add le_rfl (ITSR.itsrgrcs_rom_bound core (itsrsReductionSW core arg adv)
      q.boot q.sig0 q.sig1 q.hmsg q.grind (itsrsReductionSW_queryBound core arg adv q hq)
      (itsrsReductionSW_hmsgQueryBound core arg adv q hq)
      (itsrsReductionSW_grindQueryBound core arg adv q hq))) le_rfl)

end SphincsG.SW.Proof
