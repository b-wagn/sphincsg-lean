import SphincsG.SW.Proof.SoundnessHop
import SphincsG.SW.Proof.PrfIdeal
import SphincsG.SW.Proof.SeedSwitch
import SphincsG.SW.Proof.UnionBound
import SphincsG.SW.Proof.Faithful.Itsr
import SphincsG.SW.Proof.Faithful.Dead
import SphincsG.SW.Proof.Faithful.ForsHt

/-!
# Decomposition of the forgery advantage (software-assisted)

  Adv^forge(A) ≤ Adv^sound(S A) + Adv^PRF_msg(B₁ A) + C(q_S, 2)/|𝒪| + Adv^ITSR-GRCS(B₂ A)
                 + Adv^ForsHt(B₃ A),

under the lazy random-oracle runtime from an arbitrary initial cache `c` (`romRuntime core c`),
hence in particular under every fixed instantiation of the hash functions
(`fixedRuntime core f = romRuntime core (fullCache core f)`, `Scheme/Runtime.lean`). No hop
needs the cache to be empty: dead queries are invisible and replay holds from every cache, the
seed switch counts only the PRF seed table, and the union bound only uses that the cache grows.

## Proof structure

* `Proof/SoundnessHop.lean`: real scheme → hybrid scheme (local grinding), at the cost of the
  soundness advantage of `S` for the language of first hits.
* `Proof/PrfHop.lean`, `Proof/PrfIdeal.lean`: B₁'s real world is the hybrid forgery game, its
  ideal world is the forge marginal of the table-world joint game `J`.
* `Proof/SeedSwitch.lean`: table world → fresh-seed world, `C(q_S, 2)/|𝒪|`, one seed per first
  move.
* `Proof/UnionBound.lean`: on the support of the fresh-seed joint game, forge ⇒ ITSR-GRCS ∨
  FORS-HT (records are made at the second move).
* `Proof/Faithful/Dead.lean`, `Proof/Faithful/Itsr.lean`: the ITSR-GRCS experiment with B₂ is
  the ITSR marginal of the fresh-seed joint game (through the dead-marker variant of the game,
  which is invisible by replay).
* `Proof/Faithful/ForsHt.lean`: the FORS-HT experiment with B₃ is the FORS-HT marginal.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

open MeasureTheory in
/-- **Decomposition**, under the lazy random-oracle runtime started from an arbitrary initial
cache `c` (`romRuntime core c`): this covers the random-oracle model (`c = ∅`) and every fixed
instantiation of the hash functions (`c = fullCache core f`, see `Scheme/Runtime.lean`). -/
theorem forgeAdvantage_le_sum [Nonempty Pf]
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (c : (hashSpec core).QueryCache)
    (q : QueryBudgetSW) (hq : adv.WithinBudgetSW arg q) :
    WSSHS.forgeAdvantage (romRuntime core c) adv ≤
      arg.soundAdvantage (grindLang core) (romRuntime core c) (soundnessAdvSW core arg adv) +
      (prfMsg core).prfAdvantage (prfReductionSW core arg adv c) +
      (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      ITSRGRCS.advantage (romRuntime core c) (itsrsReductionSW core arg adv) +
      ForsHt.advantage core (romRuntime core c) (forsHtReductionSW core arg adv) := by
  refine (soundnessHop core arg adv c).trans ?_
  unfold PRFScheme.prfAdvantage
  rw [itsrs_advantage_eq, jointD_eq_jointW, fh_advantage_eq, ← prfReal_eq_forgeAdvantageHyb]
  have h1 := Measure.apply_true_le_add_boolDist
    𝒟[(prfMsg core).prfRealExperiment (prfReductionSW core arg adv c)]
    𝒟[PRFScheme.prfIdealExperiment (prfReductionSW core arg adv c)]
  have h2 := (prfIdeal_eq_jointForge core arg adv c).trans_le
    ((seedSwitch core arg adv c q hq).trans (add_le_add (jointForge_le core arg adv c) le_rfl))
  refine (add_le_add le_rfl (h1.trans (add_le_add h2 le_rfl))).trans ?_
  exact le_of_eq (by ac_rfl)

end SphincsG.SW.Proof
