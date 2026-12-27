import SphincsG.SW.Proof.Pure.Decomposition
import SphincsG.SW.Proof.Pure.QueryBounds.Reductions

/-!
# The decomposition for the pure-gate scheme (internal to the proof)

`decompositionPure core arg c`: for the pure-gate scheme `schemePure core arg`
(`Proof/Pure/Scheme.lean`) with an arbitrary pure gate `arg`, under the lazy random oracle for
the scheme's hash functions started from an arbitrary initial cache `c`,

  Adv^forge(A) ≤ Adv^sound(S A) + Adv^PRF_msg(B₁ A) + C(q_S, 2)/|𝒪| + Adv^ITSR-GRCS(B₂ A)
                 + Adv^ForsHt(B₃ A)

with the query bounds of the pure-gate reductions. It is the core of the proof of the main
theorem (`Proof/Main.lean`), which applies it to the verdict gate and the internalized forger
(`Proof/Internalize/`). It is not itself a statement about the scheme: its soundness term is the
soundness of the pure gate, which the main theorem replaces by the soundness of the argument
system in the random-oracle model of its own oracle.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- **The decomposition holds from every initial cache** of the lazy random oracle: the
decomposition inequality (`forgeAdvantagePure_le_sum`) together with the reductions' query bounds
(`Proof/QueryBounds/Reductions.lean`). -/
theorem decompositionPure [Nonempty Pf]
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (c : (hashSpec core).QueryCache) : DecompositionPure core arg c := fun adv q hq =>
  ⟨forgeAdvantagePure_le_sum core arg adv c q hq,
    soundnessAdvPure_hmsgQueryBound core arg adv q hq,
    soundnessAdvPure_grindQueryBound core arg adv q hq,
    (isQueryBoundP_congr_pred fun t => by rcases t with _ | _ <;> simp [IsPrfFnQuerySW]).1
      (prfReductionPure_queryBound core arg adv c q hq),
    itsrsReductionPure_queryBound core arg adv q hq,
    itsrsReductionPure_hmsgQueryBound core arg adv q hq,
    itsrsReductionPure_grindQueryBound core arg adv q hq,
    forsHtReductionPure_queryBound core arg adv q hq,
    forsHtReductionPure_thashQueryBound core arg adv q hq⟩

end SphincsG.SW.Proof
