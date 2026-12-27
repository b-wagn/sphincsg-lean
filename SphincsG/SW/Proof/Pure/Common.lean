import SphincsG.SW.Proof.Pure.Games
import SphincsG.HW.Proof.Common

/-!
# Small facts shared by the software-assisted simulation proofs

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

The generic facts `verify_eq` and `simulateQ_add_embed` are reused verbatim from the hardware-only
`SphincsG.HW.Proof.Common` (they mention neither the joint state nor the scheme's second move). This
file adds the analogues of `projHt`/`jBootFold_run` for the software-assisted joint state
`JStateSW`, whose `Boot` pre-signs the fresh instance list exactly as the hardware-only joint game
does, writing only the `HtSign` log.
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- Everything in the joint state except the `HtSign` log. -/
def projHtSW (s : JStateSW gp core) :
    HwStateSW gp core × List (List Byte × SignatureCore gp.params.toParams core) × SeedTable core ×
      ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m) ×
      List (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core) :=
  (s.hst, s.Q, s.f, s.Qi, s.fs)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The pre-signing fold of `jImplWithSW`'s `Boot` only writes the `HtSign` log. -/
theorem jBootFoldSW_run (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) (s : JStateSW gp core) :
    Prod.map id (projHtSW core) <$>
      (Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ : StateT (JStateSW gp core) (OracleComp (romSpec core)) _)).run s =
      (fun σs => (σs, projHtSW core s)) <$> Vector.ofFnM fun i => htSign core sk Is[i] := by
  refine (Vector.ofFnM_run_map_eq_of_map_eq (projHtSW core)
    (fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ : StateT (JStateSW gp core) (OracleComp (romSpec core)) _))
    (fun i => (StateT.lift (htSign core sk Is[i]) :
      StateT _ (OracleComp (romSpec core)) (GeneralHypertree.Signature gp.slh core)))
    (fun i s => ?_) s).trans ?_
  · simp [StateT.run_bind, StateT.run_lift, StateT.run_modify, projHtSW]
  · exact ofFnM_lift_run _ _

end SphincsG.SW.Proof
