import SphincsG.HW.Proof.Games

/-!
# Small facts shared by the simulation proofs
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR

namespace SphincsG.HW.Proof

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- Looking up an instance in the projected prepared list is looking it up in the hardware
state. -/
theorem findSlot_map_inst [DecidableEq core.Y] (hst : HwState gp core)
    (I : ForsInstance gp.params.toParams) :
    ITSRGRC.Prepared.findSlot gp.params.B (hst.map Prepared.inst) I = hst.findSlot I := rfl

omit [GrindSeed core] in
/-- SLH-DSA verification is the `H_msg` query followed by FORS-HT verification. -/
theorem verify_eq [DecidableEq core.Y] {m : Type → Type} [Monad m]
    [HasQuery (publicHashSpec core) m] (pk : PublicKeyCore core) (msg : List Byte)
    (σ : SignatureCore gp.params.toParams core) :
    (verify core pk msg σ : m Bool) = (do
      let digest ← PublicHash.hmsg core σ.randomness pk.pkSeed pk.pkRoot msg
      let parts := splitDigest gp.params.toParams digest
      forsHtVerify core pk parts.forsInstance parts.md σ.fors σ.hypertree) := by
  rfl

/-- Simulating an embedded scheme-world program with a sum handler uses only the left summand. -/
theorem simulateQ_add_embed {κ : Type} {X : OracleSpec κ} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl₁ : QueryImpl (romSpec core) m) (impl₂ : QueryImpl X m) {α : Type}
    (x : OracleComp (romSpec core) α) :
    simulateQ (impl₁ + impl₂) (embed core X x) = simulateQ impl₁ x := by
  unfold embed
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  simp [QueryImpl.compose]

section jointHelpers

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- Everything in the joint state except the `HtSign` log. -/
def projHt (s : JState gp core) :
    HwState gp core × List (List Byte × SignatureCore gp.params.toParams core) × SeedTable core ×
      ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m) ×
      List (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core) :=
  (s.hst, s.Q, s.f, s.Qi, s.fs)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The pre-signing fold of `jImpl`'s `Boot` only writes the `HtSign` log. -/
theorem jBootFold_run (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) (s : JState gp core) :
    Prod.map id (projHt core) <$>
      (Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ : StateT (JState gp core) (OracleComp (romSpec core)) _)).run s =
      (fun σs => (σs, projHt core s)) <$> Vector.ofFnM fun i => htSign core sk Is[i] := by
  refine (Vector.ofFnM_run_map_eq_of_map_eq (projHt core)
    (fun i => (do
        let σ ← StateT.lift (htSign core sk Is[i])
        modify fun s => { s with ht := s.ht ++ [(Is[i], σ)] }
        pure σ : StateT (JState gp core) (OracleComp (romSpec core)) _))
    (fun i => (StateT.lift (htSign core sk Is[i]) :
      StateT _ (OracleComp (romSpec core)) (GeneralHypertree.Signature gp.slh core)))
    (fun i s => ?_) s).trans ?_
  · simp [StateT.run_bind, StateT.run_lift, StateT.run_modify, projHt]
  · exact ofFnM_lift_run _ _

end jointHelpers

end SphincsG.HW.Proof
