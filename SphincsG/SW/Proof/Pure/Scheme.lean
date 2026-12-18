import SphincsG.SW.Scheme.SphincsGSW
import SphincsG.SW.Proof.Pure.Argument

/-!
# The pure-gate scheme (internal to the proof)

The intermediate scheme of the security proof (`Proof/PLAN.md` §13): the software-assisted
protocol of `Scheme/SphincsGSW.lean` in the scheme's world `romSpec core`, without the argument's
oracle, where the second hardware move is gated by a *pure* predicate on the statement and the
submitted value (`PureArg`, `Proof/Pure/Argument.lean`). The decomposition is proved for this
scheme for an arbitrary pure gate (`Proof/Pure/`), and applied to the gate that reads a verdict
bit (`Proof/Internalize/`). Nothing here is part of the statement of the main theorem.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

section algorithms

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
  [HasQuery (publicHashSpec core) m] [HasQuery (grindSpec core) m]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y]
  {Pf : Type}

/-- `SWSign₀(sst, m, W)`: grind, and send the first hitting counter with a proof. -/
def swSign₀Pure (arg : PureArg m (GrindStatement gp core) Pf) (sst : SwState gp core)
    (msg : List Byte) (W : core.W) : m (Option ((ℕ × Pf) × Session gp core)) := do
  let hit ← grind core sst.pk (insts sst.prep) msg W
  match hit with
  | none => return none
  | some (ctr, i, _, _) =>
      let π ← arg.prove ⟨W, msg, sst.pk, (insts sst.prep), ctr⟩
      return some ((ctr, π), ⟨sst, msg, W, i⟩)

/-- `HWSign₁(sk, hst, (ctr, π))` with hit location `locate`: on a pending session, a counter
below `L` and an accepted proof, locate the hit (`⊥` if none), sign with FORS, refill the slot,
close the session and predict the signature. Every failure returns `⊥` and leaves the session
pending. -/
def hwSign₁WithPure (locate : GrindStatement gp core → m (Option (Hit gp core)))
    (arg : PureArg m (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
    (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    m (Option (Msg₃ gp core × (List Byte × SignatureCore gp.params.toParams core) ×
      HwStateSW gp core)) := do
  match hst.pending with
  | none => return none
  | some (msg, W) =>
      let (ctr, π) := p₂
      if ctr < gp.params.L then
        let pk := SecretKeyCore.pk core sk
        if arg.verify ⟨W, msg, pk, (insts hst.prep), ctr⟩ π then
          match ← locate ⟨W, msg, pk, (insts hst.prep), ctr⟩ with
          | none => return none
          | some (i, R, digest) =>
              let parts := splitDigest gp.params.toParams digest
              -- sample the replacement instance for the consumed slot
              let I' ← $ᵗ ForsInstance gp.params.toParams
              -- sign the digest with the selected FORS instance
              let forsSig ← forsSign core sk parts.forsInstance parts.md
              let σ : SignatureCore gp.params.toParams core := ⟨R, forsSig, hst.prep[i].htSig⟩
              -- refill the consumed slot and close the session
              let fresh ← prepare core sk I'
              return some (⟨R, forsSig, hst.prep[i].htSig, fresh⟩, (msg, σ),
                ⟨hst.prep.set i fresh, none⟩)
        else return none
      else return none

/-- `HWSign₁` of the scheme: the verifier accepts, then the hit is recomputed at the submitted
counter. -/
def hwSign₁Pure (arg : PureArg m (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
    (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    m (Option (Msg₃ gp core × (List Byte × SignatureCore gp.params.toParams core) ×
      HwStateSW gp core)) :=
  hwSign₁WithPure core (locateAt core) arg sk hst p₂

/-- `HWSign₁` of the security proof's hybrid: the verifier accepts, then the hardware grinds
locally and signs the actual first hit, ignoring the submitted counter. It differs from
`hwSign₁Pure` only when the verifier accepted a false statement. -/
def hwSign₁HybridPure (arg : PureArg m (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
    (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    m (Option (Msg₃ gp core × (List Byte × SignatureCore gp.params.toParams core) ×
      HwStateSW gp core)) :=
  hwSign₁WithPure core (locateFirst core) arg sk hst p₂

/-- **The SPHINCS-G software-assisted scheme**, for an argument system `arg` of the language of
first hits. -/
def schemePure [DecidableEq core.Y] (arg : PureArg m (GrindStatement gp core) Pf) :
    WSSHS m (List Byte) (PublicKeyCore core) (SecretKeyCore core)
      (SignatureCore gp.params.toParams core) (HwStateSW gp core) (HwState gp core)
      (SwState gp core) (Session gp core) core.W (ℕ × Pf) (Msg₃ gp core) where
  keygen := keygen core
  hwBoot := hwBoot core
  swBoot := swBoot core
  hwSign₀ := hwSign₀ core
  swSign₀ := swSign₀Pure core arg
  hwSign₁ := hwSign₁Pure core arg
  swSign₁ := swSign₁ core
  verify := verify core

omit [HasQuery (grindSpec core) m] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] in
/-- The pure-verifier second move is the gate followed by `hwFinish`. -/
theorem hwSign₁WithPure_eq_hwFinish (locate : GrindStatement gp core → m (Option (Hit gp core)))
    (arg : PureArg m (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
    (hst : HwStateSW gp core) (ctr : ℕ) (π : Pf) :
    hwSign₁WithPure core locate arg sk hst (ctr, π) =
      match hst.pending with
      | none => pure none
      | some (msg, W) =>
          if ctr < gp.params.L then
            if arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π then
              hwFinish core locate sk hst msg ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩
            else pure none
          else pure none := by
  rfl

end algorithms

end SphincsG.SW
