import SphincsG.HW.Statements.Security
import SphincsG.HW.Proof.ITSR.GrindResetCounter

/-!
# ITSR-GRC instantiated with `H_msg` and `H^grind`

This is the entry point of the *novel* part of the proof. It instantiates the generic game of
`Proof/ITSR/GrindResetCounter.lean` with SLH-DSA's message hash and SPHINCS-G's grind oracle
(`hmsgProblem`), and defines the hash-query bounds of an ITSR adversary (`HmsgQueryBound`,
`GrindQueryBound`). The random-oracle bound on the advantage is `SphincsG.Proof.ITSR.RomBound`.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.Proof.ITSR

open SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### Instantiation -/

/-- The message input of `H_msg`: public seed, public root, and the message. -/
abbrev HmsgInput := core.PkSeed × core.Y × List Byte

/-- A FORS leaf coordinate: the tree number and the leaf within that tree. -/
abbrev LeafCoord (gp : ValidatedParams) := Fin gp.params.toParams.k × ℕ

/-- The FORS leaves selected by an `H_msg` digest, as `(tree, leaf)` pairs. -/
def digestLeaves (digest : Bytes gp.params.toParams.m) : List (LeafCoord gp) :=
  (List.finRange gp.params.toParams.k).map fun j =>
    (j, forsIdx gp.params.toParams (splitDigest gp.params.toParams digest).md.toList j.val)

/-- The ITSR-GRC problem of SPHINCS-G: the hash is `H_msg`, the grind seeds are uniform in `𝒲`,
the counter hash is `H^grind`, and the projections are the FIPS 205 digest split. -/
def hmsgProblem [SampleableType core.Y] :
    ITSRGRC.Problem (OracleComp (romSpec core)) core.W core.Y (HmsgInput core)
      (Bytes gp.params.toParams.m) (ForsInstance gp.params.toParams) (LeafCoord gp) where
  hash R M := PublicHash.hmsg core R M.1 M.2.1 M.2.2
  inst y := (splitDigest gp.params.toParams y).forsInstance
  leaves := digestLeaves
  sampleSeed := $ᵗ core.W
  grind := hgrind core

/-! ### Projections of the instantiated problem -/

section projections

variable {core} [SampleableType core.Y]

@[simp] lemma hmsgProblem_hash (R : core.Y) (M : HmsgInput core) :
    (hmsgProblem core).hash R M = PublicHash.hmsg core R M.1 M.2.1 M.2.2 := rfl

@[simp] lemma hmsgProblem_inst (y : Bytes gp.params.toParams.m) :
    (hmsgProblem core).inst y = (splitDigest gp.params.toParams y).forsInstance := rfl

@[simp] lemma hmsgProblem_leaves (y : Bytes gp.params.toParams.m) :
    (hmsgProblem core).leaves y = digestLeaves y := rfl

@[simp] lemma hmsgProblem_grind (W : core.W) (ctr : ℕ) :
    (hmsgProblem core).grind W ctr = hgrind core W ctr := rfl

@[simp] lemma hmsgProblem_sampleSeed : (hmsgProblem core).sampleSeed = $ᵗ core.W := rfl

end projections

section bounds

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

variable {core} in
/-- Hash-query bound on an ITSR adversary in the SPHINCS-G random-oracle world: at most `qH`
queries to `H_msg`. -/
def HmsgQueryBound
    (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L) (qH : ℕ) :
    Prop :=
  ∀ Prep₀, (adv.main Prep₀).IsQueryBoundP (IsHmsgQuery core) qH

variable {core} in
/-- Hash-query bound on an ITSR adversary: at most `qG` queries to `H^grind`. -/
def GrindQueryBound
    (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L) (qG : ℕ) :
    Prop :=
  ∀ Prep₀, (adv.main Prep₀).IsQueryBoundP (IsGrindQuery core) qG

/-! The random-oracle bound on the ITSR-GRC advantage is stated and proved in
`SphincsG.Proof.ITSR.RomBound`. -/

end bounds

end SphincsG.Proof.ITSR
