import SphincsG.Core.Oracles
import SphincsG.ITSR.ITSRGRC.Definition
import SphincsG.ITSR.ITSRGRCS.Definition

/-!
# ITSR-GRC instantiated with `H_msg` and `H^grind`

This is the entry point of the *novel* part of the proof. It instantiates the generic game of
`ITSRGRC/Definition.lean` with SLH-DSA's message hash and SPHINCS-G's grind oracle
(`hmsgProblem`), and defines the hash-query bounds of an ITSR adversary (`HmsgQueryBound`,
`GrindQueryBound`). The random-oracle bound on the advantage is `ITSRGRC.romBound` (`ITSRGRC/Bound.lean`).
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.ITSR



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

namespace ITSRGRC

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

/-! The random-oracle bound on the ITSR-GRC advantage is `ITSRGRC.romBound` (`ITSRGRC/Bound.lean`),
proved in `ITSRGRC/Proof/`. -/

end ITSRGRC

end SphincsG.ITSR


/-!
# ITSR-GRCS instantiated with `H_msg` and `H^grind`

The ITSR-GRCS game of `ITSRGRCS/Definition.lean` on the SPHINCS-G problem `hmsgProblem` of
the hardware-only development (message hash `H_msg`, uniform grind seeds in `𝒲`, counter hash
`H^grind`, FIPS 205 digest split), together with the hash-query bounds of an adversary. The
problem is shared with ITSR-GRC, so the two games differ only in their oracles.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.ITSR.ITSRGRCS

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

section bounds

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

variable {core} in
/-- Hash-query bound on an ITSR-GRCS adversary in the SPHINCS-G random-oracle world: at most `qH`
queries to `H_msg`. -/
def HmsgQueryBound
    (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L) (qH : ℕ) : Prop :=
  ∀ Prep₀, (adv.main Prep₀).IsQueryBoundP (IsHmsgQuery core) qH

variable {core} in
/-- Hash-query bound on an ITSR-GRCS adversary: at most `qG` queries to `H^grind`. -/
def GrindQueryBound
    (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L) (qG : ℕ) : Prop :=
  ∀ Prep₀, (adv.main Prep₀).IsQueryBoundP (IsGrindQuery core) qG

end bounds

end SphincsG.ITSR.ITSRGRCS

namespace SphincsG.ITSR

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- The game oracles of the instantiated ITSR-GRCS game (`Reset`, `Start`, `Finish`). -/
abbrev itsrsOracleSpec :=
  ITSRGRCS.oracleSpec core.W core.Y (HmsgInput core) (Bytes gp.params.toParams.m)
    (ForsInstance gp.params.toParams) gp.params.B

/-- The world of the ITSR-GRCS adversary: the scheme's oracles plus `Reset`, `Start`, `Finish`. -/
abbrev itsrsWorldSpec := romSpec core + itsrsOracleSpec core

end SphincsG.ITSR



namespace SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- The cache index of the query `H_msg(R, pk.seed, pk.root, m)`. -/
abbrev hmsgIdx (R : core.Y) (M : HmsgInput core) : (hashSpec core).Domain :=
  .inl (.hmsg R M.1 M.2.1 M.2.2)

/-- `H_msg` as a primitive query of the scheme's world. -/
theorem hmsg_eq (R : core.Y) (s : core.PkSeed) (t : core.Y) (msg : List Byte) :
    (PublicHash.hmsg core R s t msg : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (hmsgIdx core R (s, t, msg)))) := rfl

end SphincsG.ITSR
