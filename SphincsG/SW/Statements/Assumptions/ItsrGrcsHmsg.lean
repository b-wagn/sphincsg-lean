import SphincsG.HW.Proof.ITSR.Instantiation
import SphincsG.SW.Statements.Assumptions.ItsrGrcs

/-!
# ITSR-GRCS instantiated with `H_msg` and `H^grind`

The ITSR-GRCS game of `SphincsG.SW.Statements.Assumptions.ItsrGrcs` on the SPHINCS-G problem `hmsgProblem` of
the hardware-only development (message hash `H_msg`, uniform grind seeds in `𝒲`, counter hash
`H^grind`, FIPS 205 digest split), together with the hash-query bounds of an adversary. The
problem is shared with ITSR-GRC, so the two games differ only in their oracles.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW.ITSR

open SphincsG SphincsG.Proof.ITSR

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

end SphincsG.SW.ITSR

namespace SphincsG.SW

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- The game oracles of the instantiated ITSR-GRCS game (`Reset`, `Start`, `Finish`). -/
abbrev itsrsOracleSpec :=
  ITSRGRCS.oracleSpec core.W core.Y (HmsgInput core) (Bytes gp.params.toParams.m)
    (ForsInstance gp.params.toParams) gp.params.B

/-- The world of the ITSR-GRCS adversary: the scheme's oracles plus `Reset`, `Start`, `Finish`. -/
abbrev itsrsWorldSpec := romSpec core + itsrsOracleSpec core

end SphincsG.SW
