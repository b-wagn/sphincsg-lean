import SphincsG.HW.Scheme.SlhDsa
import VCVio

/-!
# Coverage unforgeability of FORS + hypertree (SLH-DSA below `H_msg`)

This file isolates the part of the SPHINCS-G analysis that is *identical* to the standard
SPHINCS+ analysis: everything below `H_msg`.

Both SLH-DSA and SPHINCS-G signatures verify by (1) computing
`(md, I) := H_msg(R, pk, m)` and (2) checking that the FORS signature on `md` at instance `I`
together with the hypertree signature authenticate `pk.root`. Step (2) is the FORS-HT part. In the
SPHINCS+ proof, once the ITSR hop has excluded forgeries whose FORS leaves are all covered by
previous signatures, what remains is a forgery against FORS-HT with at least one uncovered leaf.
The corresponding game is defined here.

## The game

The adversary receives `pk` and two oracles:

* `HtSign(I)` returns the hypertree signature on the FORS public key of instance `I`
  (message-independent; this is what `Boot` pre-computes; `SphincsG.htSign`);
* `ForsSign(I, md)` returns the FORS signature on digest `md` at instance `I`, revealing the
  `k` selected FORS leaves of `I` (`SphincsG.forsSign`).

Verification is `SphincsG.forsHtVerify`, SLH-DSA verification without the `H_msg` step. All three
come from `SphincsG.Scheme.SlhDsa`, the SLH-DSA building block of the scheme.

It outputs `(I*, md*, σ_F*, σ_HT*)` and wins if FORS-HT verification accepts and either

* `Uncovered`: some FORS leaf selected by `(I*, md*)` was never revealed by a `ForsSign` query on
  `I*` (the post-ITSR case of the SPHINCS+ proof), or
* `Mismatch`: the exact target was queried and answered differently, i.e. `(I*, md*)` was
  `ForsSign`-queried with an answer `≠ σ_F*`, or `I*` was `HtSign`-queried with an answer
  `≠ σ_HT*` (a second valid signature; second-preimage/collision events, SM-TCR, in the SPHINCS+
  analysis). This is the case a pair-freshness forgery on a signed `(m, R)` reduces to.

Letting the adversary choose `I` and `md` directly (rather than through `H_msg`) only strengthens
the adversary; this is the shape of the FORS/hypertree games in the SPHINCS+ analysis of
Hülsing–Kudinov and Barbosa et al.

## Status

This is an *assumption* of the main theorem: its advantage is one summand of the final bound and
never disappears. Bounding it (by SM-TCR, SM-DSPR/PRE of the tweakable hash, and the PRF for the
WOTS+/FORS secret values) is the SPHINCS+ analysis and is *not* part of this development; VCVio's
`HashSig.SLHDSA.Security` lane is the natural home for it.
The game is generic over the ambient specification `spec` so that a reduction from SPHINCS-G can
forward every ambient query (including the grind oracle) unchanged.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.ForsHt

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
variable {ι : Type} {spec : OracleSpec ι}

/-- The `HtSign` oracle. -/
abbrev htSignSpec : OracleSpec (ForsInstance gp.params.toParams) :=
  ForsInstance gp.params.toParams →ₒ GeneralHypertree.Signature gp.slh core

/-- The `ForsSign` oracle. -/
abbrev forsSignSpec : OracleSpec (ForsInstance gp.params.toParams × Digest gp) :=
  (ForsInstance gp.params.toParams × Digest gp) →ₒ ForsSigCore gp.params.toParams core

/-- Both FORS-HT oracles. -/
abbrev oracleSpec := htSignSpec core + forsSignSpec core

/-- A FORS-HT adversary: given `pk`, interacts with the ambient and FORS-HT oracles and outputs
`(I*, md*, σ_F*, σ_HT*)`. -/
structure Adversary (core : CorePrimitives gp.params.toParams) [GrindSeed core] (spec : OracleSpec ι) where
  /-- The adversary's program. -/
  main (pk : PublicKeyCore core) :
    OracleComp (spec + oracleSpec core)
      (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core ×
        GeneralHypertree.Signature gp.slh core)

/-- The leaf of FORS tree `j` selected by digest `md`. -/
def leafOf (md : Digest gp) (j : Fin gp.params.toParams.k) : ℕ :=
  forsIdx gp.params.toParams md.toList j.val

/-- `(I, md)` has an uncovered leaf: some FORS tree `j` whose leaf selected by `md` was not
selected by any `ForsSign` query `(I, md')` on the same instance `I`. -/
def Uncovered (log : List (ForsInstance gp.params.toParams × Digest gp))
    (I : ForsInstance gp.params.toParams) (md : Digest gp) : Prop :=
  ∃ j : Fin gp.params.toParams.k, ∀ q ∈ log, q.1 = I → leafOf q.2 j ≠ leafOf md j

instance (log : List (ForsInstance gp.params.toParams × Digest gp))
    (I : ForsInstance gp.params.toParams) (md : Digest gp) : Decidable (Uncovered log I md) := by
  unfold Uncovered; infer_instance

/-! ### The game -/

/-- The log of answered `HtSign` and `ForsSign` queries with their responses. -/
abbrev Log (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  List (ForsInstance gp.params.toParams × GeneralHypertree.Signature gp.slh core) ×
    List (ForsInstance gp.params.toParams × Digest gp × ForsSigCore gp.params.toParams core)

/-- The FORS-HT oracles, logging queries and answers. -/
def oracles [HasQuery (publicHashSpec core) (OracleComp spec)] (sk : SecretKeyCore core) :
    QueryImpl (oracleSpec core) (StateT (Log gp core) (OracleComp spec))
  | .inl I => do
      let σ ← monadLift (htSign core sk I : OracleComp spec _)
      modify fun log => (log.1 ++ [(I, σ)], log.2)
      return σ
  | .inr (I, md) => do
      let σ ← monadLift (forsSign core sk I md : OracleComp spec _)
      modify fun log => (log.1, log.2 ++ [(I, md, σ)])
      return σ

/-- A second valid answer for a queried target: `(I, md)` was `ForsSign`-queried with a different
answer, or `I` was `HtSign`-queried with a different answer. -/
def Mismatch [DecidableEq core.Y] (log : Log gp core) (I : ForsInstance gp.params.toParams)
    (md : Digest gp) (σF : ForsSigCore gp.params.toParams core)
    (σHT : GeneralHypertree.Signature gp.slh core) : Prop :=
  (∃ q ∈ log.2, q.1 = I ∧ q.2.1 = md ∧ q.2.2 ≠ σF) ∨ (∃ q ∈ log.1, q.1 = I ∧ q.2 ≠ σHT)

instance [DecidableEq core.Y] (log : Log gp core) (I : ForsInstance gp.params.toParams)
    (md : Digest gp) (σF : ForsSigCore gp.params.toParams core)
    (σHT : GeneralHypertree.Signature gp.slh core) : Decidable (Mismatch core log I md σF σHT) := by
  unfold Mismatch; infer_instance

section experiment

variable [MonadLiftT ProbComp (OracleComp spec)] [HasQuery (publicHashSpec core) (OracleComp spec)]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [DecidableEq core.Y]

/-- The coverage-unforgeability experiment: win by an uncovered forgery or by a second valid
signature for a queried target. -/
def experiment (adv : Adversary core spec) : OracleComp spec Bool := do
  let (pk, sk) ← SphincsG.keygen core (m := OracleComp spec)
  let ((I, md, σF, σHT), log) ←
    (simulateQ (spec.passthrough + oracles (spec := spec) core sk) (adv.main pk)).run ([], [])
  let verified ← forsHtVerify core pk I md σF σHT
  return (decide (Uncovered (log.2.map fun q => (q.1, q.2.1)) I md) ||
    decide (Mismatch core log I md σF σHT)) && verified

/-- The coverage-unforgeability advantage under `runtime`. -/
noncomputable def advantage (runtime : ProbCompRuntime (OracleComp spec))
    (adv : Adversary core spec) : ℝ≥0∞ :=
  runtime.evalDist (experiment core adv) {true}

end experiment

variable {core} in
/-- Structural query bounds: at most `qHT` hypertree and `qF` FORS signing queries. -/
def Adversary.QueryBound (adv : Adversary core spec) (qHT qF : ℕ) : Prop :=
  ∀ pk,
    (adv.main pk).IsQueryBoundP (· matches .inr (.inl _)) qHT ∧
    (adv.main pk).IsQueryBoundP (· matches .inr (.inr _)) qF

end SphincsG.ForsHt
