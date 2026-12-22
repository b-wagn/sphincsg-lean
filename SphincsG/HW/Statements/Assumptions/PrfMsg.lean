import SphincsG.HW.Scheme.SlhDsa
import VCVio.CryptoFoundations.PRF

/-!
# Assumption: `PRF_msg` is a pseudorandom function

SPHINCS-G derives the grind seed as `W := PRF_msg(SK.prf, opt, m)` with a fresh `opt`. The
security bound assumes `PRF_msg` is a PRF with key `SK.prf` and input `(opt, m)`.

## Where the PRF game lives

This file only packages `PRF_msg` as a `PRFScheme`. The game and the advantage are VCVio's, in
`VCVio/CryptoFoundations/PRF.lean`:

* `PRFScheme K D R` — a key sampler `keygen : ProbComp K` and an evaluation `eval : K → D → R`;
* `PRFAdversary D R := OracleComp (unifSpec + (D →ₒ R)) Bool` — a distinguisher with uniform
  sampling and one function oracle (and *no* other oracles; a reduction from a random-oracle
  game must simulate the random oracles itself);
* `prfRealExperiment prf A` — sample `k ← prf.keygen`, answer the function oracle by `prf.eval k`;
* `prfIdealExperiment A` — answer the function oracle by a lazily sampled random function;
* `prfAdvantage prf A := 𝒟[real].boolDist 𝒟[ideal]`, the distinguishing distance of the two
  output-bit distributions, i.e. `|Pr[A^{PRF_k} = 1] − Pr[A^{random function} = 1]|`.

For `prfMsg core` below, `K = SK.prf`, `D = Opt × List Byte` (the pair `(opt, m)`), `R = 𝒲`, and the
key is sampled uniformly, exactly as in `SphincsG.keygen`.

This is the same assumption SPHINCS+ makes on `PRF_msg`. The PRF `PRF(SK.seed, ·)` for the
WOTS+/FORS secret values is *not* a separate assumption here: it is absorbed into the core
coverage assumption (`SphincsG.Statements.Assumptions.ForsHtCoverage`).
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- `PRF_msg(sk.prf, opt, m)` as a PRF with key `sk.prf` and input `(opt, m)`. -/
def prfMsg [SampleableType core.SkPrf] :
    PRFScheme core.SkPrf (core.Opt × List Byte) core.W where
  keygen := $ᵗ core.SkPrf
  eval k x := core.prfW k x.1 x.2

end SphincsG
