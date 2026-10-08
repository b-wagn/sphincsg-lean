import SphincsG.Scheme.Params
import HashSig.SLHDSA.Primitives
import VCVio

/-!
# The grind seed

SPHINCS-G uses SLH-DSA's primitives (`SLHDSA.CorePrimitives`: carrier types, address encoding,
the secret-value PRF) together with one new ingredient: a *grind seed* `W ∈ 𝒲` derived by a
PRF `prfW(SK.prf, Opt, m)`. The seed space is independent of the node type `Y` (in particular it
can be larger than the randomizer space `{0,1}^{8n}`, which is fixed by the SLH-DSA signature
format), so it is a separate type, supplied by the class `GrindSeed core`. `core.W` and
`core.prfW` denote its data.
-/

open SLHDSA

namespace SphincsG

/-- The grind-seed data attached to an SLH-DSA core: the seed space `𝒲` and the seed PRF. -/
class GrindSeed {p : SLHDSA.Params} (core : CorePrimitives p) where
  /-- The grind-seed space `𝒲`. -/
  W : Type
  /-- `PRF_W(SK.prf, Opt, m)`: derive the grind seed. -/
  prfW : core.SkPrf → core.Y → List Byte → W
  [sampW : SampleableType W]
  [decW : DecidableEq W]

end SphincsG

namespace SLHDSA.CorePrimitives

/-- The grind-seed space of a core. -/
abbrev W {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] : Type :=
  SphincsG.GrindSeed.W core

/-- The seed PRF of a core. -/
abbrev prfW {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    core.SkPrf → core.Y → List Byte → core.W :=
  SphincsG.GrindSeed.prfW

instance {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    SampleableType core.W := SphincsG.GrindSeed.sampW

instance {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    DecidableEq core.W := SphincsG.GrindSeed.decW

end SLHDSA.CorePrimitives
