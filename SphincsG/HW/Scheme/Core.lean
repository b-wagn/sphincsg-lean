import SphincsG.HW.Scheme.Params
import HashSig.SLHDSA.Primitives
import VCVio

/-!
# The grind seed

SPHINCS-G uses SLH-DSA's primitives (`SLHDSA.CorePrimitives`: carrier types, address encoding,
the secret-value PRF) together with one new ingredient: a *grind seed* `W ∈ 𝒲` derived by a
PRF `prfW(SK.prf, Opt, m)` from a fresh nonce `Opt ∈ 𝒪`. The seed space and the nonce space are
independent of the node type `Y` (in particular they can be larger than the randomizer space
`{0,1}^{8n}`, which is fixed by the SLH-DSA signature format; the nonce never leaves the signer
and only enters the PRF), so they are separate types, supplied by the class `GrindSeed core`.
`core.W`, `core.Opt` and `core.prfW` denote its data.
-/

open SLHDSA

namespace SphincsG

/-- The grind-seed data attached to an SLH-DSA core: the seed space `𝒲`, the nonce space `𝒪`
and the seed PRF. -/
class GrindSeed {p : SLHDSA.Params} (core : CorePrimitives p) where
  /-- The grind-seed space `𝒲`. -/
  W : Type
  /-- The nonce space `𝒪` of the signer's per-signature randomness `Opt`. -/
  Opt : Type
  /-- `PRF_W(SK.prf, Opt, m)`: derive the grind seed. -/
  prfW : core.SkPrf → Opt → List Byte → W
  [sampW : SampleableType W]
  [decW : DecidableEq W]
  [sampOpt : SampleableType Opt]
  [decOpt : DecidableEq Opt]

end SphincsG

namespace SLHDSA.CorePrimitives

/-- The grind-seed space of a core. -/
abbrev W {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] : Type :=
  SphincsG.GrindSeed.W core

/-- The nonce space of a core. -/
abbrev Opt {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] : Type :=
  SphincsG.GrindSeed.Opt core

/-- The seed PRF of a core. -/
abbrev prfW {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    core.SkPrf → core.Opt → List Byte → core.W :=
  SphincsG.GrindSeed.prfW

instance {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    SampleableType core.W := SphincsG.GrindSeed.sampW

instance {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    DecidableEq core.W := SphincsG.GrindSeed.decW

instance {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    SampleableType core.Opt := SphincsG.GrindSeed.sampOpt

instance {p : Params} (core : CorePrimitives p) [SphincsG.GrindSeed core] :
    DecidableEq core.Opt := SphincsG.GrindSeed.decOpt

end SLHDSA.CorePrimitives
