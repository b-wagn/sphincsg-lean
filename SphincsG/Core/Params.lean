import HashSig.SLHDSA.Params

/-!
# SPHINCS-G parameters

SPHINCS-G reuses the SLH-DSA (SPHINCS+) parameters `n, h, d, h', a, k, lg w` unchanged and adds
two parameters of its own:

* `B`, the number of FORS instances the hardware prepares at boot (the size of the prepared
  list), and
* `L`, the grind bound: the maximal number of candidate randomizers tried per signature.

Everything downstream is stated for an arbitrary `Params`, so a concrete parameter set is a
single instantiation of the final bound.
-/

namespace SphincsG

/-- SPHINCS-G parameters: the SLH-DSA parameters together with the prepared-list size `B` and
the grind bound `L`. -/
structure Params extends SLHDSA.Params where
  /-- Number of prepared FORS instances held in the hardware state. -/
  B : ℕ
  /-- Grind bound: maximal number of candidate randomizers per signing attempt. -/
  L : ℕ
deriving Repr, DecidableEq

namespace Params

/-- Well-formedness: the underlying SLH-DSA parameters are valid. `B` and `L` are unconstrained
(`B = 0` or `L = 0` give a scheme whose signing always fails, which is harmless). -/
abbrev Valid (gp : Params) : Prop := gp.toParams.Valid

end Params

/-- SPHINCS-G parameters together with a validity proof. -/
structure ValidatedParams where
  /-- The raw parameters. -/
  params : Params
  /-- Validity of the SLH-DSA part. -/
  valid : params.Valid

namespace ValidatedParams

/-- The underlying validated SLH-DSA parameters, as consumed by the generic SLH-DSA
algorithms. -/
abbrev slh (gp : ValidatedParams) : SLHDSA.ValidatedParams := ⟨gp.params.toParams, gp.valid⟩

@[simp] lemma slh_params (gp : ValidatedParams) : gp.slh.params = gp.params.toParams := rfl

end ValidatedParams

/-- The FIPS 205 parameter set `SLH-DSA-*-128s` extended with SPHINCS-G parameters, as an
example instantiation. -/
def params128s (B L : ℕ) : Params :=
  { SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.params with B := B, L := L }

theorem params128s_valid (B L : ℕ) : (params128s B L).Valid :=
  SLHDSA.FipsParameterSet.params_valid .SLHDSA_SHA2_128s

end SphincsG
