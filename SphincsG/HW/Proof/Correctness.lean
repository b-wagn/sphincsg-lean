import SphincsG.HW.Scheme.SphincsG
import SphincsG.HW.Proof.Infrastructure
import SphincsG.HW.Proof.UnionBound

/-!
# Correctness of the hardware-only scheme

The manuscript (Section "Correctness Error" of the hardware-only construction) states that
SPHINCS-G is *perfectly correct conditioned on the grind never outputting `⊥`*, so that its
correctness error `δ(ℓ)` is the probability that one of the `ℓ` grinds fails. This file proves
that statement for `scheme core` under the lazy random oracle started from any cache `c`
(`ProbCompRuntime.rom (hashSpec core) c`): `c = ∅` is the random-oracle runtime `runtime core`
of the security analysis, `c` the total cache of fixed hash functions is the standard model
(`SphincsG.SW.fixedRuntime`).

* `WSHS.abortFreeExperiment`: key generation, boot and signing of the message list as in the
  correctness experiment, outputting whether every call of `SignAndUpdate` succeeded (no `⊥`).
* `correctnessExperiment_eq_abortFree` (**main statement**): the correctness experiment
  succeeds with exactly the probability that no `SignAndUpdate` call aborts.
* `correct`: `scheme core` has correctness error `correctnessError core c`, the largest
  abort probability over all lists of `ℓ` messages; `correct_runtime` is the instance for
  `runtime core`.

The bound on the abort probability itself (the manuscript's `(B + ℓ)(B - 1)/2^h + ℓ(1 - B/2^h)^L`
and the exact analysis of the "tighter correctness" section) is not formalized.

## Method

Under fixed hash functions `f` (VCVio's handler `unifFwdAnswerImpl f`: uniform sampling passes
through, every hash query is answered by `f`) every algorithm of the scheme is a pure function of
its random choices (`simulateQ_unifFwd_*`), and every signature produced by `signFromSeed` on an
honestly prepared state verifies (`verifyInternal_sigOf`): the FORS public key recovered from the
FORS signature is the one the prepared hypertree signature signs, and the hypertree signature is
valid at the instance's position regardless of the FORS message it was prepared with. The
prepared state stays honest through the experiment (`HonestState`), so the correctness experiment
returns `true` exactly when every `SignAndUpdate` call returned a signature
(`jointExperiment_support`). VCVio's characterization of probability-one events under the lazy
random oracle (`evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff`) lifts this to the
random-oracle runtime.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG

/-! ### The abort-free experiment -/

namespace WSHS

variable {m : Type → Type} [Monad m] {M PK SK HSt S : Type}

/-- Key generation, boot and signing as in the correctness experiment, outputting whether every
call of `SignAndUpdate` returned a signature (never `⊥`). -/
def abortFreeExperiment (scheme : WSHS m M PK SK HSt S) (msgs : List M) : m Bool := do
  let (_, sk) ← scheme.keygen
  let hst₀ ← scheme.boot sk
  let (σs, _) ← scheme.signAll sk hst₀ msgs
  return σs.all Option.isSome

/-- The correctness experiment and the abort-free experiment run jointly: the verdict of the
correctness experiment together with the abort-free bit. -/
def jointExperiment (scheme : WSHS m M PK SK HSt S) (msgs : List M) : m (Bool × Bool) := do
  let (pk, sk) ← scheme.keygen
  let hst₀ ← scheme.boot sk
  let (σs, _) ← scheme.signAll sk hst₀ msgs
  let results ← (msgs.zip σs).mapM fun (msg, σ?) => scheme.verifyOpt pk msg σ?
  return (results.all id, σs.all Option.isSome)

/-- The correctness experiment is the first component of the joint experiment. -/
theorem correctnessExperiment_eq_map_fst [LawfulMonad m] (scheme : WSHS m M PK SK HSt S)
    (msgs : List M) :
    scheme.correctnessExperiment msgs = Prod.fst <$> scheme.jointExperiment msgs := by
  simp only [correctnessExperiment, jointExperiment, map_bind, map_pure]

end WSHS

namespace Proof

open SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Fixed hash functions as a handler -/

section generic

variable {ι : Type} {spec : OracleSpec ι} (g : QueryImpl spec Id)

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Uniform sampling passes through the fixed-function handler. -/
theorem simulateQ_unifFwd_liftM {α : Type} (oa : ProbComp α) :
    simulateQ (unifFwdAnswerImpl g) (liftM oa : OracleComp (unifSpec + spec) α) = oa := by
  rw [unifFwdAnswerImpl, QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftM_left,
    QueryImpl.liftTarget_self, simulateQ_id']

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A hash query is answered by the fixed function. -/
theorem simulateQ_unifFwd_query (t : spec.Domain) :
    simulateQ (unifFwdAnswerImpl g) (liftM ((unifSpec + spec).query (.inr t))) = pure (g t) := by
  rw [simulateQ_spec_query, unifFwdAnswerImpl, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    QueryImpl.liftTarget_apply]
  rfl

end generic

section fixed

variable (f : QueryImpl (hashSpec core) Id)

/-- The SLH-DSA primitives whose public hashes `T_ℓ` and `H_msg` are the functions `f`. -/
abbrev prims : Primitives gp.params.toParams :=
  PublicHash.withPublicHash core fun q => f (.inl q)

section hom

variable [HasQuery (publicHashSpec core) ProbComp]
  (hf : ∀ q, (HasQuery.query (spec := publicHashSpec core) (m := ProbComp) q) = pure (f (.inl q)))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The fixed-function handler as a query-preserving monad morphism from the scheme's world to
`ProbComp` answering public-hash queries by `f`. -/
def fixedHom : HasQuery.QueryHom (publicHashSpec core) (OracleComp (romSpec core)) ProbComp where
  toMonadHom := simulateQ' (unifFwdAnswerImpl f)
  map_query' q := by
    rw [hf]
    exact simulateQ_unifFwd_query f (.inl q)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A program that is natural in the monad is, under the fixed-function handler, its deterministic
interpretation by `f`: the two naturality facts of the same program instantiate at
`OracleComp (romSpec core)` and at `OracleComp (publicHashSpec core)`. -/
theorem simulateQ_unifFwd_eq_pure {α : Type} (oa₁ : OracleComp (romSpec core) α)
    (oa₂ : OracleComp (publicHashSpec core) α) (oaP : ProbComp α)
    (h₁ : (fixedHom core f hf).toMonadHom oa₁ = oaP)
    (h₂ : (HasQuery.QueryHom.ofSimulateQ (spec := publicHashSpec core)
      (m := ProbComp)).toMonadHom oa₂ = oaP) :
    simulateQ (unifFwdAnswerImpl f) oa₁ = pure (simulateQ (fun q => f (.inl q)) oa₂) := by
  change (fixedHom core f hf).toMonadHom oa₁ = _
  rw [h₁, ← h₂, HasQuery.QueryHom.ofSimulateQ_apply]
  have himpl : HasQuery.toQueryImpl (spec := publicHashSpec core) (m := ProbComp) =
      QueryImpl.liftTarget ProbComp (fun q => f (.inl q) : QueryImpl (publicHashSpec core) Id) := by
    funext q
    rw [HasQuery.toQueryImpl_apply, hf, QueryImpl.liftTarget_apply]
    rfl
  rw [himpl, simulateQ_liftTarget]
  rfl

end hom

/-! ### The SLH-DSA subroutines under fixed hash functions -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_keygenInternalM (skSeed : core.SkSeed) (skPrf : core.SkPrf)
    (pkSeed : core.PkSeed) :
    simulateQ (unifFwdAnswerImpl f)
      (GeneralScheme.keygenInternalM gp.slh core skSeed skPrf pkSeed :
        OracleComp (romSpec core) _) =
      pure (GeneralScheme.keygenInternal gp.slh (prims core f) skSeed skPrf pkSeed) := by
  let _ : HasQuery (publicHashSpec core) ProbComp := ⟨fun q => pure (f (.inl q))⟩
  rw [simulateQ_unifFwd_eq_pure core f (fun _ => rfl) _ _ _
    (GeneralScheme.keygenInternalM_natural gp.slh core (fixedHom core f fun _ => rfl) _ _ _)
    (GeneralScheme.keygenInternalM_natural gp.slh core HasQuery.QueryHom.ofSimulateQ _ _ _),
    GeneralScheme.keygenInternal, PublicHash.impl_withPublicHash]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_forsPkGenM (skSeed : core.SkSeed) (pkSeed : core.PkSeed) (adrs : Adrs) :
    simulateQ (unifFwdAnswerImpl f)
      (forsPkGenM core skSeed pkSeed adrs : OracleComp (romSpec core) _) =
      pure (forsPkGen (prims core f) skSeed pkSeed adrs) := by
  let _ : HasQuery (publicHashSpec core) ProbComp := ⟨fun q => pure (f (.inl q))⟩
  rw [simulateQ_unifFwd_eq_pure core f (fun _ => rfl) _ _ _
    (forsPkGenM_natural core (fixedHom core f fun _ => rfl) _ _ _)
    (forsPkGenM_natural core HasQuery.QueryHom.ofSimulateQ _ _ _),
    simulateQ_forsPkGenM_withPublicHash]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_forsSignM (md : List Byte) (skSeed : core.SkSeed) (pkSeed : core.PkSeed)
    (adrs : Adrs) :
    simulateQ (unifFwdAnswerImpl f)
      (forsSignM core md skSeed pkSeed adrs : OracleComp (romSpec core) _) =
      pure (SLHDSA.forsSign (prims core f) md skSeed pkSeed adrs) := by
  let _ : HasQuery (publicHashSpec core) ProbComp := ⟨fun q => pure (f (.inl q))⟩
  rw [simulateQ_unifFwd_eq_pure core f (fun _ => rfl) _ _ _
    (forsSignM_natural core (fixedHom core f fun _ => rfl) _ _ _ _)
    (forsSignM_natural core HasQuery.QueryHom.ofSimulateQ _ _ _ _),
    simulateQ_forsSignM_withPublicHash]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_signM (msg : core.Y) (skSeed : core.SkSeed) (pkSeed : core.PkSeed)
    (parts : DigestParts gp.params.toParams) :
    simulateQ (unifFwdAnswerImpl f)
      (GeneralHypertree.signM gp.slh core msg skSeed pkSeed parts : OracleComp (romSpec core) _) =
      pure (GeneralHypertree.sign gp.slh (prims core f) msg skSeed pkSeed parts) := by
  let _ : HasQuery (publicHashSpec core) ProbComp := ⟨fun q => pure (f (.inl q))⟩
  rw [simulateQ_unifFwd_eq_pure core f (fun _ => rfl) _ _ _
    (GeneralHypertree.signM_natural gp.slh core (fixedHom core f fun _ => rfl) _ _ _ _)
    (GeneralHypertree.signM_natural gp.slh core HasQuery.QueryHom.ofSimulateQ _ _ _ _),
    GeneralHypertree.sign, PublicHash.impl_withPublicHash]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_verifyInternalM (msg : List Byte)
    (σ : SignatureCore gp.params.toParams core) (pk : PublicKeyCore core) :
    simulateQ (unifFwdAnswerImpl f)
      (GeneralScheme.verifyInternalM gp.slh core msg σ pk : OracleComp (romSpec core) _) =
      pure (GeneralScheme.verifyInternal gp.slh (prims core f) msg σ pk) := by
  let _ : HasQuery (publicHashSpec core) ProbComp := ⟨fun q => pure (f (.inl q))⟩
  rw [simulateQ_unifFwd_eq_pure core f (fun _ => rfl) _ _ _
    (GeneralScheme.verifyInternalM_natural gp.slh core (fixedHom core f fun _ => rfl) _ _ _)
    (GeneralScheme.verifyInternalM_natural gp.slh core HasQuery.QueryHom.ofSimulateQ _ _ _),
    GeneralScheme.verifyInternal, PublicHash.impl_withPublicHash]

/-! ### The scheme's algorithms under fixed hash functions -/

/-- The hypertree signature an honest `Prepare(sk, I)` computes under `f`. -/
def htSigOf (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams) :
    GeneralHypertree.Signature gp.slh core :=
  GeneralHypertree.sign gp.slh (prims core f)
    (forsPkGen (prims core f) sk.skSeed sk.pkSeed I.forsAdrs) sk.skSeed sk.pkSeed
    (I.toDigestParts default)

/-- The entry an honest `Prepare(sk, I)` produces under `f`. -/
def preparedOf (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams) :
    Prepared gp core :=
  ⟨I, htSigOf core f sk I⟩

/-- The state an honest `Boot` produces under `f` from the sampled instances `Is`. -/
def prepareAllOf (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) : HwState gp core :=
  Vector.ofFn fun i => preparedOf core f sk Is[i]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_keygen :
    simulateQ (unifFwdAnswerImpl f) (keygen core : OracleComp (romSpec core) _) = (do
      let skSeed ← $ᵗ core.SkSeed
      let skPrf ← $ᵗ core.SkPrf
      let pkSeed ← $ᵗ core.PkSeed
      pure (GeneralScheme.keygenInternal gp.slh (prims core f) skSeed skPrf pkSeed)) := by
  simp only [keygen, simulateQ_bind, simulateQ_unifFwd_liftM, simulateQ_unifFwd_keygenInternalM]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_htSign (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams) :
    simulateQ (unifFwdAnswerImpl f) (htSign core sk I : OracleComp (romSpec core) _) =
      pure (htSigOf core f sk I) := by
  simp only [htSign, simulateQ_bind, simulateQ_unifFwd_forsPkGenM, pure_bind,
    simulateQ_unifFwd_signM, htSigOf]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_forsSign (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams)
    (md : Digest gp) :
    simulateQ (unifFwdAnswerImpl f) (forsSign core sk I md : OracleComp (romSpec core) _) =
      pure (SLHDSA.forsSign (prims core f) md.toList sk.skSeed sk.pkSeed I.forsAdrs) :=
  simulateQ_unifFwd_forsSignM core f _ _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_verify (pk : PublicKeyCore core) (msg : List Byte)
    (σ : SignatureCore gp.params.toParams core) :
    simulateQ (unifFwdAnswerImpl f) (verify core pk msg σ : OracleComp (romSpec core) _) =
      pure (GeneralScheme.verifyInternal gp.slh (prims core f) msg σ pk) :=
  simulateQ_unifFwd_verifyInternalM core f _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_prepare (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams) :
    simulateQ (unifFwdAnswerImpl f) (prepare core sk I : OracleComp (romSpec core) _) =
      pure (preparedOf core f sk I) := by
  simp only [prepare, simulateQ_bind, simulateQ_unifFwd_htSign, pure_bind, simulateQ_pure,
    preparedOf]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_prepareAll (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) :
    simulateQ (unifFwdAnswerImpl f) (prepareAll core sk Is : OracleComp (romSpec core) _) =
      pure (prepareAllOf core f sk Is) := by
  simp only [prepareAll, simulateQ_bind, simulateQ_ofFnM, simulateQ_unifFwd_htSign,
    Vector.ofFnM_pure, pure_bind, simulateQ_pure, prepareAllOf, preparedOf]
  simp [Fin.getElem_fin]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_boot (sk : SecretKeyCore core) :
    simulateQ (unifFwdAnswerImpl f) (boot core sk : OracleComp (romSpec core) _) = (do
      let Is ← $ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B
      pure (prepareAllOf core f sk Is)) := by
  simp only [boot, simulateQ_bind, simulateQ_unifFwd_liftM, simulateQ_unifFwd_prepareAll]

/-! ### The scheme's fields -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] in
theorem scheme_keygen :
    (scheme (m := OracleComp (romSpec core)) core).keygen = keygen core := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] in
theorem scheme_boot (sk : SecretKeyCore core) :
    (scheme (m := OracleComp (romSpec core)) core).boot sk = boot core sk := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] in
theorem scheme_signAndUpdate (sk : SecretKeyCore core) (hst : HwState gp core) (msg : List Byte) :
    (scheme (m := OracleComp (romSpec core)) core).signAndUpdate sk hst msg =
      signAndUpdate core sk hst msg := rfl

/-! ### The grind under fixed hash functions -/

/-- One grinding attempt evaluated with `f` (cf. `grindStep`). -/
def grindStepOf (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte) (W : core.W)
    (ctr : ℕ) : core.Y × Bytes gp.params.toParams.m × Option (Fin gp.params.B) :=
  let R : core.Y := f (.inr (W, ctr))
  let digest : Bytes gp.params.toParams.m := f (.inl (.hmsg R pk.pkSeed pk.pkRoot msg))
  (R, digest, hst.findSlot (splitDigest gp.params.toParams digest).forsInstance)

/-- The grind from counter `ctr` with `fuel` attempts, evaluated with `f` (cf. `grindFrom`). -/
def grindFromOf (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte) (W : core.W) :
    (ctr fuel : ℕ) → Option (Fin gp.params.B × core.Y × Bytes gp.params.toParams.m)
  | _, 0 => none
  | ctr, fuel + 1 =>
      match grindStepOf core f pk hst msg W ctr with
      | (R, digest, some i) => some (i, R, digest)
      | (_, _, none) => grindFromOf pk hst msg W (ctr + 1) fuel

/-- The grind evaluated with `f` (cf. `grind`). -/
def grindOf (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte) (W : core.W) :
    Option (Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) :=
  grindFromOf core f pk hst msg W 0 gp.params.L

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H^grind` as a primitive query of the scheme's world. -/
theorem hgrind_query (W : core.W) (ctr : ℕ) :
    (hgrind core W ctr : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (.inr (W, ctr)))) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H_msg` as a primitive query of the scheme's world. -/
theorem hmsg_query (R : core.Y) (s : core.PkSeed) (t : core.Y) (msg : List Byte) :
    (PublicHash.hmsg core R s t msg : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (.inl (.hmsg R s t msg)))) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_grindStep (pk : PublicKeyCore core) (hst : HwState gp core)
    (msg : List Byte) (W : core.W) (ctr : ℕ) :
    simulateQ (unifFwdAnswerImpl f) (grindStep core pk hst msg W ctr : OracleComp (romSpec core) _) =
      pure (grindStepOf core f pk hst msg W ctr) := by
  simp only [grindStep, hgrind_query, hmsg_query, simulateQ_bind, simulateQ_pure]
  rw [simulateQ_unifFwd_query, pure_bind, simulateQ_unifFwd_query, pure_bind]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_grindFrom (pk : PublicKeyCore core) (hst : HwState gp core)
    (msg : List Byte) (W : core.W) :
    ∀ ctr fuel,
      simulateQ (unifFwdAnswerImpl f)
        (grindFrom core pk hst msg W ctr fuel : OracleComp (romSpec core) _) =
        pure (grindFromOf core f pk hst msg W ctr fuel)
  | _, 0 => by simp [grindFrom, grindFromOf]
  | ctr, fuel + 1 => by
      simp only [grindFrom, grindFromOf, simulateQ_bind, simulateQ_unifFwd_grindStep, pure_bind]
      rcases grindStepOf core f pk hst msg W ctr with ⟨R, digest, _ | i⟩
      · exact simulateQ_unifFwd_grindFrom pk hst msg W (ctr + 1) fuel
      · simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_grind (pk : PublicKeyCore core) (hst : HwState gp core)
    (msg : List Byte) (W : core.W) :
    simulateQ (unifFwdAnswerImpl f) (grind core pk hst msg W : OracleComp (romSpec core) _) =
      pure (grindOf core f pk hst msg W) :=
  simulateQ_unifFwd_grindFrom core f pk hst msg W 0 gp.params.L

/-- A hit `(i, R, digest)` of the grind on `(pk, hst, msg)`: the digest is `H_msg(R, pk, msg)`
and slot `i` holds the instance the digest selects. -/
def IsHit (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (h : Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) : Prop :=
  h.2.2 = f (.inl (.hmsg h.2.1 pk.pkSeed pk.pkRoot msg)) ∧
    hst.findSlot (splitDigest gp.params.toParams h.2.2).forsInstance = some h.1

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem isHit_of_grindFromOf (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) : ∀ ctr fuel h, grindFromOf core f pk hst msg W ctr fuel = some h →
      IsHit core f pk hst msg h
  | _, 0, _, hh => by simp [grindFromOf] at hh
  | ctr, fuel + 1, h, hh => by
      simp only [grindFromOf] at hh
      rcases hstep : grindStepOf core f pk hst msg W ctr with ⟨R, digest, _ | i⟩
      · rw [hstep] at hh
        exact isHit_of_grindFromOf pk hst msg W (ctr + 1) fuel h hh
      · rw [hstep] at hh
        simp only [Option.some.injEq] at hh
        subst hh
        simp only [grindStepOf, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, hslot⟩ := hstep
        exact ⟨rfl, hslot⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem isHit_of_grindOf (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) (h : Fin gp.params.B × core.Y × Bytes gp.params.toParams.m)
    (hh : grindOf core f pk hst msg W = some h) : IsHit core f pk hst msg h :=
  isHit_of_grindFromOf core f pk hst msg W 0 gp.params.L h hh

/-! ### Signing under fixed hash functions -/

/-- The signature `signFromSeed` assembles under `f` for the hit `h = (i, R, digest)`: the
randomizer, the FORS signature on the digest at the selected instance, and the prepared
hypertree signature of slot `i`. -/
def sigOf (sk : SecretKeyCore core) (hst : HwState gp core)
    (h : Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) :
    SignatureCore gp.params.toParams core :=
  let parts := splitDigest gp.params.toParams h.2.2
  ⟨h.2.1, SLHDSA.forsSign (prims core f) parts.md.toList sk.skSeed sk.pkSeed
    parts.forsInstance.forsAdrs, hst[h.1].htSig⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_signFromSeed (sk : SecretKeyCore core) (hst : HwState gp core)
    (msg : List Byte) (W : core.W) :
    simulateQ (unifFwdAnswerImpl f)
      (signFromSeed core sk hst msg W : OracleComp (romSpec core) _) =
      (match grindOf core f (SecretKeyCore.pk core sk) hst msg W with
      | none => pure none
      | some h => do
          let I' ← $ᵗ ForsInstance gp.params.toParams
          pure (some (sigOf core f sk hst h, hst.set h.1 (preparedOf core f sk I')))) := by
  simp only [signFromSeed, simulateQ_bind, simulateQ_unifFwd_grind, pure_bind]
  rcases grindOf core f (SecretKeyCore.pk core sk) hst msg W with _ | ⟨i, R, digest⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_unifFwd_liftM, simulateQ_unifFwd_forsSign, pure_bind,
      simulateQ_unifFwd_prepare, simulateQ_pure, sigOf]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_signAndUpdate (sk : SecretKeyCore core) (hst : HwState gp core)
    (msg : List Byte) :
    simulateQ (unifFwdAnswerImpl f)
      (signAndUpdate core sk hst msg : OracleComp (romSpec core) _) = (do
      let Opt ← $ᵗ core.Opt
      simulateQ (unifFwdAnswerImpl f)
        (signFromSeed core sk hst msg (core.prfW sk.skPrf Opt msg) :
          OracleComp (romSpec core) _)) := by
  simp only [signAndUpdate, signAndUpdateWith, seedPrf, simulateQ_bind, simulateQ_unifFwd_liftM,
    bind_assoc, pure_bind]

/-! ### Honest states and keys -/

/-- A hardware state is honest for `sk` under `f` if every entry carries the honest hypertree
signature of its instance. -/
def HonestState (sk : SecretKeyCore core) (hst : HwState gp core) : Prop :=
  ∀ i : Fin gp.params.B, hst[i].htSig = htSigOf core f sk hst[i].inst

/-- A key pair is honest under `f` if the public key is the public material of the secret key
and its root is the hypertree root. -/
def HonestKeys (pk : PublicKeyCore core) (sk : SecretKeyCore core) : Prop :=
  pk = SecretKeyCore.pk core sk ∧
    sk.pkRoot = GeneralHypertree.root gp.slh (prims core f) sk.skSeed sk.pkSeed

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem honestKeys_keygenInternal (skSeed : core.SkSeed) (skPrf : core.SkPrf)
    (pkSeed : core.PkSeed) :
    HonestKeys core f (GeneralScheme.keygenInternal gp.slh (prims core f) skSeed skPrf pkSeed).1
      (GeneralScheme.keygenInternal gp.slh (prims core f) skSeed skPrf pkSeed).2 := by
  rw [HonestKeys, GeneralScheme.keygenInternal_fst, GeneralScheme.keygenInternal_snd]
  exact ⟨rfl, rfl⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem honestState_prepareAllOf (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) :
    HonestState core f sk (prepareAllOf core f sk Is) := by
  intro i
  unfold prepareAllOf preparedOf
  simp [Fin.getElem_fin]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem honestState_set (sk : SecretKeyCore core) (hst : HwState gp core)
    (hs : HonestState core f sk hst) (i : Fin gp.params.B) (I' : ForsInstance gp.params.toParams) :
    HonestState core f sk (hst.set i (preparedOf core f sk I')) := by
  intro j
  by_cases hij : (i : ℕ) = j
  · simp [Fin.getElem_fin, hij, preparedOf]
  · simpa [Fin.getElem_fin, Vector.getElem_set_ne, hij] using hs j

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The FORS address of the instance a digest selects is the digest's FORS address. -/
theorem forsAdrs_forsInstance (parts : DigestParts gp.params.toParams) :
    parts.forsInstance.forsAdrs = parts.forsAdrs := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **Every signature of a hit on an honest state verifies.** The FORS public key recovered from
the FORS signature is the one the prepared hypertree signature was computed on, and the hypertree
signature is valid at the instance's position whatever FORS message it was prepared with. -/
theorem verifyInternal_sigOf (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (hst : HwState gp core) (msg : List Byte)
    (hk : HonestKeys core f pk sk) (hs : HonestState core f sk hst)
    (h : Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) (hh : IsHit core f pk hst msg h) :
    GeneralScheme.verifyInternal gp.slh (prims core f) msg (sigOf core f sk hst h) pk = true := by
  obtain ⟨i, R, digest⟩ := h
  obtain ⟨hdigest, hslot⟩ := hh
  obtain ⟨rfl, hroot⟩ := hk
  simp only at hdigest hslot
  rw [GeneralScheme.verifyInternal_eq]
  simp only [sigOf]
  rw [← hdigest, forsAdrs_forsInstance, show (SecretKeyCore.pk core sk).pkSeed = sk.pkSeed from rfl,
    forsPkFromSig_forsSign, hs i,
    findSlot_inst core hst _ i hslot, htSigOf, GeneralHypertree.verify_eq_decide,
    GeneralHypertree.pkFromSig_eq_recoverFromPosition, GeneralHypertree.sign_eq_signFromPosition]
  simp only [decide_eq_true_eq]
  change _ = (SecretKeyCore.pk core sk).pkRoot
  rw [show (SecretKeyCore.pk core sk).pkRoot = sk.pkRoot from rfl, hroot,
    GeneralHypertree.root_eq_xmssRoot]
  exact GeneralHypertree.recoverFromPosition_signFromPosition gp.slh (prims core f) sk.skSeed
    sk.pkSeed _ _ _ _ _

/-! ### The experiment under fixed hash functions -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- What `SignAndUpdate` can return under `f`: `⊥`, or the signature of a hit of the grind
together with the state refilled by an honest entry. -/
theorem mem_support_signAndUpdate (sk : SecretKeyCore core) (hst : HwState gp core)
    (msg : List Byte) (r : Option (SignatureCore gp.params.toParams core × HwState gp core))
    (hr : r ∈ support (simulateQ (unifFwdAnswerImpl f)
      (signAndUpdate core sk hst msg : OracleComp (romSpec core) _))) :
    r = none ∨ ∃ W h I', grindOf core f (SecretKeyCore.pk core sk) hst msg W = some h ∧
      r = some (sigOf core f sk hst h, hst.set h.1 (preparedOf core f sk I')) := by
  rw [simulateQ_unifFwd_signAndUpdate, mem_support_bind_iff] at hr
  obtain ⟨Opt, -, hr⟩ := hr
  rw [simulateQ_unifFwd_signFromSeed] at hr
  rcases hg : grindOf core f (SecretKeyCore.pk core sk) hst msg (core.prfW sk.skPrf Opt msg)
    with _ | h
  · rw [hg, mem_support_pure_iff] at hr
    exact Or.inl hr
  · rw [hg, mem_support_bind_iff] at hr
    obtain ⟨I', -, hr⟩ := hr
    rw [mem_support_pure_iff] at hr
    exact Or.inr ⟨_, h, I', hg, hr⟩

/-- The signatures a list of optional signatures carries, paired with their messages, all
verify under `f` for `pk`. -/
def AllVerify (pk : PublicKeyCore core) (msgs : List (List Byte))
    (σs : List (Option (SignatureCore gp.params.toParams core))) : Prop :=
  ∀ p ∈ msgs.zip σs, ∀ σ, p.2 = some σ →
    GeneralScheme.verifyInternal gp.slh (prims core f) p.1 σ pk = true

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **Signing keeps the state honest and only produces verifying signatures.** -/
theorem signAll_support (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (hk : HonestKeys core f pk sk) :
    ∀ (msgs : List (List Byte)) (hst : HwState gp core), HonestState core f sk hst →
      ∀ x ∈ support (simulateQ (unifFwdAnswerImpl f) ((scheme core).signAll sk hst msgs)),
        HonestState core f sk x.2 ∧ x.1.length = msgs.length ∧ AllVerify core f pk msgs x.1
  | [], hst, hs, x, hx => by
      simp only [WSHS.signAll, simulateQ_pure, mem_support_pure_iff] at hx
      subst hx
      exact ⟨hs, rfl, fun p hp => by simp at hp⟩
  | msg :: msgs, hst, hs, x, hx => by
      simp only [WSHS.signAll, scheme_signAndUpdate, simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨r, hr, hx⟩ := hx
      rcases mem_support_signAndUpdate core f sk hst msg r hr with rfl | ⟨W, h, I', hg, rfl⟩
      · simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
          mem_support_pure_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨hy₁, hy₂, hy₃⟩ := signAll_support pk sk hk msgs hst hs y hy
        refine ⟨hy₁, by simp [hy₂], fun p hp σ hσ => ?_⟩
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp at hσ
        · exact hy₃ p hp σ hσ
      · simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
          mem_support_pure_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hs' := honestState_set core f sk hst hs h.1 I'
        obtain ⟨hy₁, hy₂, hy₃⟩ := signAll_support pk sk hk msgs _ hs' y hy
        refine ⟨hy₁, by simp [hy₂], fun p hp σ hσ => ?_⟩
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp only [Option.some.injEq] at hσ
          subst hσ
          exact verifyInternal_sigOf core f pk sk hst msg hk hs h
            (isHit_of_grindOf core f _ hst msg W h (hk.1 ▸ hg))
        · exact hy₃ p hp σ hσ

/-- Verification of an optional signature under `f`: `⊥` never verifies. -/
def verifyOptOf (pk : PublicKeyCore core) (msg : List Byte) :
    Option (SignatureCore gp.params.toParams core) → Bool
  | none => false
  | some σ => GeneralScheme.verifyInternal gp.slh (prims core f) msg σ pk

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem simulateQ_unifFwd_verifyOpt (pk : PublicKeyCore core) (msg : List Byte)
    (σ? : Option (SignatureCore gp.params.toParams core)) :
    simulateQ (unifFwdAnswerImpl f) ((scheme core).verifyOpt pk msg σ?) =
      pure (verifyOptOf core f pk msg σ?) := by
  cases σ? with
  | none => simp [WSHS.verifyOpt, verifyOptOf]
  | some σ => exact simulateQ_unifFwd_verify core f pk msg σ

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The verdict of the correctness experiment on signatures that all verify is the abort-free
bit. -/
theorem all_verifyOptOf_eq (pk : PublicKeyCore core) (msgs : List (List Byte))
    (σs : List (Option (SignatureCore gp.params.toParams core))) (hlen : σs.length = msgs.length)
    (hv : AllVerify core f pk msgs σs) :
    ((msgs.zip σs).map fun p => verifyOptOf core f pk p.1 p.2).all id = σs.all Option.isSome := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_map, List.all_eq_true, Function.comp, id]
  constructor
  · intro hall σ? hσ
    rw [← List.map_snd_zip (l₁ := msgs) hlen.le, List.mem_map] at hσ
    obtain ⟨⟨m, σ?'⟩, hp, rfl⟩ := hσ
    have := hall _ hp
    cases σ?' with
    | none => simp [verifyOptOf] at this
    | some σ => rfl
  · intro hall ⟨m, σ?⟩ hp
    have hmem := (List.of_mem_zip hp).2
    cases σ? with
    | none => exact absurd (hall _ hmem) (by simp)
    | some σ => exact hv _ hp σ rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **Under fixed hash functions the correctness experiment succeeds exactly when no
`SignAndUpdate` call aborts**: on the support of the joint experiment the two bits agree. -/
theorem jointExperiment_support (msgs : List (List Byte)) (x : Bool × Bool)
    (hx : x ∈ support (simulateQ (unifFwdAnswerImpl f) ((scheme core).jointExperiment msgs))) :
    x.1 = x.2 := by
  simp only [WSHS.jointExperiment, scheme_keygen, scheme_boot, simulateQ_bind,
    simulateQ_unifFwd_keygen, bind_assoc, pure_bind, mem_support_bind_iff] at hx
  obtain ⟨skSeed, -, skPrf, -, pkSeed, -, hx⟩ := hx
  generalize hkg : GeneralScheme.keygenInternal gp.slh (prims core f) skSeed skPrf pkSeed = kg at hx
  obtain ⟨pk, sk⟩ := kg
  have hk : HonestKeys core f pk sk := by
    have h := honestKeys_keygenInternal core f skSeed skPrf pkSeed
    rw [hkg] at h
    exact h
  dsimp only at hx
  obtain ⟨Is, hIs, y, hy, rs, hrs, hx⟩ := hx
  rw [simulateQ_unifFwd_boot, mem_support_bind_iff] at hIs
  obtain ⟨Is', -, hIs⟩ := hIs
  rw [mem_support_pure_iff] at hIs
  subst hIs
  obtain ⟨-, hlen, hv⟩ := signAll_support core f pk sk hk msgs _
    (honestState_prepareAllOf core f sk Is') y hy
  rw [simulateQ_list_mapM] at hrs
  simp only [simulateQ_unifFwd_verifyOpt, List.mapM_pure, mem_support_pure_iff] at hrs
  rw [simulateQ_pure, mem_support_pure_iff] at hx
  subst hrs hx
  exact all_verifyOptOf_eq core f pk msgs y.1 hlen hv

end fixed

/-! ### Correctness under the random-oracle runtime -/

section rom

variable (c : (hashSpec core).QueryCache) (msgs : List (List Byte))

/-- The two bits of the joint experiment agree with probability one under the lazy random oracle
started from any cache. -/
theorem jointExperiment_agree :
    (ProbCompRuntime.rom (hashSpec core) c).evalDist ((scheme core).jointExperiment msgs)
      {x | x.1 = x.2} = 1 := by
  rw [ProbCompRuntime.rom_evalDist]
  refine (evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff _ c _).2 fun f _ => ?_
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_iff]
  exact jointExperiment_support core f msgs

/-- The abort-free experiment is the second component of the joint experiment, in distribution
under the lazy random oracle (the verification queries of the joint experiment are discarded). -/
theorem abortFreeExperiment_evalDistEq :
    (simulateQ (hashSpec core).romImpl ((scheme core).abortFreeExperiment msgs)).run' c =ᵈ
      (simulateQ (hashSpec core).romImpl
        (Prod.snd <$> (scheme core).jointExperiment msgs)).run' c := by
  simp only [WSHS.abortFreeExperiment, WSHS.jointExperiment, simulateQ_bind, simulateQ_pure,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  refine EvalDistEq.bind_congr_of_support _ fun a _ => ?_
  refine EvalDistEq.bind_congr_of_support _ fun b _ => ?_
  refine EvalDistEq.bind_congr_of_support _ fun d _ => ?_
  exact (EvalDistEq.bind_const _ _).symm

/-- **Main statement: the correctness experiment succeeds exactly with the probability that no
`SignAndUpdate` call aborts**, under the lazy random oracle started from any cache `c`. -/
theorem correctnessExperiment_eq_abortFree :
    (ProbCompRuntime.rom (hashSpec core) c).evalDist ((scheme core).correctnessExperiment msgs)
        {true} =
      (ProbCompRuntime.rom (hashSpec core) c).evalDist ((scheme core).abortFreeExperiment msgs)
        {true} := by
  have hagree := jointExperiment_agree core c msgs
  rw [ProbCompRuntime.rom_evalDist, ← prEvent_eq_evalDist_of_discrete] at hagree
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist,
    (abortFreeExperiment_evalDistEq core c msgs).evalDist_eq,
    WSHS.correctnessExperiment_eq_map_fst, ← prEvent_eq_evalDist_singleton,
    ← prEvent_eq_evalDist_singleton]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map] at hagree ⊢
  rw [prEvent_eq_one_iff] at hagree
  exact prEvent_congr_of_support _ _ _ fun x hx => by rw [hagree x hx]

/-- The probability that some `SignAndUpdate` call aborts on the message list `msgs`. -/
noncomputable def abortProbability : ℝ≥0∞ :=
  (ProbCompRuntime.rom (hashSpec core) c).evalDist ((scheme core).abortFreeExperiment msgs) {false}

/-- The correctness error of the scheme: the largest abort probability over all lists of `ℓ`
messages. -/
noncomputable def correctnessError (ℓ : ℕ) : ℝ≥0∞ :=
  ⨆ (msgs : List (List Byte)) (_ : msgs.length = ℓ), abortProbability core c msgs

/-- **The hardware-only scheme has correctness error `correctnessError core c`** under the lazy
random oracle started from any cache `c`. -/
theorem correct :
    (scheme core).Correct (ProbCompRuntime.rom (hashSpec core) c) (correctnessError core c) := by
  intro msgs
  rw [correctnessExperiment_eq_abortFree]
  have hsplit : (ProbCompRuntime.rom (hashSpec core) c).evalDist
      ((scheme core).abortFreeExperiment msgs) {true} = 1 - abortProbability core c msgs := by
    rw [abortProbability, ProbCompRuntime.rom_evalDist, ← prEvent_eq_evalDist_singleton,
      ← prEvent_eq_evalDist_singleton, ← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ fun b => by cases b <;> simp
  rw [hsplit, correctnessError]
  exact tsub_le_tsub_left (le_iSup₂ (f := fun (l : List (List Byte))
    (_ : l.length = msgs.length) => abortProbability core c l) msgs rfl) 1

/-- The instance for the random-oracle runtime of the security analysis. -/
theorem correct_runtime : (scheme core).Correct (runtime core) (correctnessError core ∅) :=
  correct core ∅

end rom

end Proof

end SphincsG
