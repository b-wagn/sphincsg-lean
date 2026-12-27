import SphincsG.SW.Proof.Correctness.Verifier
import SphincsG.HW.Proof.Main

/-!
# Correctness (software-assisted), step 2: the hardware-only experiment

**The correctness experiment of the software-assisted scheme, with a complete argument system,
succeeds with exactly the probability of the hardware-only scheme's** on the same messages
(`correctnessExperiment_eq_hw`, from `abortProbability_eq_hw`): under the lazy random oracle of
the scheme's hash functions started from any cache `c`, with the argument's oracle a random
oracle, for an argument system complete under `argRuntime core aSpec c`. The headline theorem
`SphincsG.SW.correctness` (`Statement.lean`) is the instance `c = fullCache core f`:
fixed hash functions `f`, an argument complete for the language of first hits under `f`. (The
instance `c = ∅` would ask for completeness under every instantiation of the hash functions,
which no argument that is sound for a fixed instantiation satisfies, `Scheme.lean`.)

An honest interaction of the software-assisted scheme consists of the moves of
`SignAndUpdate` of the hardware-only scheme (the seed, the grind, the FORS signature and the
refill), interleaved with the prover and the verifier: the software grinds and proves, the
hardware verifies and recomputes the hit at the submitted counter. Message by message
(`interact_step`):

* the verifier accepts almost surely (`proveVerify_accepts`, `Correctness/Verifier.lean`; the
  grind's cache extends `c`, so completeness relative to `c` applies), so the branch in which the
  hardware refuses to sign has probability zero;
* the hit the hardware recomputes is the hit the software's grind found, because the grind cached
  the two hash queries of that attempt (`grindFrom_hit_step`);
* what remains of the prover and the verifier is a prefix whose result is never read: its hash
  queries do not change the distribution of what follows under the lazy random oracle
  (`evalDist_run'_dead_prefix`), and its queries to the argument's oracle only move the
  argument's table, which the rest of the experiment is insensitive to (the claim is proved for
  every initial table).

The grind of the software is the grind of the hardware-only scheme over the same prepared list
(`grindFrom_eq_map`), and both schemes finish a signature with the same program (`hitTail`), so
the interaction is, in distribution and for every continuation of the experiment, `SignAndUpdate`.
The induction over the messages (`signAll_evalDist_eq`) threads the invariant that the software
holds the public key and the hardware's prepared list and that no session is pending, and that
the hash cache extends the initial one.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR.ITSRGRCS.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Programs shared by the two schemes -/

section programs

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadLiftT ProbComp m]
  [HasQuery (publicHashSpec core) m] [HasQuery (grindSpec core) m]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [MonadLiftT ProbComp m] in
/-- The hardware-only grind is the software's grind over the instances of the prepared list,
without the counter of the hit. -/
theorem grindFrom_eq_map (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) :
    ∀ ctr fuel, (SphincsG.HW.grindFrom core pk hst msg W ctr fuel : m _) =
      SphincsG.grindFrom core pk (insts hst) msg W ctr fuel >>= fun hit =>
        pure (hit.map fun h => (h.2.1, h.2.2.1, h.2.2.2))
  | _, 0 => by simp [SphincsG.HW.grindFrom, SphincsG.grindFrom]
  | ctr, fuel + 1 => by
      simp only [SphincsG.HW.grindFrom, SphincsG.grindFrom, bind_assoc]
      rw [show SphincsG.HW.grindStep core pk hst msg W ctr =
        (SphincsG.grindStep core pk (insts hst) msg W ctr : m _) from rfl]
      refine bind_congr fun z => ?_
      rcases z with ⟨R, d, _ | i⟩
      · exact grindFrom_eq_map pk hst msg W (ctr + 1) fuel
      · simp

/-- The tail of a signature after a hit `h = (i, R, d)`, common to both schemes: sample the
replacement instance, sign the digest with the selected FORS instance, prepare the replacement
entry; return the signature (with the prepared hypertree signature of slot `i`) and the
replacement entry. -/
def hitTail (sk : SecretKeyCore core) (prep : HwState gp core) (h : Hit gp core) :
    m (SignatureCore gp.params.toParams core × Prepared gp core) := do
  let parts := splitDigest gp.params.toParams h.2.2
  let I' ← $ᵗ ForsInstance gp.params.toParams
  let forsSig ← forsSign core sk parts.forsInstance parts.md
  let fresh ← prepare core sk I'
  return (⟨h.2.1, forsSig, prep[h.1].htSig⟩, fresh)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- `SignAndUpdate` of the hardware-only scheme: the seed, the software's grind over the
instances of the list, the tail. -/
theorem signAndUpdate_eq (sk : SecretKeyCore core) (prep : HwState gp core) (msg : List Byte) :
    (signAndUpdate core sk prep msg : m _) = (do
      let W ← seedPrf core sk msg
      let hit ← SphincsG.grind core (SecretKeyCore.pk core sk) (insts prep) msg W
      match hit with
      | none => pure none
      | some (_, i, R, d) =>
          let t ← hitTail core sk prep (i, R, d)
          pure (some (t.1, prep.set i t.2))) := by
  simp only [signAndUpdate, signAndUpdateWith, signFromSeed, SphincsG.HW.grind, grindFrom_eq_map,
    SphincsG.grind, bind_assoc]
  refine bind_congr fun W => ?_
  refine bind_congr fun hit => ?_
  rcases hit with _ | ⟨ctr, i, R, d⟩
  · simp
  · simp only [Option.map_some, pure_bind, hitTail, bind_assoc]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The second hardware move after the gate, with the hit located at the submitted counter: the
located hit, then the tail. -/
theorem hwFinish_eq (sk : SecretKeyCore core) (prep : HwState gp core) (msg : List Byte)
    (W : core.W) (x : GrindStatement gp core) :
    (hwFinish core (locateAt core) sk ⟨prep, some (msg, W)⟩ msg x : m _) = (do
      match ← locateAt core x with
      | none => pure none
      | some h =>
          let t ← hitTail core sk prep h
          pure (some (⟨t.1.randomness, t.1.fors, t.1.hypertree, t.2⟩, (msg, t.1),
            ⟨prep.set h.1 t.2, none⟩))) := by
  simp only [hwFinish]
  refine bind_congr fun l => ?_
  rcases l with _ | ⟨i, R, d⟩
  · rfl
  · simp only [hitTail, bind_assoc, pure_bind]

end programs

/-! ### One honest interaction is `SignAndUpdate` -/

variable {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type} (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)

/-- The result type of an honest interaction. -/
abbrev Result (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  Option (SignatureCore gp.params.toParams core × SwState gp core ×
    (List Byte × SignatureCore gp.params.toParams core) × HwStateSW gp core)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
private theorem scheme_hwSign₀ (sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (msg : List Byte) :
    (scheme core aSpec arg).hwSign₀ sk hst msg =
      embed core aSpec (hwSign₀ (m := OracleComp (romSpec core)) core sk hst msg) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
private theorem scheme_swSign₀ : (scheme core aSpec arg).swSign₀ = swSign₀ core aSpec arg := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
private theorem scheme_hwSign₁ : (scheme core aSpec arg).hwSign₁ = hwSign₁ core aSpec arg := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
private theorem scheme_swSign₁ (sess : Session gp core) (p₃ : Msg₃ gp core) :
    (scheme core aSpec arg).swSign₁ sess p₃ =
      embed core aSpec (swSign₁ (m := OracleComp (romSpec core)) core sess p₃) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
private theorem scheme_swBoot (pk : PublicKeyCore core) (bm : HwState gp core) :
    (scheme core aSpec arg).swBoot pk bm =
      embed core aSpec (swBoot (m := OracleComp (romSpec core)) core pk bm) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.toParams.m)] in
/-- **The honest interaction, interpreted in the scheme's world** with the argument's table `a`
as explicit state, from the states of the invariant (the software holds the public key and the
prepared list `prep`, the hardware holds `prep` and no session is pending): the seed, the
software's grind, the prover, the gate (counter below `L`, verifier), the located hit and the
tail. -/
theorem roInImpl_interact_run (sk : SecretKeyCore core) (prep : HwState gp core)
    (msg : List Byte) (a : aSpec.QueryCache) :
    (simulateQ (roInImpl core aSpec) ((scheme core aSpec arg).interact sk
      ⟨SecretKeyCore.pk core sk, prep⟩ ⟨prep, none⟩ msg)).run a = (do
      let W ← seedPrf core sk msg
      let hit ← SphincsG.grind core (SecretKeyCore.pk core sk) (insts prep) msg W
      match hit with
      | none => pure (none, a)
      | some (ctr, i, _, _) =>
          let p ← (simulateQ (roInImpl core aSpec)
            (arg.prove ⟨W, msg, SecretKeyCore.pk core sk, insts prep, ctr⟩)).run a
          if ctr < gp.params.L then
            let q ← liftComp ((simulateQ aSpec.randomOracle
              (arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts prep, ctr⟩ p.1)).run p.2)
              (romSpec core)
            if q.1 then
              let l ← locateAt (m := OracleComp (romSpec core)) core
                ⟨W, msg, SecretKeyCore.pk core sk, insts prep, ctr⟩
              match l with
              | none => pure (none, q.2)
              | some h =>
                  let t ← hitTail (m := OracleComp (romSpec core)) core sk prep h
                  pure (some (t.1, ⟨SecretKeyCore.pk core sk, prep.set i t.2⟩, (msg, t.1),
                    ⟨prep.set h.1 t.2, none⟩), q.2)
            else pure (none, q.2)
          else pure (none, p.2)) := by
  simp only [WSSHS.interact, scheme_hwSign₀, scheme_swSign₀, scheme_hwSign₁, scheme_swSign₁,
    hwSign₀, hwSign₀With, swSign₀, hwSign₁, hwSign₁With, hwFinish_eq, SphincsG.grind, simulateQ_bind,
    StateT.run_bind, roInImpl_embed_run, bind_map_left, pure_bind, bind_assoc]
  refine bind_congr fun W => ?_
  refine bind_congr fun hit => ?_
  rcases hit with _ | ⟨ctr, i, R, d⟩
  · rfl
  · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc,
      pure_bind]
    refine bind_congr fun p => ?_
    by_cases hL : ctr < gp.params.L
    · simp only [hL, ↓reduceIte, simulateQ_bind, StateT.run_bind, roInImpl_liftComp_arg_run,
        bind_assoc]
      refine bind_congr fun q => ?_
      rcases q with ⟨_ | _, a'⟩
      · simp
      · simp only [↓reduceIte, roInImpl_embed_run, bind_map_left, bind_assoc]
        refine bind_congr fun l => ?_
        rcases l with _ | ⟨i', R', d'⟩
        · simp
        · simp only [bind_assoc, pure_bind, swSign₁]
          refine bind_congr fun t => ?_
          rcases t with ⟨⟨R'', fs, hs⟩, fresh⟩
          rfl
    · simp [hL]

/-- The results an honest interaction can produce from the states of the invariant: `⊥`, or a
signature together with the software state holding the public key and the prepared list with
one slot refilled, and the hardware state holding the same list and no pending session. -/
def GoodResult (sk : SecretKeyCore core) (prep : HwState gp core) : Result gp core → Prop
  | none => True
  | some (_, sst', _, hst') => ∃ (i : Fin gp.params.B) (fresh : Prepared gp core),
      sst' = ⟨SecretKeyCore.pk core sk, prep.set i fresh⟩ ∧ hst' = ⟨prep.set i fresh, none⟩

/-- What the hardware-only scheme sees of a result: the signature and the new prepared list. -/
def projR : Result gp core →
    Option (SignatureCore gp.params.toParams core × HwState gp core) :=
  Option.map fun r => (r.1, r.2.2.2.prep)

/-- **One honest interaction is `SignAndUpdate`**: from the states of the invariant, for every
continuation `K` of the experiment that depends on the result and the argument's table only
through a continuation `KHW` of the hardware-only experiment on the projected result (`hK`, for
the results an interaction can produce), the interaction followed by `K` has, under the lazy
random oracle from any cache, the distribution of `SignAndUpdate` followed by `KHW`. -/
theorem interact_step (sk : SecretKeyCore core) (prep : HwState gp core) (msg : List Byte)
    {β : Type} [MeasurableSpace β]
    (K : Result gp core × aSpec.QueryCache → OracleComp (romSpec core) β)
    (KHW : Option (SignatureCore gp.params.toParams core × HwState gp core) →
      OracleComp (romSpec core) β)
    (a : aSpec.QueryCache) (c : (hashSpec core).QueryCache) (hc : CompleteFrom core aSpec arg c)
    (hK : ∀ r, GoodResult core sk prep r →
      ∀ (a' : aSpec.QueryCache) (c' : (hashSpec core).QueryCache), c ≤ c' →
      𝒟[(simulateQ (Hrom core) (K (r, a'))).run' c'] =
        𝒟[(simulateQ (Hrom core) (KHW (projR core r))).run' c']) :
    𝒟[(simulateQ (Hrom core) ((simulateQ (roInImpl core aSpec) ((scheme core aSpec arg).interact
      sk ⟨SecretKeyCore.pk core sk, prep⟩ ⟨prep, none⟩ msg)).run a >>= K)).run' c] =
    𝒟[(simulateQ (Hrom core) (signAndUpdate core sk prep msg >>= KHW)).run' c] := by
  simp only [StateT.run'_eq] at hK
  rw [roInImpl_interact_run, signAndUpdate_eq]
  simp only [bind_assoc, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
  have hcw : c ≤ z.2 := (cache_le_of_mem core hw).trans (cache_le_of_mem core hz)
  rcases z with ⟨_ | ⟨ctr, i, R, d⟩, c₂⟩
  · exact hK none trivial a c₂ hcw
  · have hagree : ∀ f : HashFns core, QueryCache.AgreesWithFn f c₂ →
        grindFromPure core f (SecretKeyCore.pk core sk) (insts prep) msg w.1 0 gp.params.L =
          some (ctr, i, R, d) :=
      fun f hf => grindFrom_agrees 0 gp.params.L hz hf
    have hL : ctr < gp.params.L := by
      obtain ⟨f, hf⟩ := QueryCache.exists_agreesWithFn (spec := hashSpec core) c₂
      have := (grindStepPure_of_grindFromPure core f _ _ msg w.1 0 gp.params.L ctr i R d
        (hagree f hf)).2
      omega
    have hx : ∀ f : HashFns core, QueryCache.AgreesWithFn f c₂ →
        grindLangPure core f ⟨w.1, msg, SecretKeyCore.pk core sk, insts prep, ctr⟩ = true :=
      fun f hf => grindLangPure_of_grindFromPure core f _ _ msg w.1 ctr i R d (hagree f hf)
    have hacc := proveVerify_accepts core aSpec arg _ c₂ a (hc.mono hcw) hx
    rw [roInImpl_proveVerify_run] at hacc
    simp only [simulateQ_bind, StateT.run_bind] at hacc
    have hdead := evalDist_run'_dead_prefix (hashSpec := hashSpec core)
      ((simulateQ (roInImpl core aSpec) (proveVerify core aSpec arg
        ⟨w.1, msg, SecretKeyCore.pk core sk, insts prep, ctr⟩)).run a)
      (hitTail core sk prep (i, R, d) >>= fun t => KHW (some (t.1, prep.set i t.2))) c₂
    rw [roInImpl_proveVerify_run] at hdead
    simp only [bind_assoc, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind] at hdead
    simp only [hL, ↓reduceIte, bind_assoc, simulateQ_bind, StateT.run_bind]
    refine Eq.trans ?_ hdead
    refine evalDist_bind_congr_of_support _ _ _ fun p hp => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun q hq => ?_
    have hok : q.1.1 = true := hacc q ((mem_support_bind_iff _ _ _).2 ⟨p, hp, hq⟩)
    have hle : c₂ ≤ q.2 := (cache_le_of_mem core hp).trans (cache_le_of_mem core hq)
    have hloc : (simulateQ (Hrom core) (locateAt core
        ⟨w.1, msg, SecretKeyCore.pk core sk, insts prep, ctr⟩)).run q.2 =
        pure (some (i, R, d), q.2) := by
      simp only [locateAt, simulateQ_bind, StateT.run_bind,
        grindFrom_hit_step 0 gp.params.L hz rfl hle, pure_bind, simulateQ_pure, StateT.run_pure,
        Option.map_some]
    simp only [hok, ↓reduceIte, simulateQ_bind, StateT.run_bind, hloc, pure_bind, bind_assoc,
      simulateQ_pure, StateT.run_pure]
    refine evalDist_bind_congr_of_support _ _ _ fun t ht => ?_
    refine hK _ ?_ q.1.2 t.2 (hcw.trans (hle.trans (cache_le_of_mem core ht)))
    exact ⟨i, t.1.2, rfl, rfl⟩

/-! ### Signing a list of messages, and the experiments -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A program of the world with the argument's oracle, interpreted in the scheme's world: the
interpretation of a bind. -/
theorem roInImpl_bind_run {α β : Type} (x : OracleComp (romSpec core + aSpec) α)
    (f : α → OracleComp (romSpec core + aSpec) β) (a : aSpec.QueryCache) :
    (simulateQ (roInImpl core aSpec) (x >>= f)).run a =
      (simulateQ (roInImpl core aSpec) x).run a >>= fun p =>
        (simulateQ (roInImpl core aSpec) (f p.1)).run p.2 := by
  simp only [simulateQ_bind, StateT.run_bind]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
/-- `signAll` of the software-assisted scheme on a nonempty list, with the results of the
recursive call accessed by projections. -/
theorem signAllSW_cons (sk : SecretKeyCore core) (sst : SwState gp core) (hst : HwStateSW gp core)
    (msg : List Byte) (msgs : List (List Byte)) :
    (scheme core aSpec arg).signAll sk sst hst (msg :: msgs) =
      (scheme core aSpec arg).interact sk sst hst msg >>= fun r =>
        match r with
        | none => (scheme core aSpec arg).signAll sk sst hst msgs >>= fun x =>
            pure (none :: x.1, x.2)
        | some (σ, sst', pred, hst') =>
          (scheme core aSpec arg).signAll sk sst' hst' msgs >>= fun x =>
            pure (some (σ, pred) :: x.1, x.2) := by
  simp only [WSSHS.signAll]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨σ, sst', pred, hst'⟩
  · refine bind_congr fun x => ?_
    rcases x with ⟨rs, sst', hst'⟩
    rfl
  · refine bind_congr fun x => ?_
    rcases x with ⟨rs, sst'', hst''⟩
    rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y]
  [SampleableType (Bytes gp.params.m)] in
/-- `signAll` of the hardware-only scheme on a nonempty list, with the results of the recursive
call accessed by projections. -/
theorem signAllHW_cons (sk : SecretKeyCore core) (prep : HwState gp core) (msg : List Byte)
    (msgs : List (List Byte)) :
    (_root_.SphincsG.HW.scheme (m := OracleComp (romSpec core)) core).signAll sk prep (msg :: msgs) =
      signAndUpdate core sk prep msg >>= fun r =>
        match r with
        | none => (_root_.SphincsG.HW.scheme (m := OracleComp (romSpec core)) core).signAll sk prep
            msgs >>= fun x => pure (none :: x.1, x.2)
        | some (σ, hst') => (_root_.SphincsG.HW.scheme (m := OracleComp (romSpec core)) core).signAll
            sk hst' msgs >>= fun x => pure (some σ :: x.1, x.2) := by
  simp only [WSHS.signAll, scheme_signAndUpdate]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨σ, hst'⟩
  · refine bind_congr fun x => ?_
    rcases x with ⟨rs, hst'⟩
    rfl
  · refine bind_congr fun x => ?_
    rcases x with ⟨rs, hst''⟩
    rfl

/-- **Signing in the two schemes.** From the states of the invariant, signing a list of messages
by honest interactions of the software-assisted scheme has, for every function `K` of the
abort-free bit, from every argument table and every hash cache, the distribution of signing by
the hardware-only scheme. -/
theorem signAll_evalDist_eq (c₀ : (hashSpec core).QueryCache) (hc : CompleteFrom core aSpec arg c₀)
    (sk : SecretKeyCore core) :
    ∀ (msgs : List (List Byte)) (prep : HwState gp core) (K : Bool → Bool)
      (a : aSpec.QueryCache) (c : (hashSpec core).QueryCache), c₀ ≤ c →
      𝒟[(simulateQ (Hrom core) ((simulateQ (roInImpl core aSpec) ((scheme core aSpec arg).signAll
        sk ⟨SecretKeyCore.pk core sk, prep⟩ ⟨prep, none⟩ msgs)).run a >>= fun q =>
          (pure (K (q.1.1.all Option.isSome)) : OracleComp (romSpec core) Bool))).run' c] =
      𝒟[(simulateQ (Hrom core)
          ((_root_.SphincsG.HW.scheme (m := OracleComp (romSpec core)) core).signAll sk prep msgs >>=
            fun q => (pure (K (q.1.all Option.isSome)) : OracleComp (romSpec core) Bool))).run' c]
  | [], prep, K, a, c, _ => by
      simp only [WSSHS.signAll, WSHS.signAll, simulateQ_pure, StateT.run_pure, pure_bind,
        List.all_nil]
  | msg :: msgs, prep, K, a, c, hc₀ => by
      rw [signAllSW_cons, signAllHW_cons, roInImpl_bind_run]
      simp only [bind_assoc]
      refine interact_step core aSpec arg sk prep msg (β := Bool) _ _ a c (hc.mono hc₀) ?_
      intro r hr a' c' hcc'
      rcases r with _ | ⟨σ, sst', pred, hst'⟩
      · have := signAll_evalDist_eq c₀ hc sk msgs prep (fun b => K (false && b)) a' c'
          (hc₀.trans hcc')
        simpa only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, simulateQ_pure,
          StateT.run_pure, bind_assoc, pure_bind, List.all_cons, Option.isSome_none, projR,
          Option.map_none, Bool.false_and] using this
      · obtain ⟨i, fresh, rfl, rfl⟩ := hr
        have := signAll_evalDist_eq c₀ hc sk msgs (prep.set i fresh) K a' c' (hc₀.trans hcc')
        simpa only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, simulateQ_pure,
          StateT.run_pure, bind_assoc, pure_bind, List.all_cons, Option.isSome_some, projR,
          Option.map_some, Bool.true_and] using this

/-- **The abort-free experiments of the two schemes have the same distribution** under the lazy
random oracle from any cache `c`, with an argument system complete under `argRuntime core aSpec c`
(for `c = fullCache core f`: complete for the fixed hash functions `f`). -/
theorem abortFree_evalDist_eq (c : (hashSpec core).QueryCache)
    (hc : arg.Complete (grindLang core) (argRuntime core aSpec c)) (msgs : List (List Byte)) :
    𝒟[(simulateQ (argWorldImpl core aSpec)
        ((scheme core aSpec arg).abortFreeExperiment msgs)).run' (c, ∅)] =
      𝒟[(simulateQ (Hrom core)
        ((_root_.SphincsG.HW.scheme (m := OracleComp (romSpec core)) core).abortFreeExperiment
          msgs)).run' c] := by
  have hc' := completeFrom_of_complete core aSpec arg c hc
  rw [StateT.run'_eq, argWorldImpl_run, Functor.map_map]
  simp only [WSSHS.abortFreeExperiment, WSHS.abortFreeExperiment, SphincsG.SW.Proof.scheme_keygen,
    SphincsG.SW.Proof.scheme_hwBoot, scheme_swBoot, _root_.SphincsG.HW.Proof.scheme_keygen,
    _root_.SphincsG.HW.Proof.scheme_boot, hwBoot, swBoot, simulateQ_bind, StateT.run_bind,
    roInImpl_embed_run, bind_map_left, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure,
    StateT.run'_eq, map_bind]
  refine evalDist_bind_congr_of_support _ _ _ fun k hk => ?_
  have hpk := keygen_run_pk core c k hk
  refine evalDist_bind_congr_of_support _ _ _ fun b hb => ?_
  have := signAll_evalDist_eq core aSpec arg c hc' k.1.2 msgs b.1 id ∅ b.2
    ((cache_le_of_mem core hk).trans (cache_le_of_mem core hb))
  rw [hpk]
  simpa only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, simulateQ_pure,
    StateT.run_pure, bind_assoc, pure_bind, id_eq, map_pure] using this

/-- **The abort probability of the software-assisted scheme is that of the hardware-only
scheme**, under the lazy random oracle from any cache `c`, with an argument system complete under
`argRuntime core aSpec c`. -/
theorem abortProbability_eq_hw (c : (hashSpec core).QueryCache)
    (hc : arg.Complete (grindLang core) (argRuntime core aSpec c)) (msgs : List (List Byte)) :
    SphincsG.SW.Proof.abortProbability core aSpec arg c msgs =
      _root_.SphincsG.HW.Proof.abortProbability core c msgs := by
  rw [SphincsG.SW.Proof.abortProbability, _root_.SphincsG.HW.Proof.abortProbability,
    argRuntime_evalDist, ProbCompRuntime.rom_evalDist, abortFree_evalDist_eq core aSpec arg c hc]

/-- The abort-free experiment succeeds with probability one minus the abort probability. -/
theorem abortFree_true_eq (c : (hashSpec core).QueryCache) (msgs : List (List Byte)) :
    (argRuntime core aSpec c).evalDist ((scheme core aSpec arg).abortFreeExperiment msgs) {true} =
      1 - SphincsG.SW.Proof.abortProbability core aSpec arg c msgs := by
  rw [SphincsG.SW.Proof.abortProbability, argRuntime_evalDist, ← prEvent_eq_evalDist_singleton,
    ← prEvent_eq_evalDist_singleton, ← prEvent_not_eq_one_sub]
  exact prEvent_congr _ _ _ fun b => by cases b <;> simp

/-- **The correctness experiments of the two schemes succeed with the same probability**, under
the lazy random oracle from any cache `c`, with an argument system complete under
`argRuntime core aSpec c`: the software-assisted scheme with the argument's oracle a random
oracle, against the hardware-only scheme without it. -/
theorem correctnessExperiment_eq_hw (c : (hashSpec core).QueryCache)
    (hc : arg.Complete (grindLang core) (argRuntime core aSpec c)) (msgs : List (List Byte)) :
    (argRuntime core aSpec c).evalDist ((scheme core aSpec arg).correctnessExperiment msgs)
        {true} =
      (romRuntime core c).evalDist ((romScheme core).correctnessExperiment msgs) {true} := by
  rw [SphincsG.SW.Proof.correctnessExperiment_eq_abortFree, abortFree_true_eq,
    abortProbability_eq_hw core aSpec arg c hc]
  show _ = (ProbCompRuntime.rom (hashSpec core) c).evalDist
    ((_root_.SphincsG.HW.scheme core).correctnessExperiment msgs) {true}
  rw [_root_.SphincsG.HW.Proof.correctnessExperiment_eq_abortFree, Corr.abortFree_true_eq]

end SphincsG.SW.Proof
