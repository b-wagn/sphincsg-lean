import SphincsG.SW.Proof.Pure.Common
import SphincsG.HW.Proof.UnionBound

/-!
# The union bound (software-assisted): a forgery is an ITSR-GRCS win or a FORS-HT win

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

Port of the hardware-only `SphincsG.HW.Proof.UnionBound` to the three-oracle protocol. In the
fresh-seed joint game (`jointExperimentWSW`) every run that sets the forge bit also sets the
ITSR-GRCS bit or the FORS-HT bit, pointwise on the support of the joint game under the
random-oracle handler:

* `(R*, m*)` fresh in the ITSR transcript and covered: ITSR-GRCS win;
* `(R*, m*)` fresh and uncovered: `Uncovered` (the `ForsSign` log is the `(I, md)` projection of
  the transcript);
* `(R*, m*)` not fresh: the transcript entry's digest is the cached answer of `H_msg(R*, pk, m*)`,
  so the forgery has the same `(I*, md*)` as a returned signature; it differs from that
  signature, hence `Mismatch`.

The bookkeeping invariant `ubInv` is the hardware-only `Inv` with the prepared list `s.hst.prep`
in place of the hardware state: it is established by the first `Boot`, preserved trivially by
`Sig₀` (which only draws the seed and sets the pending session) and by the recording step
`Sig₁`. The generic random-oracle facts (`hmsgIdx`, `hmsg_eq`, `mem_support_randomOracle_run`,
`cache_le_of_mem`, `mem_support_hmsg_run`) are reused from the hardware-only development; only
what mentions the joint state, the handler or the software grind is re-proved here.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-! ### The slot lookup over an instance list -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- A hit of the slot lookup is a slot holding the requested instance. -/
theorem ubFindSlot_inst (Is : Instances gp) (I : ForsInstance gp.params.toParams)
    (j : Fin gp.params.B) (h : Is.findSlot I = some j) : Is[j] = I := by
  unfold Instances.findSlot at h
  have h' := congrArg (Option.map (Fin.cast Is.size_toArray.symm)) h
  rw [← Vector.findFinIdx?_toArray] at h'
  simp only [Option.map_some] at h'
  rw [Array.findFinIdx?_eq_some_iff] at h'
  simpa using h'.1

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The instance list of a prepared list, slotwise. -/
theorem ubInsts_getElem (hst : HwState gp core) (j : Fin gp.params.B) :
    (insts hst)[j] = hst[j].inst := by
  simp [insts]

/-! ### The invariant -/

/-- The record of one successful signing: the message, the returned signature and the digest. -/
abbrev ubRecord (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams)
    [GrindSeed core] :=
  List Byte × SignatureCore gp.params.toParams core × Bytes gp.params.toParams.m

/-- The bookkeeping invariant of the joint state relative to the hash cache, without the
prepared-list clause (which the first `Boot` establishes). -/
structure ubInv0 (pk : PublicKeyCore core) (s : JStateSW gp core)
    (c : (hashSpec core).QueryCache) : Prop where
  /-- `Q`, the ITSR transcript and the `ForsSign` log are projections of one list of records,
  and every record's hypertree signature was logged for its instance. -/
  records : ∃ L : List (ubRecord gp core),
    s.Q = L.map (fun r => (r.1, r.2.1)) ∧
    s.Qi = L.map (fun r => (r.2.1.randomness, hmsgInputOf core pk r.1, r.2.2)) ∧
    s.fs = L.map (fun r => ((splitDigest gp.params.toParams r.2.2).forsInstance,
      (splitDigest gp.params.toParams r.2.2).md, r.2.1.fors)) ∧
    ∀ r ∈ L, ((splitDigest gp.params.toParams r.2.2).forsInstance, r.2.1.hypertree) ∈ s.ht
  /-- Every transcript entry's digest is the cached answer of its `H_msg` query. -/
  cache : ∀ t ∈ s.Qi, c (hmsgIdx core t.1 t.2.1) = some t.2.2

/-- The full invariant: additionally every prepared slot was logged in `HtSign`. -/
structure ubInv (pk : PublicKeyCore core) (s : JStateSW gp core) (c : (hashSpec core).QueryCache) :
    Prop extends ubInv0 core pk s c where
  /-- Every prepared slot's hypertree signature was logged for its instance. -/
  prep_ht : ∀ j : Fin gp.params.B, (s.hst.prep[j].inst, s.hst.prep[j].htSig) ∈ s.ht

variable {core}

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
theorem ubInv0.mono {pk : PublicKeyCore core} {s : JStateSW gp core}
    {c c' : (hashSpec core).QueryCache} (h : ubInv0 core pk s c) (hc : c ≤ c') :
    ubInv0 core pk s c' :=
  ⟨h.records, fun t ht => hc (h.cache t ht)⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
theorem ubInv.mono {pk : PublicKeyCore core} {s : JStateSW gp core}
    {c c' : (hashSpec core).QueryCache} (h : ubInv core pk s c) (hc : c ≤ c') :
    ubInv core pk s c' :=
  ⟨h.toubInv0.mono hc, h.prep_ht⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] in
/-- The invariant holds initially up to the prepared-list clause. -/
theorem ubInv0_jInit (pk : PublicKeyCore core) (c : (hashSpec core).QueryCache) :
    ubInv0 core pk (jInitSW core) c :=
  ⟨⟨[], rfl, rfl, rfl, fun _ h => absurd h (List.not_mem_nil)⟩, fun _ h => absurd h List.not_mem_nil⟩

variable (core)

/-! ### Support facts about the software grind -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- A hit of the software grind is cached at its `H_msg` query and selects a slot holding its
instance. -/
theorem ubGrindFrom_support (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte)
    (W : core.W) :
    ∀ (ctr fuel : ℕ) (c : (hashSpec core).QueryCache)
      (z : Option (ℕ × Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) ×
        (hashSpec core).QueryCache),
      z ∈ support ((simulateQ (Hrom core) (SphincsG.grindFrom core pk Is msg W ctr fuel)).run c) →
      ∀ ctr' i R d, z.1 = some (ctr', i, R, d) →
        z.2 (hmsgIdx core R (hmsgInputOf core pk msg)) = some d ∧
          Is[i] = (splitDigest gp.params.toParams d).forsInstance
  | _, 0, c, z, hz => by
      simp only [SphincsG.grindFrom, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      intro ctr' i R d h
      simp at h
  | ctr, fuel + 1, c, z, hz => by
      intro ctr' i R d hiRd
      simp only [SphincsG.grindFrom, SphincsG.grindStep, bind_assoc, pure_bind, simulateQ_bind,
        StateT.run_bind] at hz
      obtain ⟨⟨R', c₁⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      obtain ⟨⟨d', c₂⟩, hd, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have hd' := mem_support_hmsg_run core hd
      rcases hslot : Is.findSlot (splitDigest gp.params.toParams d').forsInstance with _ | j
      · simp only [hslot] at hz
        exact ubGrindFrom_support pk Is msg W (ctr + 1) fuel c₂ z hz ctr' i R d hiRd
      · simp only [hslot, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        simp only [Option.some.injEq, Prod.mk.injEq] at hiRd
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hiRd
        exact ⟨hd'.1, ubFindSlot_inst Is _ _ hslot⟩

/-! ### The joint handler under the random-oracle handler -/

/-- The joint handler composed with the random-oracle handler, on the joint state paired with
the hash cache. -/
noncomputable abbrev ubK (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (JStateSW gp core × (hashSpec core).QueryCache) ProbComp) :=
  QueryImpl.flattenStateT
    (composeStateT ((romSpec core).passthrough + jImplWSW core arg pk sk) (Hrom core))

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem ubK_run (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : JStateSW gp core)
    (c : (hashSpec core).QueryCache) :
    (ubK core arg pk sk t).run (s, c) =
      (fun p : (_ × JStateSW gp core) × (hashSpec core).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (Hrom core)
          ((((romSpec core).passthrough + jImplWSW core arg pk sk) t).run s)).run c := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [DecidableEq core.Y] in
/-- The invariant ignores the seed table. -/
theorem ubInv.seedUpd {pk : PublicKeyCore core} {s : JStateSW gp core}
    {c : (hashSpec core).QueryCache} (h : ubInv core pk s c) (Opt : core.Opt) (msg : List Byte)
    (W : core.W) : ubInv core pk (seedUpdSW core s Opt msg W) c :=
  ⟨⟨by simpa using h.records, by simpa using h.cache⟩, by simpa using h.prep_ht⟩

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The pre-signing fold of `Boot`: the other components are untouched, the `HtSign` log grows
and receives every prepared pair. -/
theorem ubBootFold_support (sk : SecretKeyCore core) :
    ∀ {n : ℕ} (Isf : Fin n → ForsInstance gp.params.toParams) (s : JStateSW gp core)
      (c : (hashSpec core).QueryCache)
      (z : (Vector (GeneralHypertree.Signature gp.slh core) n × JStateSW gp core) ×
        (hashSpec core).QueryCache),
      z ∈ support ((simulateQ (Hrom core) ((Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk (Isf i))
        modify fun s => { s with ht := s.ht ++ [(Isf i, σ)] }
        pure σ : StateT (JStateSW gp core) (OracleComp (romSpec core)) _)).run s)).run c) →
      projHtSW core z.1.2 = projHtSW core s ∧ (∀ e ∈ s.ht, e ∈ z.1.2.ht) ∧
        ∀ i, (Isf i, z.1.1[i]) ∈ z.1.2.ht
  | 0, Isf, s, c, z, hz => by
      simp only [Vector.ofFnM_zero, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at hz
      subst hz
      exact ⟨rfl, fun _ h => h, fun i => i.elim0⟩
  | n + 1, Isf, s, c, z, hz => by
      rw [Vector.ofFnM_succ'] at hz
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
        pure_bind, simulateQ_bind, simulateQ_pure] at hz
      obtain ⟨⟨σ, c₁⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      obtain ⟨⟨⟨σs, s₂⟩, c₂⟩, hrec, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      obtain ⟨h₁, h₂, h₃⟩ := ubBootFold_support sk (fun i => Isf i.succ) _ c₁ _ hrec
      simp only [mem_support_pure_iff] at hz
      subst hz
      simp only [projHtSW] at h₁ ⊢
      refine ⟨h₁, fun e he => h₂ e (List.mem_append_left _ he), fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · have := h₂ (Isf 0, σ) (List.mem_append_right _ (List.mem_singleton.2 rfl))
        simpa using this
      · simpa using h₃ j

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The `Boot` step establishes the invariant. -/
theorem ub_boot_step_inv (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (s : JStateSW gp core)
    (c : (hashSpec core).QueryCache) (h : ubInv0 core pk s c)
    (z : (HwState gp core × HwStateSW gp core) × JStateSW gp core × (hashSpec core).QueryCache)
    (hz : z ∈ support ((ubK core arg pk sk (.inr (.inl ()))).run (s, c))) :
    ubInv core pk z.2.1 z.2.2 := by
  rw [ubK_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hle := cache_le_of_mem core hw
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplWSW, jImplWithSW] at hw
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
    pure_bind, simulateQ_bind, simulateQ_pure] at hw
  obtain ⟨⟨Is, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
  obtain ⟨⟨⟨σs, s₂⟩, c₂⟩, hfold, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
  obtain ⟨h₁, h₂, h₃⟩ := ubBootFold_support core sk (fun i => Is[i]) s c₁ _ hfold
  simp only [mem_support_pure_iff] at hw
  subst hw
  simp only [projHtSW, Prod.mk.injEq] at h₁
  obtain ⟨-, hQ, hf, hQi, hfs⟩ := h₁
  obtain ⟨L, hLQ, hLQi, hLfs, hLht⟩ := h.records
  refine ⟨⟨⟨L, ?_, ?_, ?_, fun r hr => h₂ _ (hLht r hr)⟩, fun t ht => hle ?_⟩, fun j => ?_⟩
  · simpa [hQ] using hLQ
  · simpa [hQi] using hLQi
  · simpa [hfs] using hLfs
  · exact h.cache t (by simpa [hQi] using ht)
  · simpa using h₃ j

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Ambient queries leave the joint state untouched. -/
theorem ub_amb_step_inv (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core).Domain) (s : JStateSW gp core) (c : (hashSpec core).QueryCache)
    (h : ubInv core pk s c)
    (z : (romSpec core).Range t × JStateSW gp core × (hashSpec core).QueryCache)
    (hz : z ∈ support ((ubK core arg pk sk (.inl t)).run (s, c))) : ubInv core pk z.2.1 z.2.2 := by
  rw [ubK_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hle := cache_le_of_mem core hw
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT', liftM_self, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure] at hw
  obtain ⟨⟨x, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
  simp only [mem_support_pure_iff] at hw
  subst hw
  exact h.mono hle

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The `Sig₀` step preserves the invariant: it only draws the seed and sets the pending
session. -/
theorem ub_sig0_step_inv (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JStateSW gp core) (c : (hashSpec core).QueryCache) (h : ubInv core pk s c)
    (z : Option (core.W × HwStateSW gp core) × JStateSW gp core × (hashSpec core).QueryCache)
    (hz : z ∈ support ((ubK core arg pk sk (.inr (.inr (.inl msg)))).run (s, c))) :
    ubInv core pk z.2.1 z.2.2 := by
  rw [ubK_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hle := cache_le_of_mem core hw
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplWSW, jImplWithSW,
    jSeedWSW] at hw
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
  rcases hp : s.hst.pending with _ | ⟨m, W₀⟩
  · simp only [hp, StateT.run_bind, StateT.run_lift, StateT.run_mk, StateT.run_modify,
      StateT.run_get, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure] at hw
    obtain ⟨⟨Opt, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    obtain ⟨⟨W, c₂⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    simp only [mem_support_pure_iff] at hw
    subst hw
    have h' := ubInv.seedUpd core (h.mono hle) Opt msg W
    exact ⟨⟨by simpa using h'.records, fun t ht => h'.cache t (by simpa using ht)⟩,
      by simpa using h'.prep_ht⟩
  · simp only [hp, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at hw
    subst hw
    exact h.mono hle

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The `Sig₁` step (the recording step) preserves the invariant. -/
theorem ub_sig1_step_inv (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (p₂ : ℕ × Pf)
    (s : JStateSW gp core) (c : (hashSpec core).QueryCache) (h : ubInv core pk s c)
    (z : Option (Msg₃ gp core × HwStateSW gp core) × JStateSW gp core × (hashSpec core).QueryCache)
    (hz : z ∈ support ((ubK core arg pk sk (.inr (.inr (.inr p₂)))).run (s, c))) :
    ubInv core pk z.2.1 z.2.2 := by
  obtain ⟨ctr, π⟩ := p₂
  rw [ubK_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hle := cache_le_of_mem core hw
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplWSW, jImplWithSW] at hw
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
  rcases hp : s.hst.pending with _ | ⟨m, W⟩
  · simp only [hp, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at hw
    subst hw
    exact h.mono hle
  · by_cases hc : ctr < gp.params.L
    · by_cases hv : arg.verify ⟨W, m, pk, insts s.hst.prep, ctr⟩ π
      · simp only [hp, hc, hv, ite_true, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
          simulateQ_bind] at hw
        obtain ⟨⟨hit, c₃⟩, hgrind, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
        rcases hit with _ | ⟨ctr', i, R, digest⟩
        · simp only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at hw
          subst hw
          exact h.mono hle
        · have hg := ubGrindFrom_support core pk (insts s.hst.prep) m W 0 gp.params.L c
            (some (ctr', i, R, digest), c₃) hgrind ctr' i R digest rfl
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
            bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure] at hw
          obtain ⟨⟨I', c₄⟩, hI, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
          obtain ⟨⟨forsSig, c₅⟩, hF, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
          obtain ⟨⟨σHT', c₆⟩, hHT, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
          have hle₃₆ : c₃ ≤ c₆ :=
            (cache_le_of_mem core hI).trans
              ((cache_le_of_mem core hF).trans (cache_le_of_mem core hHT))
          simp only [mem_support_pure_iff] at hw
          subst hw
          obtain ⟨L, hLQ, hLQi, hLfs, hLht⟩ := h.records
          refine ⟨⟨⟨L ++ [(m, ⟨R, forsSig, s.hst.prep[i].htSig⟩, digest)], ?_, ?_, ?_, ?_⟩, ?_⟩,
            ?_⟩
          · simp [hLQ]
          · simp [hLQi]
          · simp [hLfs]
          · intro r hr
            rcases List.mem_append.1 hr with hr | hr
            · exact List.mem_append_left _ (hLht r hr)
            · rw [List.mem_singleton] at hr
              subst hr
              refine List.mem_append_left _ ?_
              have := h.prep_ht i
              rwa [← ubInsts_getElem, hg.2] at this
          · intro t ht
            rcases List.mem_append.1 ht with ht | ht
            · exact hle (h.cache t ht)
            · rw [List.mem_singleton] at ht
              subst ht
              exact hle₃₆ hg.1
          · intro j
            by_cases hij : (i : ℕ) = (j : ℕ)
            · have hj : (s.hst.prep.set i ⟨I', σHT'⟩)[j] = ⟨I', σHT'⟩ := by
                simp [Fin.getElem_fin, hij]
              simp only [hj]
              exact List.mem_append_right _ (List.mem_singleton.2 rfl)
            · have hj : (s.hst.prep.set i ⟨I', σHT'⟩)[j] = s.hst.prep[j] := by
                simp [Fin.getElem_fin, Vector.getElem_set_ne, hij]
              simp only [hj]
              exact List.mem_append_left _ (h.prep_ht j)
      · simp only [hp, hc, hv, ite_true, Bool.false_eq_true, ite_false, StateT.run_pure,
          simulateQ_pure, mem_support_pure_iff] at hw
        subst hw
        exact h.mono hle
    · simp only [hp, hc, ite_false, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at hw
      subst hw
      exact h.mono hle

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Every query of the composed handler preserves the invariant. -/
theorem ubK_preservesInv (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl.PreservesInv (ubK core arg pk sk) (fun p => ubInv core pk p.1 p.2) := by
  intro t p hp z hz
  rcases t with t | ⟨⟩ | msg | p₂
  · exact ub_amb_step_inv core arg pk sk t p.1 p.2 hp z hz
  · exact ub_boot_step_inv core arg pk sk p.1 p.2 hp.toubInv0 z hz
  · exact ub_sig0_step_inv core arg pk sk msg p.1 p.2 hp z hz
  · exact ub_sig1_step_inv core arg pk sk p₂ p.1 p.2 hp z hz

/-! ### The case analysis -/

omit [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.toParams.m)] in
/-- **Pointwise case analysis.** Under the invariant, with the forgery's digest cached, the
forge bit implies the ITSR-GRCS bit or the FORS-HT bit. -/
theorem winBits_forge_imp (pk : PublicKeyCore core) (s : JStateSW gp core)
    (c : (hashSpec core).QueryCache) (msg : List Byte) (σ : SignatureCore gp.params.toParams core)
    (digest : Bytes gp.params.toParams.m) (v : Bool) (hinv : ubInv core pk s c)
    (hc : c (hmsgIdx core σ.randomness (hmsgInputOf core pk msg)) = some digest)
    (h : (winBitsSW core pk s msg σ digest v).1 = true) :
    (winBitsSW core pk s msg σ digest v).2.1 = true ∨
      (winBitsSW core pk s msg σ digest v).2.2 = true := by
  simp only [winBitsSW, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Bool.or_eq_true] at h ⊢
  obtain ⟨hfresh, hv⟩ := h
  obtain ⟨L, hQ, hQi, hfs, hht⟩ := hinv.records
  by_cases hpair : ∀ t ∈ s.Qi, (t.1, t.2.1) ≠ (σ.randomness, hmsgInputOf core pk msg)
  · by_cases hcov : ITSRGRC.Covered (hmsgProblem core) s.Qi digest
    · exact Or.inl ⟨hpair, hcov⟩
    · refine Or.inr ⟨Or.inl ?_, hv⟩
      simp only [ITSRGRC.Covered, hmsgProblem_leaves, hmsgProblem_inst,
        digestLeaves, List.mem_map, List.mem_finRange, true_and, not_forall, not_exists,
        not_and] at hcov
      obtain ⟨l, ⟨j, rfl⟩, hnot⟩ := hcov
      refine ⟨j, fun q hq hqI => ?_⟩
      rw [hfs, List.map_map] at hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      have := hnot (r.2.1.randomness, hmsgInputOf core pk r.1, r.2.2)
        (by rw [hQi]; exact List.mem_map_of_mem hr) (by simpa using hqI) j
      simpa [ForsHt.leafOf] using this
  · push Not at hpair
    obtain ⟨t, ht, hteq⟩ := hpair
    rw [hQi] at ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    simp only [Prod.mk.injEq, hmsgInputOf, true_and] at hteq
    obtain ⟨hR, hmsg⟩ := hteq
    have hcache := hinv.cache _ (by rw [hQi]; exact List.mem_map_of_mem hr)
    simp only at hcache
    rw [hR, hmsg, hc] at hcache
    have hdig : digest = r.2.2 := Option.some.inj hcache
    subst hdig
    have hne : σ ≠ r.2.1 := by
      intro hσ
      apply hfresh
      rw [hQ]
      exact List.mem_map.2 ⟨r, hr, by rw [hmsg, hσ]⟩
    refine Or.inr ⟨Or.inr ?_, hv⟩
    by_cases hF : r.2.1.fors = σ.fors
    · refine Or.inr ⟨_, hht r hr, rfl, ?_⟩
      intro hHT
      apply hne
      rcases hσ' : r.2.1 with ⟨a, b, d⟩
      rw [hσ'] at hR hF hHT
      cases σ
      simp only at hR hF hHT
      simp [hR, hF, hHT]
    · exact Or.inl ⟨_, by rw [hfs]; exact List.mem_map_of_mem hr, rfl, rfl, hF⟩

/-- **The forge bit implies the ITSR-GRCS bit or the FORS-HT bit** on the support of the joint
game under the random-oracle handler. -/
theorem forge_imp (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (cini : (hashSpec core).QueryCache) :
    ∀ b ∈ support ((simulateQ (Hrom core) (jointExperimentWSW core arg adv)).run' cini),
      b.1 = true → b.2.1 = true ∨ b.2.2 = true := by
  intro b hb hforge
  unfold jointExperimentWSW jointExperimentWithSW at hb
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, support_map] at hb
  obtain ⟨⟨b', cfin⟩, hb, hbeq⟩ := hb
  simp only at hbeq
  subst hbeq
  obtain ⟨⟨⟨pk, sk⟩, c₀⟩, -, hb⟩ := (mem_support_bind_iff _ _ _).1 hb
  obtain ⟨⟨⟨⟨msg, σ⟩, s⟩, c₁⟩, hrun, hb⟩ := (mem_support_bind_iff _ _ _).1 hb
  obtain ⟨⟨digest, c₂⟩, hd, hb⟩ := (mem_support_bind_iff _ _ _).1 hb
  obtain ⟨⟨v, c₃⟩, -, hb⟩ := (mem_support_bind_iff _ _ _).1 hb
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hinv : ubInv core pk s c₁ := by
    rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, support_map] at hrun
    obtain ⟨⟨out, s', c'⟩, hrun, heq⟩ := hrun
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨-, hs⟩, rfl⟩ := heq
    rw [← hs]
    simp only [withBootPure, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hrun
    obtain ⟨⟨⟨bm, hst₀⟩, s₁, c₁'⟩, hboot, hmain⟩ := (mem_support_bind_iff _ _ _).1 hrun
    have hinv₁ :=
      ub_boot_step_inv core arg pk sk (jInitSW core) c₀ (ubInv0_jInit pk c₀) _ hboot
    exact OracleComp.simulateQ_run_preservesInv (ubK core arg pk sk)
      (fun p => ubInv core pk p.1 p.2) (ubK_preservesInv core arg pk sk) (adv.main pk bm hst₀)
      (s₁, c₁') hinv₁ _ hmain
  have hd' := mem_support_hmsg_run core hd
  exact winBits_forge_imp core pk s c₂ msg σ digest v (hinv.mono hd'.2) hd'.1 hforge

open MeasureTheory in
/-- **Union bound** (fresh-seed joint game, software-assisted). -/
theorem jointForge_le (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (cini : (hashSpec core).QueryCache) :
    (romRuntime core cini).evalDist (jointExperimentWSW core arg adv) {b | b.1 = true} ≤
      (romRuntime core cini).evalDist (jointExperimentWSW core arg adv) {b | b.2.1 = true} +
      (romRuntime core cini).evalDist (jointExperimentWSW core arg adv) {b | b.2.2 = true} := by
  unfold romRuntime
  rw [ProbCompRuntime.rom_evalDist, ← prEvent_eq_evalDist_of_discrete,
    ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
  refine (prEvent_mono_of_support _ _ _ ?_).trans (prEvent_or_le _ _ _)
  intro b hb h
  exact forge_imp core arg adv cini b hb h

end SphincsG.SW.Proof
