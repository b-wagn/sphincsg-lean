import SphincsG.HW.Proof.PrfHop

/-!
# The union bound: a forgery is an ITSR-GRC win or a FORS-HT win

In the fresh-seed joint game (`jointExperimentW`) every run that sets the forge bit also sets the
ITSR-GRC bit or the FORS-HT bit. This is the case analysis of `Proof/Decomposition.lean`, carried out pointwise on the
support of the joint game under the random-oracle handler:

* `(R*, m*)` fresh in the ITSR transcript and covered: ITSR-GRC win;
* `(R*, m*)` fresh and uncovered: `Uncovered` (the `ForsSign` log is the `(I, md)` projection of
  the transcript);
* `(R*, m*)` not fresh: the transcript entry's digest is the cached answer of `H_msg(R*, pk, m*)`,
  so the forgery has the same `(I*, md*)` as a returned signature; it differs from that
  signature, hence `Mismatch`.

The bookkeeping facts used are collected in the invariant `Inv`, which is established by the
first `Boot` and preserved by every query; the cache clause is what ties the transcript to the
random oracle.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.Proof

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Query normal forms and the slot lookup -/

/-- The cache index of the query `H_msg(R, pk.seed, pk.root, m)`. -/
abbrev hmsgIdx (R : core.Y) (M : HmsgInput core) : (hashSpec core).Domain :=
  .inl (.hmsg R M.1 M.2.1 M.2.2)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H_msg` as a primitive query of the scheme's world. -/
theorem hmsg_eq (R : core.Y) (s : core.PkSeed) (t : core.Y) (msg : List Byte) :
    (PublicHash.hmsg core R s t msg : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (hmsgIdx core R (s, t, msg)))) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A hit of the slot lookup is a slot holding the requested instance. -/
theorem findSlot_inst (hst : HwState gp core) (I : ForsInstance gp.params.toParams)
    (i : Fin gp.params.B) (h : hst.findSlot I = some i) : hst[i].inst = I := by
  unfold HwState.findSlot at h
  have h' := congrArg (Option.map (Fin.cast (hst.map Prepared.inst).size_toArray.symm)) h
  rw [← Vector.findFinIdx?_toArray] at h'
  simp only [Option.map_some] at h'
  rw [Array.findFinIdx?_eq_some_iff] at h'
  simpa using h'.1

/-! ### The invariant -/

/-- The record of one successful signing: the message, the returned signature and the digest. -/
abbrev Record (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  List Byte × SignatureCore gp.params.toParams core × Bytes gp.params.toParams.m

/-- The bookkeeping invariant of the joint state relative to the hash cache, without the
hardware-state clause (which the first `Boot` establishes). -/
structure Inv0 (pk : PublicKeyCore core) (s : JState gp core) (c : (hashSpec core).QueryCache) :
    Prop where
  /-- `Q`, the ITSR transcript and the `ForsSign` log are projections of one list of records,
  and every record's hypertree signature was logged for its instance. -/
  records : ∃ L : List (Record gp core),
    s.Q = L.map (fun r => (r.1, r.2.1)) ∧
    s.Qi = L.map (fun r => (r.2.1.randomness, hmsgInputOf core pk r.1, r.2.2)) ∧
    s.fs = L.map (fun r => ((splitDigest gp.params.toParams r.2.2).forsInstance,
      (splitDigest gp.params.toParams r.2.2).md, r.2.1.fors)) ∧
    ∀ r ∈ L, ((splitDigest gp.params.toParams r.2.2).forsInstance, r.2.1.hypertree) ∈ s.ht
  /-- Every transcript entry's digest is the cached answer of its `H_msg` query. -/
  cache : ∀ t ∈ s.Qi, c (hmsgIdx core t.1 t.2.1) = some t.2.2

/-- The full invariant: additionally every prepared hardware slot was logged in `HtSign`. -/
structure Inv (pk : PublicKeyCore core) (s : JState gp core) (c : (hashSpec core).QueryCache) :
    Prop extends Inv0 core pk s c where
  /-- Every slot's hypertree signature was logged for its instance. -/
  hst_ht : ∀ j : Fin gp.params.B, (s.hst[j].inst, s.hst[j].htSig) ∈ s.ht

variable {core}

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Inv0.mono {pk : PublicKeyCore core} {s : JState gp core} {c c' : (hashSpec core).QueryCache}
    (h : Inv0 core pk s c) (hc : c ≤ c') : Inv0 core pk s c' :=
  ⟨h.records, fun t ht => hc (h.cache t ht)⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Inv.mono {pk : PublicKeyCore core} {s : JState gp core} {c c' : (hashSpec core).QueryCache}
    (h : Inv core pk s c) (hc : c ≤ c') : Inv core pk s c' :=
  ⟨h.toInv0.mono hc, h.hst_ht⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] in
/-- The invariant holds initially up to the hardware-state clause. -/
theorem inv0_jInit (pk : PublicKeyCore core) (c : (hashSpec core).QueryCache) :
    Inv0 core pk (jInit core) c :=
  ⟨⟨[], rfl, rfl, rfl, fun _ h => absurd h (List.not_mem_nil)⟩, fun _ h => absurd h List.not_mem_nil⟩

variable (core)

/-! ### Support facts about the random-oracle handler -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- One random-oracle query returns the value cached afterwards and only extends the cache. -/
theorem mem_support_randomOracle_run {t : (hashSpec core).Domain} {c : (hashSpec core).QueryCache}
    {z : (hashSpec core).Range t × (hashSpec core).QueryCache}
    (hz : z ∈ support (((hashSpec core).randomOracle t).run c)) : z.2 t = some z.1 ∧ c ≤ z.2 := by
  rw [randomOracle.run_eq] at hz
  split at hz
  · rename_i u hu
    rw [mem_support_pure_iff] at hz
    subst hz
    exact ⟨hu, le_rfl⟩
  · rename_i hnone
    obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz
    subst hz
    exact ⟨QueryCache.cacheQuery_self _ _ _, QueryCache.le_cacheQuery _ hnone⟩

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Any program only extends the cache. -/
theorem cache_le_of_mem {α : Type} {oa : OracleComp (romSpec core) α}
    {c : (hashSpec core).QueryCache} {z : α × (hashSpec core).QueryCache}
    (hz : z ∈ support ((simulateQ (Hrom core) oa).run c)) : c ≤ z.2 :=
  OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl oa hz

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- An `H_msg` query returns the value cached afterwards. -/
theorem mem_support_hmsg_run {R : core.Y} {s : core.PkSeed} {t : core.Y} {msg : List Byte}
    {c : (hashSpec core).QueryCache} {z : Bytes gp.params.toParams.m × (hashSpec core).QueryCache}
    (hz : z ∈ support ((simulateQ (Hrom core)
      (PublicHash.hmsg core R s t msg : OracleComp (romSpec core) _)).run c)) :
    z.2 (hmsgIdx core R (s, t, msg)) = some z.1 ∧ c ≤ z.2 := by
  rw [hmsg_eq, simulateQ_spec_query] at hz
  exact mem_support_randomOracle_run core hz

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- A hit of `Grind` is cached at its `H_msg` query and selects a slot holding its instance. -/
theorem grindFrom_support (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) :
    ∀ (ctr fuel : ℕ) (c : (hashSpec core).QueryCache)
      (z : Option (Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) ×
        (hashSpec core).QueryCache),
      z ∈ support ((simulateQ (Hrom core) (grindFrom core pk hst msg W ctr fuel)).run c) →
      ∀ i R d, z.1 = some (i, R, d) →
        z.2 (hmsgIdx core R (hmsgInputOf core pk msg)) = some d ∧
          hst[i].inst = (splitDigest gp.params.toParams d).forsInstance
  | _, 0, c, z, hz => by
      simp only [grindFrom, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      intro i R d h
      simp at h
  | ctr, fuel + 1, c, z, hz => by
      intro i R d hiRd
      simp only [grindFrom, grindStep, bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind] at hz
      obtain ⟨⟨R', c₁⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      obtain ⟨⟨d', c₂⟩, hd, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have hd' := mem_support_hmsg_run core hd
      rcases hslot : hst.findSlot (splitDigest gp.params.toParams d').forsInstance with _ | j
      · simp only [hslot] at hz
        exact grindFrom_support pk hst msg W (ctr + 1) fuel c₂ z hz i R d hiRd
      · simp only [hslot, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        simp only [Option.some.injEq, Prod.mk.injEq] at hiRd
        obtain ⟨rfl, rfl, rfl⟩ := hiRd
        exact ⟨hd'.1, findSlot_inst core hst _ _ hslot⟩


/-! ### The joint handler under the random-oracle handler -/

/-- The joint handler composed with the random-oracle handler, on the joint state paired with
the hash cache. -/
noncomputable abbrev K (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpec' core)
      (StateT (JState gp core × (hashSpec core).QueryCache) ProbComp) :=
  QueryImpl.flattenStateT (composeStateT (jHandlerW core pk sk) (Hrom core))

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem K_run (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpec' core).Domain) (s : JState gp core)
    (c : (hashSpec core).QueryCache) :
    (K core pk sk t).run (s, c) =
      (fun p : (_ × JState gp core) × (hashSpec core).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (Hrom core) ((jHandlerW core pk sk t).run s)).run c := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] in
/-- The invariant ignores the seed table. -/
theorem Inv.seedUpd {pk : PublicKeyCore core} {s : JState gp core} {c : (hashSpec core).QueryCache}
    (h : Inv core pk s c) (Opt : core.Opt) (msg : List Byte) (W : core.W) :
    Inv core pk (seedUpd core s Opt msg W) c :=
  ⟨⟨by simpa using h.records, by simpa using h.cache⟩, by simpa using h.hst_ht⟩

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The pre-signing fold of `Boot`: the other components are untouched, the `HtSign` log grows
and receives every prepared pair. -/
theorem jBootFold_support (sk : SecretKeyCore core) :
    ∀ {n : ℕ} (Isf : Fin n → ForsInstance gp.params.toParams) (s : JState gp core)
      (c : (hashSpec core).QueryCache)
      (z : (Vector (GeneralHypertree.Signature gp.slh core) n × JState gp core) ×
        (hashSpec core).QueryCache),
      z ∈ support ((simulateQ (Hrom core) ((Vector.ofFnM fun i => (do
        let σ ← StateT.lift (htSign core sk (Isf i))
        modify fun s => { s with ht := s.ht ++ [(Isf i, σ)] }
        pure σ : StateT (JState gp core) (OracleComp (romSpec core)) _)).run s)).run c) →
      projHt core z.1.2 = projHt core s ∧ (∀ e ∈ s.ht, e ∈ z.1.2.ht) ∧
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
      obtain ⟨h₁, h₂, h₃⟩ := jBootFold_support sk (fun i => Isf i.succ) _ c₁ _ hrec
      simp only [mem_support_pure_iff] at hz
      subst hz
      simp only [projHt] at h₁ ⊢
      refine ⟨h₁, fun e he => h₂ e (List.mem_append_left _ he), fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · have := h₂ (Isf 0, σ) (List.mem_append_right _ (List.mem_singleton.2 rfl))
        simpa using this
      · simpa using h₃ j

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The `Boot` step establishes the invariant. -/
theorem boot_step_inv (pk : PublicKeyCore core) (sk : SecretKeyCore core) (s : JState gp core)
    (c : (hashSpec core).QueryCache) (h : Inv0 core pk s c)
    (z : HwState gp core × JState gp core × (hashSpec core).QueryCache)
    (hz : z ∈ support ((K core pk sk (.inr (.inl ()))).run (s, c))) : Inv core pk z.2.1 z.2.2 := by
  rw [K_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hle := cache_le_of_mem core hw
  simp only [jHandlerW, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplW, jImplWith] at hw
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
    pure_bind, simulateQ_bind, simulateQ_pure] at hw
  obtain ⟨⟨Is, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
  obtain ⟨⟨⟨σs, s₂⟩, c₂⟩, hfold, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
  obtain ⟨h₁, h₂, h₃⟩ := jBootFold_support core sk (fun i => Is[i]) s c₁ _ hfold
  simp only [mem_support_pure_iff] at hw
  subst hw
  simp only [projHt, Prod.mk.injEq] at h₁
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
theorem amb_step_inv (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core).Domain) (s : JState gp core) (c : (hashSpec core).QueryCache)
    (h : Inv core pk s c) (z : (romSpec core).Range t × JState gp core × (hashSpec core).QueryCache)
    (hz : z ∈ support ((K core pk sk (.inl t)).run (s, c))) : Inv core pk z.2.1 z.2.2 := by
  rw [K_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hle := cache_le_of_mem core hw
  simp only [jHandlerW, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT', liftM_self, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure] at hw
  obtain ⟨⟨x, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
  simp only [mem_support_pure_iff] at hw
  subst hw
  exact h.mono hle

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The `SigUpd` step preserves the invariant. -/
theorem sig_step_inv (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte)
    (s : JState gp core) (c : (hashSpec core).QueryCache) (h : Inv core pk s c)
    (z : (Option (SignatureCore gp.params.toParams core) × HwState gp core) × JState gp core ×
      (hashSpec core).QueryCache)
    (hz : z ∈ support ((K core pk sk (.inr (.inr msg))).run (s, c))) : Inv core pk z.2.1 z.2.2 := by
  rw [K_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hle := cache_le_of_mem core hw
  simp only [jHandlerW, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, jImplW, jImplWith,
    jSeedW] at hw
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_mk, StateT.run_get,bind_assoc, pure_bind, simulateQ_bind,seedUpd_hst] at hw
  obtain ⟨⟨Opt, c₁⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
  obtain ⟨⟨W, c₂⟩, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
  obtain ⟨⟨hit, c₃⟩, hgrind, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
  rcases hit with _ | ⟨i, R, digest⟩
  · simp only at hw
    subst hw
    exact Inv.seedUpd core (h.mono hle) Opt msg W
  · have hg := grindFrom_support core pk s.hst msg W 0 gp.params.L c₂ (some (i, R, digest), c₃)
      hgrind i R digest rfl
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
      pure_bind, simulateQ_bind, simulateQ_pure] at hw
    obtain ⟨⟨I', c₄⟩, hI, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    obtain ⟨⟨forsSig, c₅⟩, hF, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    obtain ⟨⟨σHT', c₆⟩, hHT, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
    have hle₃₆ : c₃ ≤ c₆ :=
      (cache_le_of_mem core hI).trans ((cache_le_of_mem core hF).trans (cache_le_of_mem core hHT))
    simp only [mem_support_pure_iff] at hw
    subst hw
    simp only [seedUpd_Q, seedUpd_Qi, seedUpd_ht, seedUpd_fs]
    obtain ⟨L, hLQ, hLQi, hLfs, hLht⟩ := h.records
    refine ⟨⟨⟨L ++ [(msg, ⟨R, forsSig, s.hst[i].htSig⟩, digest)], ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · simp [hLQ]
    · simp [hLQi]
    · simp [hLfs]
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact List.mem_append_left _ (hLht r hr)
      · rw [List.mem_singleton] at hr
        subst hr
        refine List.mem_append_left _ ?_
        have := h.hst_ht i
        rwa [hg.2] at this
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact hle (h.cache t ht)
      · rw [List.mem_singleton] at ht
        subst ht
        exact hle₃₆ hg.1
    · intro j
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hj : (s.hst.set i ⟨I', σHT'⟩)[j] = ⟨I', σHT'⟩ := by
          simp [Fin.getElem_fin, hij]
        rw [hj]
        exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      · have hj : (s.hst.set i ⟨I', σHT'⟩)[j] = s.hst[j] := by
          simp [Fin.getElem_fin, Vector.getElem_set_ne, hij]
        rw [hj]
        exact List.mem_append_left _ (h.hst_ht j)

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Every query of the composed handler preserves the invariant. -/
theorem K_preservesInv (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl.PreservesInv (K core pk sk) (fun p => Inv core pk p.1 p.2) := by
  intro t p hp z hz
  rcases t with t | ⟨⟩ | msg
  · exact amb_step_inv core pk sk t p.1 p.2 hp z hz
  · exact boot_step_inv core pk sk p.1 p.2 hp.toInv0 z hz
  · exact sig_step_inv core pk sk msg p.1 p.2 hp z hz

/-! ### The case analysis -/

omit [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] in
/-- **Pointwise case analysis.** Under the invariant, with the forgery's digest cached, the
forge bit implies the ITSR-GRC bit or the FORS-HT bit. -/
theorem winBits_forge_imp (pk : PublicKeyCore core) (s : JState gp core)
    (c : (hashSpec core).QueryCache) (msg : List Byte) (σ : SignatureCore gp.params.toParams core)
    (digest : Bytes gp.params.toParams.m) (v : Bool) (hinv : Inv core pk s c)
    (hc : c (hmsgIdx core σ.randomness (hmsgInputOf core pk msg)) = some digest)
    (h : (winBits core pk s msg σ digest v).1 = true) :
    (winBits core pk s msg σ digest v).2.1 = true ∨
      (winBits core pk s msg σ digest v).2.2 = true := by
  simp only [winBits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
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

/-- **The forge bit implies the ITSR-GRC bit or the FORS-HT bit** on the support of the joint
game under the random-oracle handler. -/
theorem forge_imp (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    ∀ b ∈ support ((simulateQ (Hrom core) (jointExperimentW core adv)).run' ∅),
      b.1 = true → b.2.1 = true ∨ b.2.2 = true := by
  intro b hb hforge
  unfold jointExperimentW jointExperimentWith at hb
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind,support_map] at hb
  obtain ⟨⟨b', cfin⟩, hb, hbeq⟩ := hb
  simp only at hbeq
  subst hbeq
  obtain ⟨⟨⟨pk, sk⟩, c₀⟩, -, hb⟩ := (mem_support_bind_iff _ _ _).1 hb
  obtain ⟨⟨⟨⟨msg, σ⟩, s⟩, c₁⟩, hrun, hb⟩ := (mem_support_bind_iff _ _ _).1 hb
  obtain ⟨⟨digest, c₂⟩, hd, hb⟩ := (mem_support_bind_iff _ _ _).1 hb
  obtain ⟨⟨v, c₃⟩, -, hb⟩ := (mem_support_bind_iff _ _ _).1 hb
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hinv : Inv core pk s c₁ := by
    rw [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, support_map] at hrun
    obtain ⟨⟨out, s', c'⟩, hrun, heq⟩ := hrun
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨-, hs⟩, rfl⟩ := heq
    rw [← hs]
    simp only [withBoot, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hrun
    obtain ⟨⟨hst₀, s₁, c₁'⟩, hboot, hmain⟩ := (mem_support_bind_iff _ _ _).1 hrun
    have hinv₁ := boot_step_inv core pk sk (jInit core) c₀ (inv0_jInit pk c₀) _ hboot
    exact OracleComp.simulateQ_run_preservesInv (K core pk sk) (fun p => Inv core pk p.1 p.2)
      (K_preservesInv core pk sk) (adv.main pk hst₀) (s₁, c₁') hinv₁ _ hmain
  have hd' := mem_support_hmsg_run core hd
  exact winBits_forge_imp core pk s c₂ msg σ digest v (hinv.mono hd'.2) hd'.1 hforge

open MeasureTheory in
/-- **Union bound** (fresh-seed joint game). -/
theorem jointForge_le (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    (runtime core).evalDist (jointExperimentW core adv) {b | b.1 = true} ≤
      (runtime core).evalDist (jointExperimentW core adv) {b | b.2.1 = true} +
      (runtime core).evalDist (jointExperimentW core adv) {b | b.2.2 = true} := by
  unfold runtime
  rw [ProbCompRuntime.rom_evalDist, ← prEvent_eq_evalDist_of_discrete,
    ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
  refine (prEvent_mono_of_support _ _ _ ?_).trans (prEvent_or_le _ _ _)
  intro b hb h
  exact forge_imp core adv b hb h

end SphincsG.Proof
