import SphincsG.HW.Proof.Correctness.Grind

/-!
# Correctness bound, step 6: one signature

One `SignAndUpdate` of the table world, run by `Hideal` on the pair of a hash cache `c` and a
seed table `f`: the nonce `Opt` is fresh (else charged `tblCount f / |𝒪|`), the seed
`W := F(Opt, m)` is fresh for the lazily sampled table and unknown to the cache (else charged
`seeds c / |𝒲|`), the grind then loses at most `loss (hmCount c)` (`expect_grindFrom_le`, with
the refill collision `(B-1)/2^h`), and the resulting state has a nodup hardware state, at most
one more table entry, at most one more known seed and at most `L` more `H_msg` entries. The
payoff `stepPayoff n` of the result is the budget `reserve n` of the next `n` signatures (capped
at `1`), and `expect_signAndUpdate_le` is the step of the induction over the messages.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR SphincsG.ITSR.ITSRGRC.Proof

namespace SphincsG.HW.Proof.Corr

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### The signing after a hit, as the scheme writes it -/

section finish

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
  [HasQuery (publicHashSpec core) m] [HasQuery (grindSpec core) m]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y]

/-- The part of `signFromSeed` after a grind hit `(i, R, digest)`. -/
def finish (sk : SecretKeyCore core) (hst : HwState gp core)
    (h : Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) :
    m (Option (SignatureCore gp.params.toParams core × HwState gp core)) := do
  let parts := splitDigest gp.params.toParams h.2.2
  let I' ← $ᵗ ForsInstance gp.params.toParams
  let forsSig ← forsSign core sk parts.forsInstance parts.md
  let σ : SignatureCore gp.params.toParams core := ⟨h.2.1, forsSig, hst[h.1].htSig⟩
  let fresh ← prepare core sk I'
  return some (σ, hst.set h.1 fresh)

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] in
theorem signFromSeed_eq (sk : SecretKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) :
    (signFromSeed core sk hst msg W : m _) =
      grindFrom core (SecretKeyCore.pk core sk) hst msg W 0 gp.params.L >>= fun hit =>
        match hit with
        | none => pure none
        | some h => finish core sk hst h := by
  simp only [signFromSeed, grind]
  refine bind_congr fun hit => ?_
  rcases hit with _ | ⟨i, R, digest⟩ <;> rfl

end finish

section step

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Run lemmas -/

/-- `SignAndUpdate` of the table world: a uniform nonce, the lazily sampled seed table, then
`signFromSeed` under the ROM handler. -/
theorem signAndUpdate_run (sk : SecretKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (c : Cache core) (f : SeedTable core) :
    (simulateQ (Hideal core) ((schemeOracleSeed core).signAndUpdate sk hst msg)).run (c, f) =
      ($ᵗ core.Opt : ProbComp core.Opt) >>= fun Opt =>
        (((core.Opt × List Byte) →ₒ core.W).randomOracle (Opt, msg)).run f >>= fun p =>
          (fun q : _ × Cache core => (q.1, (q.2, p.2))) <$>
            (simulateQ (Hrom core) (signFromSeed core sk hst msg p.1)).run c := by
  rw [schemeOracleSeed_signAndUpdate]
  simp only [seedOracle, bind_assoc, simulateQ_bind, StateT.run_bind, Hideal_embed_run,
    simulateQ_spec_query, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  refine bind_congr fun Opt => ?_
  rw [Hideal_inr]
  simp only [bind_map_left, Hideal_embed_run]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The payoff of `signFromSeed` is the payoff of its grind, with the hit payoff the payoff of
`finish`. -/
theorem expect_signFromSeed_eq (sk : SecretKeyCore core) (hst : HwState gp core)
    (msg : List Byte) (W : core.W) (c : Cache core)
    (G : Option (SignatureCore gp.params.toParams core × HwState gp core) × Cache core → ℝ≥0∞)
    (hG : ∀ c', G (none, c') = 1) :
    expect ((simulateQ (Hrom core) (signFromSeed core sk hst msg W)).run c) G =
      expect ((simulateQ (Hrom core)
          (grindFrom core (SecretKeyCore.pk core sk) hst msg W 0 gp.params.L)).run c)
        (grindPayoff core fun h c₂ => expect ((simulateQ (Hrom core) (finish core sk hst h)).run c₂) G) := by
  rw [signFromSeed_eq]
  simp only [simulateQ_bind, StateT.run_bind, expect_bind]
  refine congrArg _ (funext fun z => ?_)
  rcases z with ⟨_ | h, c₂⟩
  · simp [grindPayoff, hG]
  · rfl

/-! ### The payoff of a signing step -/

open Classical in
/-- The payoff of the result of a signing step: `1` on abort or a repeated prepared instance,
else the budget of the next `n` signatures from the resources of the resulting state, capped at
`1`. -/
noncomputable def stepPayoff (n : ℕ)
    (z : Option (SignatureCore gp.params.toParams core × HwState gp core) ×
      (Cache core × SeedTable core)) : ℝ≥0∞ :=
  match z.1 with
  | none => 1
  | some (_, hst') =>
      if Nodup hst' then
        min 1 (reserve core n (tblCount core z.2.2) (seeds core z.2.1) (hmCount core z.2.1))
      else 1

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem stepPayoff_le_one (n : ℕ) (z) : stepPayoff core n z ≤ 1 := by
  unfold stepPayoff
  rcases z with ⟨_ | ⟨σ, hst'⟩, c, f⟩
  · exact le_rfl
  · dsimp only
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem stepPayoff_none (n : ℕ) (s : Cache core × SeedTable core) :
    stepPayoff core n (none, s) = 1 := rfl

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem stepPayoff_some_le (n : ℕ) (σ : SignatureCore gp.params.toParams core)
    {hst' : HwState gp core} (h : Nodup hst') (c : Cache core) (f : SeedTable core) :
    stepPayoff core n (some (σ, hst'), (c, f)) ≤
      reserve core n (tblCount core f) (seeds core c) (hmCount core c) := by
  unfold stepPayoff
  dsimp only
  rw [ite_eq_left h]
  exact min_le_right _ _

/-! ### The signing after a hit -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- `finish`: the refilled instance collides with another prepared one with probability at most
`(B-1)/2^h`; otherwise the state is nodup and the resources are unchanged. -/
theorem expect_finish_le (sk : SecretKeyCore core) {hst : HwState gp core} (hnd : Nodup hst)
    (h : Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) (c₂ : Cache core)
    (G : Option (SignatureCore gp.params.toParams core × HwState gp core) × Cache core → ℝ≥0∞)
    (hG1 : ∀ z, G z ≤ 1) (κ₀ : ℝ≥0∞)
    (hG : ∀ σ hst' c', Unchanged core c₂ c' → Nodup hst' → G (some (σ, hst'), c') ≤ κ₀) :
    expect ((simulateQ (Hrom core) (finish core sk hst h)).run c₂) G ≤
      ((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h + κ₀ := by
  simp only [finish, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, expect_bind, expect_pure]
  calc expect ($ᵗ ForsInstance gp.params.toParams) (fun I' =>
        expect ((simulateQ (Hrom core) (forsSign core sk
            (splitDigest gp.params.toParams h.2.2).forsInstance
            (splitDigest gp.params.toParams h.2.2).md)).run c₂)
          fun q => expect ((simulateQ (Hrom core) (prepare core sk I')).run q.2)
            fun r => G (some (⟨h.2.1, q.1, hst[h.1].htSig⟩, hst.set h.1 r.1), r.2))
      ≤ expect ($ᵗ ForsInstance gp.params.toParams) (fun I' =>
          (if ∀ j : Fin gp.params.B, j ≠ h.1 → hst[j].inst ≠ I' then (0 : ℝ≥0∞) else 1) + κ₀) := by
        refine expect_mono fun I' _ => ?_
        refine expect_le_of_le fun q hq => expect_le_of_le fun r hr => ?_
        have hq' := unchanged_forsSign core sk _ _ c₂ hq
        obtain ⟨hr1, hr2⟩ := prepare_support core sk I' q.2 hr
        by_cases hcol : ∀ j : Fin gp.params.B, j ≠ h.1 → hst[j].inst ≠ I'
        · rw [ite_eq_left hcol, zero_add]
          refine hG _ _ _ (Unchanged.trans core hq' hr2) ((nodup_set_iff hnd h.1 r.1).2 ?_)
          rw [hr1]
          exact hcol
        · rw [ite_eq_right hcol]
          exact (hG1 _).trans (le_add_right le_rfl)
    _ ≤ _ := by
        rw [expect_add, expect_uniform]
        exact add_le_add (sum_refill_le h.1) (expect_const_le _ _)

/-! ### The step -/

/-- **One signing step of the table world.** -/
theorem expect_signAndUpdate_le [Fintype core.Y] [Fintype core.W] [Fintype core.Opt]
    (sk : SecretKeyCore core) {hst : HwState gp core} (hnd : Nodup hst) (msg : List Byte)
    (c : Cache core) (f : SeedTable core) (n : ℕ) :
    expect ((simulateQ (Hideal core) ((schemeOracleSeed core).signAndUpdate sk hst msg)).run (c, f))
        (stepPayoff core n) ≤
      reserve core (n + 1) (tblCount core f) (seeds core c) (hmCount core c) := by
  rw [signAndUpdate_run, expect_bind, reserve_succ]
  set r : ℝ≥0∞ := reserve core n (tblCount core f + 1) (seeds core c + 1)
    (hmCount core c + gp.params.L) with hr
  calc expect ($ᵗ core.Opt) (fun Opt =>
        expect ((((core.Opt × List Byte) →ₒ core.W).randomOracle (Opt, msg)).run f >>= fun p =>
          (fun q : _ × Cache core => (q.1, (q.2, p.2))) <$>
            (simulateQ (Hrom core) (signFromSeed core sk hst msg p.1)).run c) (stepPayoff core n))
      ≤ expect ($ᵗ core.Opt) (fun Opt =>
          (if (f (Opt, msg)).isSome then (1 : ℝ≥0∞) else 0) +
            (seeds core c / cardW core + (loss core (hmCount core c) + r))) := by
        refine expect_mono fun Opt _ => ?_
        rw [expect_bind, randomOracle.run_eq]
        rcases hO : f (Opt, msg) with _ | W
        · -- fresh nonce: the seed is uniform
          rw [ite_eq_right (by simp only [Option.isSome_none, Bool.false_eq_true,
            not_false_eq_true]), zero_add]
          simp only [expect_bind, expect_pure]
          calc expect ($ᵗ core.W) (fun W =>
                expect ((fun q : _ × Cache core => (q.1, (q.2, f.cacheQuery (Opt, msg) W))) <$>
                  (simulateQ (Hrom core) (signFromSeed core sk hst msg W)).run c) (stepPayoff core n))
              ≤ expect ($ᵗ core.W) (fun W =>
                  (if KnownSeed core c W then (1 : ℝ≥0∞) else 0) +
                    (loss core (hmCount core c) + r)) := by
                refine expect_mono fun W _ => ?_
                rw [expect_map]
                by_cases hW : KnownSeed core c W
                · rw [ite_eq_left hW]
                  exact (expect_le_of_le fun z _ => stepPayoff_le_one core n _).trans
                    (le_add_right le_rfl)
                · rw [ite_eq_right hW, zero_add]
                  have htbl : tblCount core (f.cacheQuery (Opt, msg) W) ≤ tblCount core f + 1 :=
                    tblCount_cacheQuery_le core f (Opt, msg) W
                  rw [expect_signFromSeed_eq core sk hst msg W c _ fun c' => rfl]
                  refine (expect_grindFrom_le core (SecretKeyCore.pk core sk) hnd msg W _
                    (((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h + r)
                    (fun h c₂ => expect_le_of_le fun z _ => stepPayoff_le_one core n _)
                    gp.params.L 0 c ?_ ?_).trans (le_of_eq ?_)
                  · intro ctr' _ hlt
                    by_contra hne
                    exact hW ⟨ctr', by omega, Option.isSome_iff_ne_none.2 hne⟩
                  · intro h c₂ hs₂ hm₂
                    refine expect_finish_le core sk hnd h c₂ _ (fun z => stepPayoff_le_one core n _)
                      r fun σ hst' c' hc' hnd' => ?_
                    refine (stepPayoff_some_le core n σ hnd' c' _).trans ?_
                    rw [hr, hc'.seeds_eq, hc'.hmCount_eq]
                    exact reserve_mono core n htbl
                      ((seeds_le_seedsW core c₂ W).trans (hs₂.le.trans (seedsW_le core c W))) hm₂
                  · rw [grindBound, loss]
                    ring
            _ ≤ seeds core c / cardW core + (loss core (hmCount core c) + r) := by
                rw [expect_add, expect_uniform, sum_knownSeed]
                exact add_le_add le_rfl (expect_const_le _ _)
        · -- known nonce: bounded by one
          rw [ite_eq_left (by simp only [Option.isSome_some]), expect_pure]
          exact (expect_le_of_le fun z _ => stepPayoff_le_one core n _).trans
            (le_add_right le_rfl)
    _ ≤ tblCount core f / (Nat.card core.Opt : ℝ≥0∞) +
          (seeds core c / cardW core + (loss core (hmCount core c) + r)) := by
        rw [expect_add, expect_uniform]
        exact add_le_add (sum_nonce_le core f msg) (expect_const_le _ _)
    _ = _ := by rw [hr]; ring

end step

end SphincsG.HW.Proof.Corr
