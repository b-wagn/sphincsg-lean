import SphincsG.HW.Proof.Correctness.Sign

/-!
# Correctness bound, step 7: the table world

The abort probability of the table world (`tableAbortProbability`) is at most the closed-form
bound `correctnessBound`: key generation and `Boot` leave the resources empty
(`unchanged_keygen`, `prepareAll_support`), the `B` booted instances are distinct but with
probability `C(B,2)/2^h` (`sum_boot_le`), and the signatures are then charged by the induction
`abortP_le` over the messages with the budget `reserve` (`expect_signAndUpdate_le` for one
signature), which is within `correctnessBound` (`reserve_zero_le`).
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR SphincsG.ITSR.ITSRGRC.Proof

namespace SphincsG.HW.Proof.Corr

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### The induction over the messages -/

/-- The probability that signing `msgs` from the hardware state `hst` aborts somewhere, in the
table world from the pair state `s`. -/
noncomputable def abortP (sk : SecretKeyCore core) (hst : HwState gp core)
    (msgs : List (List Byte)) (s : Cache core × SeedTable core) : ℝ≥0∞ :=
  Pr{let z ←
    (simulateQ (Hideal core) ((schemeOracleSeed core).signAll sk hst msgs)).run s}[z.1.1.all Option.isSome = false]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem expect_le_one {α : Type} {x : ProbComp α} {g : α → ℝ≥0∞} (hg : ∀ z, g z ≤ 1) :
    expect x g ≤ 1 :=
  expect_le_of_le fun z _ => hg z

/-- **The induction.** From a nodup hardware state, the abort probability of `n` signatures is
within the budget `reserve n` of the resources of the state. -/
theorem abortP_le [Fintype core.Y] [Fintype core.W] [Fintype core.Opt] (sk : SecretKeyCore core) :
    ∀ (msgs : List (List Byte)) (hst : HwState gp core), Nodup hst →
      ∀ (c : Cache core) (f : SeedTable core),
        abortP core sk hst msgs (c, f) ≤
          min 1 (reserve core msgs.length (tblCount core f) (seeds core c) (hmCount core c))
  | [], hst, _, c, f => by
      unfold abortP
      simp [WSHS.signAll]
  | msg :: msgs, hst, hnd, c, f => by
      refine le_min (prEvent_le_one _) ?_
      rw [List.length_cons]
      refine le_trans ?_ (expect_signAndUpdate_le core sk hnd msg c f msgs.length)
      unfold abortP
      rw [prEvent_eq_expect]
      simp only [WSHS.signAll, simulateQ_bind, StateT.run_bind]
      rw [expect_bind]
      refine expect_mono fun z _ => ?_
      rcases z with ⟨_ | ⟨σ, hst'⟩, c', f'⟩
      · -- this signature aborted: the payoff is one
        rw [stepPayoff_none]
        exact expect_le_one fun z => by split_ifs <;> simp
      · -- this signature succeeded
        unfold stepPayoff
        dsimp only
        split_ifs with hnd'
        · have hIH := abortP_le sk msgs hst' hnd' c' f'
          unfold abortP at hIH
          rw [prEvent_eq_expect] at hIH
          refine le_trans (le_of_eq ?_) hIH
          simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
          rw [expect_bind]
          refine congrArg _ (funext fun w => ?_)
          rcases w with ⟨⟨σs, hst''⟩, s''⟩
          simp
        · exact expect_le_one fun z => by split_ifs <;> simp

/-! ### Key generation and `Boot` -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma schemeOracleSeed_keygen :
    (schemeOracleSeed core).keygen = embed core (prfSpec core) (keygen core) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] lemma schemeOracleSeed_boot (sk : SecretKeyCore core) :
    (schemeOracleSeed core).boot sk = embed core (prfSpec core) (boot core sk) := rfl

/-- The abort-free experiment of the table world, run from the pair state `(c, f)`. -/
theorem abortFree_run (msgs : List (List Byte)) (c : Cache core) (f : SeedTable core) :
    (simulateQ (Hideal core) ((schemeOracleSeed core).abortFreeExperiment msgs)).run (c, f) =
      ((simulateQ (Hrom core) (keygen core)).run c : ProbComp _) >>= fun k =>
        ((simulateQ (Hrom core) (boot core k.1.2)).run k.2 : ProbComp _) >>= fun b =>
          ((simulateQ (Hideal core) ((schemeOracleSeed core).signAll k.1.2 b.1 msgs)).run (b.2, f)
            : ProbComp _) >>= fun w => pure (w.1.1.all Option.isSome, w.2) := by
  simp only [WSHS.abortFreeExperiment, schemeOracleSeed_keygen, schemeOracleSeed_boot,
    simulateQ_bind, StateT.run_bind, Hideal_embed_run, bind_map_left]
  refine bind_congr fun k => ?_
  rcases k with ⟨⟨pk, sk⟩, c₁⟩
  refine bind_congr fun b => ?_
  simp only [simulateQ_pure, StateT.run_pure]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- `Boot` under the ROM handler: uniform instances, then `prepareAll`. -/
theorem boot_run (sk : SecretKeyCore core) (c : Cache core) :
    (simulateQ (Hrom core) (boot core sk)).run c =
      ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B) >>= fun Is =>
        (simulateQ (Hrom core) (prepareAll core sk Is)).run c := by
  simp only [boot, simulateQ_bind, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run,
    bind_map_left]

/-! ### The table world -/

/-- The table world's run is the pair-state run of `Hideal` from the empty state. -/
theorem tableAbortFree_run' (msgs : List (List Byte)) :
    (simulateQ (Hrom core) (tableAbortFree core msgs)).run' ∅ =
      Prod.fst <$> (simulateQ (Hideal core)
        ((schemeOracleSeed core).abortFreeExperiment msgs)).run (∅, ∅) := by
  rw [Hideal_run_eq]
  unfold tableAbortFree
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map]

/-- **The abort probability of the table world is within the correctness bound.** -/
theorem tableAbortProbability_le (msgs : List (List Byte)) :
    tableAbortProbability core msgs ≤
      correctnessBound gp (Nat.card core.Opt) (Nat.card core.W) (Nat.card core.Y)
        msgs.length := by
  let : Fintype core.Y := Fintype.ofFinite core.Y
  let : Fintype core.W := Fintype.ofFinite core.W
  let : Fintype core.Opt := Fintype.ofFinite core.Opt
  refine le_trans ?_ (reserve_zero_le core msgs.length)
  rw [tableAbortProbability, tableAbortFree_run', ← prEvent_eq_evalDist_singleton (α := Bool),
    prEvent_map, prEvent_eq_expect, abortFree_run, expect_bind]
  refine expect_le_of_le fun k hk => ?_
  have hk' := unchanged_keygen core ∅ hk
  rw [boot_run, bind_assoc, expect_bind]
  calc expect ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B) (fun Is =>
        expect ((simulateQ (Hrom core) (prepareAll core k.1.2 Is)).run k.2 >>= fun b =>
          (simulateQ (Hideal core) ((schemeOracleSeed core).signAll k.1.2 b.1 msgs)).run (b.2, ∅)
            >>= fun w => pure (w.1.1.all Option.isSome, w.2))
          (fun z => if z.1 = false then (1 : ℝ≥0∞) else 0))
      ≤ expect ($ᵗ Vector (ForsInstance gp.params.toParams) gp.params.B) (fun Is =>
          (if Function.Injective (fun i : Fin gp.params.B => Is[i]) then (0 : ℝ≥0∞) else 1) +
            reserve core msgs.length 0 0 0) := by
        refine expect_mono fun Is _ => ?_
        rw [expect_bind]
        refine expect_le_of_le fun b hb => ?_
        obtain ⟨hb1, hb2⟩ := prepareAll_support core k.1.2 Is k.2 hb
        by_cases hinj : Function.Injective (fun i : Fin gp.params.B => Is[i])
        · rw [ite_eq_left hinj, zero_add]
          have hnd : Nodup b.1 := by
            intro i j hij
            apply hinj
            simp only at hij ⊢
            rwa [hb1 i, hb1 j] at hij
          have hIH := abortP_le core k.1.2 msgs b.1 hnd b.2 ∅
          unfold abortP at hIH
          rw [prEvent_eq_expect] at hIH
          refine le_trans (le_of_eq ?_) (hIH.trans ?_)
          · rw [expect_bind]
            exact congrArg _ (funext fun w => by simp)
          · rw [tblCount_empty, (Unchanged.trans core hk' hb2).seeds_eq,
              (Unchanged.trans core hk' hb2).hmCount_eq, seeds_empty, hmCount_empty]
            exact min_le_right _ _
        · rw [ite_eq_right hinj]
          exact (expect_le_one fun z => by split_ifs <;> simp).trans (le_add_right le_rfl)
    _ ≤ _ := by
        rw [expect_add, expect_uniform]
        exact add_le_add sum_boot_le (expect_const_le _ _)

/-! ### The real world -/

/-- The abort-free experiment succeeds with probability one minus the abort probability. -/
theorem abortFree_true_eq (c : Cache core) (msgs : List (List Byte)) :
    (ProbCompRuntime.rom (hashSpec core) c).evalDist ((scheme core).abortFreeExperiment msgs)
        {true} = 1 - abortProbability core c msgs := by
  rw [abortProbability, ProbCompRuntime.rom_evalDist, ← prEvent_eq_evalDist_singleton,
    ← prEvent_eq_evalDist_singleton, ← prEvent_not_eq_one_sub]
  exact prEvent_congr _ _ _ fun b => by cases b <;> simp

end SphincsG.HW.Proof.Corr
