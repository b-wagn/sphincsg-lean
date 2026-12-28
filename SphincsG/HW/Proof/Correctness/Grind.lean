import SphincsG.HW.Proof.Correctness.Step
import SphincsG.HW.Proof.Correctness.Reserve

/-!
# Correctness bound, step 5: the grind

The grind of one signature under the ROM handler `Hrom`: from a cache with no `H^grind` entry at
the counters it is going to use, the grind aborts (`none`) or returns a hit whose cache has the
same known seeds (with the seed itself counted) and at most `L` more `H_msg` entries. The abort
probability together with the hit payoff `K` is bounded by `grindBound` (`expect_grindFrom_le`):
each attempt loses `hmCount / |Y|` to an `H_msg` collision of the fresh randomizer and otherwise
misses the prepared instances with probability `1 - B/2^h`.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR SphincsG.ITSR.ITSRGRC.Proof

namespace SphincsG.HW.Proof.Corr

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### Expectation algebra -/

omit [GrindSeed core] in
theorem expect_add {α : Type} (x : ProbComp α) (f g : α → ℝ≥0∞) :
    expect x (fun a => f a + g a) = expect x f + expect x g := by
  unfold expect
  simp_rw [mul_add]
  rw [tsum_add]

omit [GrindSeed core] in
theorem expect_mul_const {α : Type} (x : ProbComp α) (f : α → ℝ≥0∞) (k : ℝ≥0∞) :
    expect x (fun a => f a * k) = expect x f * k := by
  unfold expect
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun z => by rw [mul_assoc]

/-! ### The bound of one grind -/

/-- The abort bound of a grind with `fuel` attempts from `h` `H_msg` entries. -/
noncomputable def grindBound (fuel : ℕ) (h : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range fuel, (h + k) / cardY core +
    (1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h) ^ fuel

theorem grindBound_mono (fuel : ℕ) {h h' : ℝ≥0∞} (hh : h ≤ h') :
    grindBound core fuel h ≤ grindBound core fuel h' := by
  unfold grindBound
  gcongr

theorem grindBound_succ (fuel : ℕ) (h : ℝ≥0∞) :
    h / cardY core + (1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h) *
        grindBound core fuel (h + 1) ≤
      grindBound core (fuel + 1) h := by
  unfold grindBound
  set q : ℝ≥0∞ := 1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h with hq
  have hq1 : q ≤ 1 := tsub_le_self
  have hs : ∑ k ∈ Finset.range fuel, (h + 1 + k) / cardY core =
      ∑ k ∈ Finset.range fuel, (h + ((k + 1 : ℕ) : ℝ≥0∞)) / cardY core :=
    Finset.sum_congr rfl fun k _ => by rw [Nat.cast_succ, add_assoc, add_comm (1 : ℝ≥0∞)]
  calc h / cardY core + q * (∑ k ∈ Finset.range fuel, (h + 1 + k) / cardY core + q ^ fuel)
      = h / cardY core + (q * ∑ k ∈ Finset.range fuel, (h + 1 + k) / cardY core + q ^ (fuel + 1)) := by
        rw [mul_add, pow_succ']
    _ ≤ h / cardY core + (∑ k ∈ Finset.range fuel, (h + 1 + k) / cardY core + q ^ (fuel + 1)) := by
        gcongr
        exact mul_le_of_le_one_left' hq1
    _ = _ := by
        rw [Finset.sum_range_succ', hs, Nat.cast_zero, add_zero]
        ring

theorem grindBound_zero (h : ℝ≥0∞) : grindBound core 0 h = 1 := by
  simp [grindBound]

theorem grindBound_L_le (h : ℝ≥0∞) : grindBound core gp.params.L h ≤ loss core h := by
  unfold grindBound loss
  exact le_add_right le_rfl

section grind

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The `H_msg` input of the public key `pk` and the message `msg`. -/
abbrev hmIn (pk : PublicKeyCore core) (msg : List Byte) : HmsgInput core :=
  (pk.pkSeed, pk.pkRoot, msg)

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- One grinding attempt under the ROM handler. -/
theorem grindStep_run (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) (ctr : ℕ) (c : Cache core) :
    (simulateQ (Hrom core) (grindStep core pk hst msg W ctr)).run c =
      ((hashSpec core).randomOracle (gIdx core W ctr)).run c >>= fun p =>
        ((hashSpec core).randomOracle (hIdx core p.1 (hmIn core pk msg))).run p.2 >>= fun q =>
          pure ((p.1, q.1, hst.findSlot (instOf q.1)), q.2) := by
  simp only [grindStep, hgrind_eq', simulateQ_bind, simulateQ_spec_query, StateT.run_bind, Hrom,
    OracleSpec.romImpl_apply_inr]
  refine bind_congr fun p => ?_
  rw [ITSRGRC.Proof.hmsg_eq' core p.1 (hmIn core pk msg)]
  simp only [simulateQ_spec_query, OracleSpec.romImpl_apply_inr, simulateQ_pure, StateT.run_pure]
  rfl

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The grind with `fuel + 1` attempts, one attempt unfolded. -/
theorem grindFrom_succ_run (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) (ctr fuel : ℕ) (c : Cache core) :
    (simulateQ (Hrom core) (grindFrom core pk hst msg W ctr (fuel + 1))).run c =
      (simulateQ (Hrom core) (grindStep core pk hst msg W ctr)).run c >>= fun z =>
        match z.1.2.2 with
        | some i => pure (some (i, z.1.1, z.1.2.1), z.2)
        | none => (simulateQ (Hrom core) (grindFrom core pk hst msg W (ctr + 1) fuel)).run z.2 := by
  simp only [grindFrom, simulateQ_bind, StateT.run_bind]
  refine bind_congr fun z => ?_
  rcases z with ⟨⟨R, y, _ | i⟩, c'⟩ <;> simp

/-- The payoff of a grind outcome: `1` on abort, `K` on a hit. -/
noncomputable def grindPayoff (K : Fin gp.params.B × core.Y × Dig gp → Cache core → ℝ≥0∞)
    (z : Option (Fin gp.params.B × core.Y × Dig gp) × Cache core) : ℝ≥0∞ :=
  match z.1 with
  | none => 1
  | some h => K h z.2

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] in
theorem grindPayoff_le_one {K : Fin gp.params.B × core.Y × Dig gp → Cache core → ℝ≥0∞}
    (hK1 : ∀ h c, K h c ≤ 1) (z) : grindPayoff core K z ≤ 1 := by
  unfold grindPayoff
  rcases z with ⟨_ | h, c⟩
  · exact le_rfl
  · exact hK1 h c

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- **The grind.** From a cache with no `H^grind` entry at the counters it will use, the payoff
of the grind is at most `grindBound` plus the hit payoff `κ`, provided `K` is at most `κ` on
every cache with the same known seeds (with `W` counted) and at most `fuel` more `H_msg`
entries. -/
theorem expect_grindFrom_le [Fintype core.Y] (pk : PublicKeyCore core) {hst : HwState gp core}
    (hnd : Nodup hst) (msg : List Byte) (W : core.W)
    (K : Fin gp.params.B × core.Y × Dig gp → Cache core → ℝ≥0∞) (κ : ℝ≥0∞)
    (hK1 : ∀ h c, K h c ≤ 1) :
    ∀ (fuel ctr : ℕ) (c : Cache core),
      (∀ ctr', ctr ≤ ctr' → ctr' < ctr + fuel → c (gIdx core W ctr') = none) →
      (∀ h c₁, seedsW core c₁ W = seedsW core c W →
        hmCount core c₁ ≤ hmCount core c + fuel → K h c₁ ≤ κ) →
      expect ((simulateQ (Hrom core) (grindFrom core pk hst msg W ctr fuel)).run c)
        (grindPayoff core K) ≤
      grindBound core fuel (hmCount core c) + κ
  | 0, ctr, c, _, _ => by
      simp only [grindFrom, simulateQ_pure, StateT.run_pure, expect_pure, grindBound_zero]
      exact le_add_right (grindPayoff_le_one core hK1 _)
  | fuel + 1, ctr, c, hfresh, hK => by
      set M : HmsgInput core := hmIn core pk msg with hM
      set q : ℝ≥0∞ := 1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h with hq
      set A : ℝ≥0∞ := grindBound core fuel (hmCount core c + 1) with hA
      have hc : c (gIdx core W ctr) = none := hfresh ctr le_rfl (by omega)
      rw [grindFrom_succ_run, expect_bind, grindStep_run, expect_bind, randomOracle.run_eq, hc]
      simp only [expect_bind, expect_pure]
      -- the randomizer `R` is fresh
      calc expect ($ᵗ core.Y) (fun R =>
            expect (((hashSpec core).randomOracle (hIdx core R M)).run
                (c.cacheQuery (gIdx core W ctr) R))
              (fun q' => expect (match hst.findSlot (instOf q'.1) with
                | some i => pure (some (i, R, q'.1), q'.2)
                | none => (simulateQ (Hrom core) (grindFrom core pk hst msg W (ctr + 1) fuel)).run q'.2)
                (grindPayoff core K)))
          ≤ expect ($ᵗ core.Y) (fun R =>
              (if (c (hIdx core R M)).isSome then (1 : ℝ≥0∞) else 0) + (κ + q * A)) := by
            refine expect_mono fun R _ => ?_
            set c₁ : Cache core := c.cacheQuery (gIdx core W ctr) R with hc₁
            have hc₁h : c₁ (hIdx core R M) = c (hIdx core R M) :=
              QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr R M).symm
            rcases hR : c (hIdx core R M) with _ | y
            · -- fresh digest
              rw [ite_eq_right (by simp only [Option.isSome_none, Bool.false_eq_true,
                not_false_eq_true]), zero_add, randomOracle.run_eq, hc₁h, hR]
              simp only [expect_bind, expect_pure]
              calc expect ($ᵗ Dig gp) (fun y =>
                    expect (match hst.findSlot (instOf y) with
                      | some i => pure (some (i, R, y), c₁.cacheQuery (hIdx core R M) y)
                      | none => (simulateQ (Hrom core)
                          (grindFrom core pk hst msg W (ctr + 1) fuel)).run
                            (c₁.cacheQuery (hIdx core R M) y))
                      (grindPayoff core K))
                  ≤ expect ($ᵗ Dig gp) (fun y =>
                      (if hst.findSlot (instOf y) = none then (1 : ℝ≥0∞) else 0) * A + κ) := by
                    refine expect_mono fun y _ => ?_
                    set c₂ : Cache core := c₁.cacheQuery (hIdx core R M) y with hc₂
                    have hs₂ : seedsW core c₂ W = seedsW core c W := by
                      rw [hc₂, seedsW_cacheQuery_of_notGrind core c₁ (t := hIdx core R M) y
                        (notGrind_hIdx core R M), hc₁, seedsW_cacheQuery_grind]
                    have hm₂ : hmCount core c₂ ≤ hmCount core c + 1 := by
                      rw [hc₂]
                      refine (hmCount_cacheQuery_hmsg_le core c₁ R M y).trans ?_
                      rw [hc₁, hmCount_cacheQuery_of_notHmsg core c (t := gIdx core W ctr) R
                        (notHmsg_gIdx core W ctr)]
                    rcases hslot : hst.findSlot (instOf y) with _ | i
                    · -- miss: continue
                      rw [ite_eq_left rfl, one_mul]
                      refine (expect_grindFrom_le pk hnd msg W K κ hK1 fuel (ctr + 1) c₂ ?_ ?_).trans ?_
                      · intro ctr' h1 h2
                        rw [hc₂, QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr' R M),
                          hc₁, QueryCache.cacheQuery_of_ne _ _
                            (fun h => by have := (gIdx_inj core).1 h; omega)]
                        exact hfresh ctr' (by omega) (by omega)
                      · intro h c₃ hs₃ hm₃
                        refine hK h c₃ (hs₃.trans hs₂) (hm₃.trans ?_)
                        rw [Nat.cast_succ, add_comm (fuel : ℝ≥0∞) 1, ← add_assoc]
                        exact add_le_add hm₂ le_rfl
                      · exact add_le_add (grindBound_mono core fuel hm₂) le_rfl
                    · -- hit
                      rw [expect_pure, ite_eq_right (by simp), zero_mul, zero_add]
                      exact hK (i, R, y) c₂ hs₂ (hm₂.trans (add_le_add le_rfl (by
                        rw [Nat.cast_succ]; exact le_add_left le_rfl)))
                _ ≤ κ + q * A := by
                    rw [expect_add, expect_mul_const, add_comm]
                    exact add_le_add (expect_const_le _ _)
                      (mul_le_mul_of_nonneg_right (expect_uniform_miss_le hnd) zero_le)
            · -- the randomizer collides with an `H_msg` entry: bounded by one
              rw [ite_eq_left (by simp only [Option.isSome_some])]
              exact (expect_le_of_le fun q' _ =>
                expect_le_of_le fun z _ => grindPayoff_le_one core hK1 z).trans (le_add_right le_rfl)
        _ ≤ hmCount core c / cardY core + (κ + q * A) := by
            rw [expect_add, expect_uniform]
            exact add_le_add (sum_hmsg_le core c M) (expect_const_le _ _)
        _ ≤ grindBound core (fuel + 1) (hmCount core c) + κ := by
            rw [← add_assoc, add_comm (hmCount core c / cardY core) κ, add_assoc, add_comm]
            exact add_le_add (grindBound_succ core fuel _) le_rfl

end grind

end SphincsG.HW.Proof.Corr
