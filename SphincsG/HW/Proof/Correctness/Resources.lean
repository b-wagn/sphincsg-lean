import SphincsG.ITSR.ITSRGRC.Proof.RomBound
import SphincsG.HW.Proof.Correctness.Table

/-!
# Correctness bound, step 2: resources and the elementary collision sums

The table-world abort analysis is a union bound over four kinds of events, each of which is
the collision of a fresh uniform sample with a set of already-used values:

* a fresh nonce `Opt ∈ 𝒪` hits an entry of the seed table (`sum_nonce_le`);
* a fresh grind seed `W ∈ 𝒲` is a seed whose grind queries are already cached
  (`sum_knownSeed` of the ITSR toolkit);
* a fresh randomizer `R ∈ Y` hits an `H_msg` entry on the message's input (`sum_hmsg_le`);
* a fresh FORS instance for a refilled slot hits one of the other `B - 1` prepared instances
  (`sum_refill_le`), or the `B` instances sampled by `Boot` are not pairwise distinct
  (`sum_boot_le`);

plus the probability that a fresh digest selects none of `B` distinct prepared instances
(`sum_miss_le`), which is `1 - B/2^h`.

The *resources* counting the used values are tsums of indicators, like `seeds` of the ITSR
toolkit: `hmCount` (`H_msg` entries of the hash cache) and `tblCount` (entries of the seed
table). `Nodup hst` says that the prepared instances of a hardware state are pairwise distinct.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR SphincsG.ITSR.ITSRGRC.Proof

namespace SphincsG.HW.Proof.Corr

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### The `H_msg` entries of the hash cache -/

/-- The number of `H_msg` entries of a cache. -/
noncomputable def hmCount (c : Cache core) : ℝ≥0∞ :=
  ∑' RM : core.Y × HmsgInput core, if (c (hIdx core RM.1 RM.2)).isSome then 1 else 0

theorem hmCount_empty : hmCount core ∅ = 0 := by
  simp [hmCount, QueryCache.empty_apply]

section cache

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]

theorem hmCount_cacheQuery_of_notHmsg (c : Cache core) {t : (hashSpec core).Domain}
    (u : (hashSpec core).Range t) (ht : NotHmsg core t) :
    hmCount core (c.cacheQuery t u) = hmCount core c := by
  unfold hmCount
  simp_rw [QueryCache.cacheQuery_of_ne _ _ (ht _ _).symm]

theorem hmCount_cacheQuery_hmsg_le (c : Cache core) (R : core.Y) (M : HmsgInput core)
    (y : Dig gp) : hmCount core (c.cacheQuery (hIdx core R M) y) ≤ hmCount core c + 1 := by
  unfold hmCount
  calc ∑' RM : core.Y × HmsgInput core,
        (if ((c.cacheQuery (hIdx core R M) y) (hIdx core RM.1 RM.2)).isSome then (1 : ℝ≥0∞) else 0)
      ≤ ∑' RM : core.Y × HmsgInput core,
        ((if (c (hIdx core RM.1 RM.2)).isSome then (1 : ℝ≥0∞) else 0) +
          if RM = (R, M) then 1 else 0) := by
        apply tsum_le_tsum
        intro RM
        dsimp only
        by_cases hRM : RM = (R, M)
        · subst hRM; simp
        · rw [QueryCache.cacheQuery_of_ne _ _ fun h => hRM ((hIdx_inj core).1 h)]
          simp [hRM]
    _ = _ := by
        rw [tsum_add, tsum_eq_single (R, M) (fun RM hRM => ite_eq_right hRM), ite_eq_left rfl]

end cache

/-- A uniform randomizer hits an `H_msg` entry on input `M` with probability at most
`hmCount / |Y|`. -/
theorem sum_hmsg_le [Fintype core.Y] (c : Cache core) (M : HmsgInput core) :
    ∑ R : core.Y, (Fintype.card core.Y : ℝ≥0∞)⁻¹ *
        (if (c (hIdx core R M)).isSome then (1 : ℝ≥0∞) else 0) ≤
      hmCount core c / cardY core := by
  rw [← Finset.mul_sum, cardY, Nat.card_eq_fintype_card, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have ht : ∑ R : core.Y, (if (c (hIdx core R M)).isSome then (1 : ℝ≥0∞) else 0) =
      ∑' R : core.Y, (if (c (hIdx core R M)).isSome then (1 : ℝ≥0∞) else 0) :=
    (tsum_fintype _).symm
  rw [ht]
  exact tsum_comp_le_tsum_of_injective (f := fun R : core.Y => (R, M))
    (fun a b h => (Prod.mk.inj h).1)
    (fun RM : core.Y × HmsgInput core => if (c (hIdx core RM.1 RM.2)).isSome then (1 : ℝ≥0∞) else 0)

/-! ### The entries of the seed table -/

/-- The number of entries of a seed table. -/
noncomputable def tblCount (f : SeedTable core) : ℝ≥0∞ :=
  ∑' d : core.Opt × List Byte, if (f d).isSome then 1 else 0

theorem tblCount_empty : tblCount core ∅ = 0 := by
  simp [tblCount, QueryCache.empty_apply]

theorem tblCount_cacheQuery_le (f : SeedTable core) (d : core.Opt × List Byte) (W : core.W) :
    tblCount core (f.cacheQuery d W) ≤ tblCount core f + 1 := by
  classical
  unfold tblCount
  calc ∑' d' : core.Opt × List Byte, (if ((f.cacheQuery d W) d').isSome then (1 : ℝ≥0∞) else 0)
      ≤ ∑' d' : core.Opt × List Byte,
        ((if (f d').isSome then (1 : ℝ≥0∞) else 0) + if d' = d then 1 else 0) := by
        apply tsum_le_tsum
        intro d'
        dsimp only
        by_cases hd : d' = d
        · subst hd; simp
        · rw [QueryCache.cacheQuery_of_ne _ _ hd]
          simp [hd]
    _ = _ := by
        rw [tsum_add, tsum_eq_single d (fun d' hd => ite_eq_right hd), ite_eq_left rfl]

/-- A uniform nonce hits an entry of the seed table on message `msg` with probability at most
`tblCount / |𝒪|`. -/
theorem sum_nonce_le [Fintype core.Opt] (f : SeedTable core) (msg : List Byte) :
    ∑ Opt : core.Opt, (Fintype.card core.Opt : ℝ≥0∞)⁻¹ *
        (if (f (Opt, msg)).isSome then (1 : ℝ≥0∞) else 0) ≤
      tblCount core f / (Nat.card core.Opt : ℝ≥0∞) := by
  rw [← Finset.mul_sum, Nat.card_eq_fintype_card, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have ht : ∑ Opt : core.Opt, (if (f (Opt, msg)).isSome then (1 : ℝ≥0∞) else 0) =
      ∑' Opt : core.Opt, (if (f (Opt, msg)).isSome then (1 : ℝ≥0∞) else 0) :=
    (tsum_fintype _).symm
  rw [ht]
  exact tsum_comp_le_tsum_of_injective (f := fun Opt : core.Opt => (Opt, msg))
    (fun a b h => (Prod.mk.inj h).1)
    (fun d : core.Opt × List Byte => if (f d).isSome then (1 : ℝ≥0∞) else 0)

/-! ### Known seeds -/

theorem seeds_empty : seeds core ∅ = 0 := by
  simp [seeds, KnownSeed, QueryCache.empty_apply]

/-! ### Distinct prepared instances -/

variable {core}

/-- The prepared instances of a hardware state are pairwise distinct. -/
def Nodup (hst : HwState gp core) : Prop :=
  Function.Injective fun i : Fin gp.params.B => hst[i].inst

/-- The slot lookup fails iff no slot holds the instance. -/
theorem findSlot_eq_none_iff (hst : HwState gp core) (I : ForsInstance gp.params.toParams) :
    hst.findSlot I = none ↔ ∀ i : Fin gp.params.B, hst[i].inst ≠ I := by
  unfold HwState.findSlot
  rw [Vector.findFinIdx?_eq_none_iff]
  constructor
  · intro h i hi
    exact h _ (Vector.mem_map.2 ⟨hst[i], Vector.mem_iff_getElem.2 ⟨i, i.isLt, rfl⟩, rfl⟩)
      (decide_eq_true hi)
  · rintro h _ hx
    obtain ⟨a, ha, rfl⟩ := Vector.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.1 ha
    simpa using h ⟨i, hi⟩

/-- Replacing slot `i` of a state with distinct instances keeps them distinct iff the new
instance differs from the other slots. -/
theorem nodup_set_iff {hst : HwState gp core} (h : Nodup hst) (i : Fin gp.params.B)
    (x : Prepared gp core) :
    Nodup (hst.set i x) ↔ ∀ j : Fin gp.params.B, j ≠ i → hst[j].inst ≠ x.inst := by
  unfold Nodup
  constructor
  · intro hinj j hji hjx
    apply hji
    apply hinj
    show (hst.set i x)[j].inst = (hst.set i x)[i].inst
    simp only [Fin.getElem_fin, Vector.getElem_set, ite_true]
    rw [ite_eq_right (fun h => hji (Fin.ext h).symm)]
    exact hjx
  · intro hx j k hjk
    simp only [Fin.getElem_fin, Vector.getElem_set] at hjk
    by_cases hj : (i : ℕ) = j <;> by_cases hk : (i : ℕ) = k
    · exact Fin.ext (hj.symm.trans hk)
    · rw [ite_eq_left hj, ite_eq_right hk] at hjk
      exact absurd hjk.symm (hx k fun h => hk (congrArg Fin.val h).symm)
    · rw [ite_eq_right hj, ite_eq_left hk] at hjk
      exact absurd hjk (hx j fun h => hj (congrArg Fin.val h).symm)
    · rw [ite_eq_right hj, ite_eq_right hk] at hjk
      exact h hjk

/-- A uniform replacement instance for slot `i` collides with one of the other `B - 1` slots
with probability at most `(B - 1)/2^h`. -/
theorem sum_refill_le {hst : HwState gp core} (i : Fin gp.params.B) :
    ∑ I' : Inst gp, qInst gp *
        (if ∀ j : Fin gp.params.B, j ≠ i → hst[j].inst ≠ I' then (0 : ℝ≥0∞) else 1) ≤
      ((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h := by
  classical
  have hpt : ∀ I' : Inst gp,
      (if ∀ j : Fin gp.params.B, j ≠ i → hst[j].inst ≠ I' then (0 : ℝ≥0∞) else 1) ≤
        ∑ j ∈ Finset.univ.erase i, if hst[j].inst = I' then 1 else 0 := by
    intro I'
    split_ifs with hI
    · exact zero_le
    · simp only [not_forall, not_not] at hI
      obtain ⟨j, hji, hj⟩ := hI
      calc (1 : ℝ≥0∞) = if hst[j].inst = I' then 1 else 0 := by rw [ite_eq_left hj]
        _ ≤ _ := Finset.single_le_sum (f := fun j => if hst[j].inst = I' then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩)
  calc ∑ I' : Inst gp, qInst gp *
        (if ∀ j : Fin gp.params.B, j ≠ i → hst[j].inst ≠ I' then (0 : ℝ≥0∞) else 1)
      ≤ ∑ I' : Inst gp, qInst gp * ∑ j ∈ Finset.univ.erase i,
          if hst[j].inst = I' then (1 : ℝ≥0∞) else 0 :=
        Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left (hpt I') zero_le
    _ = ∑ j ∈ Finset.univ.erase i, ∑ I' : Inst gp,
          qInst gp * if hst[j].inst = I' then (1 : ℝ≥0∞) else 0 := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ _j ∈ Finset.univ.erase i, qInst gp := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single hst[j].inst (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one]
    _ = ((gp.params.B - 1 : ℕ) : ℝ≥0∞) / 2 ^ gp.params.toParams.h := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, qInst, card_Inst, div_eq_mul_inv]

/-- A uniform digest selects none of `B` distinct prepared instances with probability
`1 - B/2^h`. -/
theorem sum_miss_le {hst : HwState gp core} (h : Nodup hst) :
    ∑ y : Dig gp, (Fintype.card (Dig gp) : ℝ≥0∞)⁻¹ *
        (if hst.findSlot (instOf y) = none then (1 : ℝ≥0∞) else 0) ≤
      1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h := by
  classical
  have h1 := sum_uniform_digest (gp := gp)
    (fun I _ => if hst.findSlot I = none then (1 : ℝ≥0∞) else 0)
  rw [h1]
  have h2 : ∀ I : Inst gp, ∑ _ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) *
        (if hst.findSlot I = none then (1 : ℝ≥0∞) else 0) =
      qInst gp * (if hst.findSlot I = none then (1 : ℝ≥0∞) else 0) := by
    intro I
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_prod_pLeaf, mul_one]
  simp_rw [h2]
  set S : Finset (Inst gp) := Finset.univ.image fun j : Fin gp.params.B => hst[j].inst with hS
  have hSc : S.card = gp.params.B := by
    rw [hS, Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]
  have h3 : ∀ I : Inst gp, (if hst.findSlot I = none then (1 : ℝ≥0∞) else 0) =
      if I ∈ Sᶜ then 1 else 0 := by
    intro I
    have hiff : hst.findSlot I = none ↔ I ∈ Sᶜ := by
      rw [findSlot_eq_none_iff]
      simp [hS, eq_comm]
    simp only [hiff]
  simp_rw [h3]
  rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_compl, hSc]
  have hB : gp.params.B ≤ Fintype.card (Inst gp) := hSc ▸ Finset.card_le_univ S
  rw [ENNReal.natCast_sub, qInst, card_Inst]
  have h2h : (2 : ℝ≥0∞) ^ gp.params.toParams.h ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2h' : (2 : ℝ≥0∞) ^ gp.params.toParams.h ≠ ⊤ := pow_ne_top ENNReal.ofNat_ne_top
  rw [ENNReal.mul_sub (fun _ _ => ENNReal.inv_ne_top.2 h2h), ENNReal.inv_mul_cancel h2h h2h',
    div_eq_mul_inv, mul_comm]

/-- The map from the leaf vector of a uniform digest is immaterial: wrapper of `sum_miss_le` in
the form produced by `expect_uniform`. -/
theorem expect_uniform_miss_le [SampleableType (Bytes gp.params.toParams.m)]
    {hst : HwState gp core} (h : Nodup hst) :
    expect ($ᵗ Dig gp : ProbComp (Dig gp))
        (fun y => if hst.findSlot (instOf y) = none then (1 : ℝ≥0∞) else 0) ≤
      1 - (gp.params.B : ℝ≥0∞) / 2 ^ gp.params.toParams.h := by
  rw [expect_uniform]
  exact sum_miss_le h

/-! ### `Boot`: `B` uniform instances are distinct but with probability `C(B,2)/2^h` -/

/-- `n` independent uniform elements of `α` are not pairwise distinct with probability at most
`C(n,2)/|α|`. -/
theorem sum_fun_notInj_le (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] : ∀ n : ℕ,
    ∑ g : Fin n → α, (Fintype.card α : ℝ≥0∞)⁻¹ ^ n *
        (if Function.Injective g then (0 : ℝ≥0∞) else 1) ≤
      (n.choose 2 : ℝ≥0∞) / Fintype.card α
  | 0 => by
      simp [Function.injective_of_subsingleton]
  | n + 1 => by
      classical
      set q : ℝ≥0∞ := (Fintype.card α : ℝ≥0∞)⁻¹ with hq
      have hq1 : ∑ _a : α, q = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq,
          ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (natCast_ne_top _)]
      have hqn : ∑ _g : Fin n → α, q ^ n = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          hq, ← ENNReal.inv_pow, ← Nat.cast_pow,
          ENNReal.mul_inv_cancel (by exact_mod_cast (pow_pos Fintype.card_pos _).ne')
            (natCast_ne_top _)]
      rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => α)
        (fun p => q ^ (n + 1) * (if Function.Injective (Fin.cons p.1 p.2) then (0 : ℝ≥0∞) else 1))
        _ (fun p => rfl), Fintype.sum_prod_type]
      simp_rw [Fin.cons_injective_iff]
      have hpt : ∀ (a : α) (g : Fin n → α),
          (if a ∉ Set.range g ∧ Function.Injective g then (0 : ℝ≥0∞) else 1) ≤
            (if Function.Injective g then (0 : ℝ≥0∞) else 1) +
              if a ∈ Finset.univ.image g then 1 else 0 := by
        intro a g
        by_cases hg : Function.Injective g <;> by_cases ha : a ∈ Set.range g
        · have : a ∈ Finset.univ.image g := by
            obtain ⟨i, rfl⟩ := ha; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          simp [hg, ha, this]
        · simp [hg, ha]
        · simp [hg]
        · simp [hg]
      calc ∑ a : α, ∑ g : Fin n → α, q ^ (n + 1) *
            (if a ∉ Set.range g ∧ Function.Injective g then (0 : ℝ≥0∞) else 1)
          ≤ ∑ a : α, ∑ g : Fin n → α, q ^ (n + 1) *
            ((if Function.Injective g then (0 : ℝ≥0∞) else 1) +
              if a ∈ Finset.univ.image g then 1 else 0) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun g _ =>
              mul_le_mul_of_nonneg_left (hpt a g) zero_le
        _ = ∑ a : α, q * ∑ g : Fin n → α, q ^ n * (if Function.Injective g then (0 : ℝ≥0∞) else 1) +
            ∑ g : Fin n → α, q ^ n * ∑ a : α, q * (if a ∈ Finset.univ.image g then 1 else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, pow_succ]
            rw [Finset.sum_comm (f := fun a g => q ^ n * q * (if a ∈ Finset.univ.image g then (1 : ℝ≥0∞) else 0))]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => by ring)
              (Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => by ring)
        _ ≤ ∑ _a : α, q * ((n.choose 2 : ℝ≥0∞) / Fintype.card α) +
            ∑ _g : Fin n → α, q ^ n * ((n : ℝ≥0∞) / Fintype.card α) := by
            refine add_le_add (Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (sum_fun_notInj_le α n) zero_le)
              (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ zero_le)
            rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
              div_eq_mul_inv, mul_comm, hq]
            refine mul_le_mul_of_nonneg_right ?_ zero_le
            exact_mod_cast (Finset.card_image_le.trans (by simp))
        _ = (n.choose 2 : ℝ≥0∞) / Fintype.card α + (n : ℝ≥0∞) / Fintype.card α := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, hq1, hqn, one_mul, one_mul]
        _ = ((n + 1).choose 2 : ℝ≥0∞) / Fintype.card α := by
            rw [ENNReal.div_add_div_same, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add,
              add_comm]

/-- `B` uniform instances are not pairwise distinct with probability at most `C(B,2)/2^h`. -/
theorem sum_boot_le :
    ∑ v : Vector (Inst gp) gp.params.B, (Fintype.card (Vector (Inst gp) gp.params.B) : ℝ≥0∞)⁻¹ *
        (if Function.Injective (fun i : Fin gp.params.B => v[i]) then (0 : ℝ≥0∞) else 1) ≤
      (gp.params.B.choose 2 : ℝ≥0∞) / 2 ^ gp.params.toParams.h := by
  classical
  have hcard : (Fintype.card (Vector (Inst gp) gp.params.B) : ℝ≥0∞)⁻¹ =
      (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹ ^ gp.params.B := by
    rw [Fintype.card_congr (arrayVectorEquivFin (Inst gp) gp.params.B), Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  rw [← card_Inst]
  refine (le_of_eq ?_).trans (sum_fun_notInj_le (Inst gp) gp.params.B)
  refine Fintype.sum_equiv (arrayVectorEquivFin (Inst gp) gp.params.B) _ _ fun v => ?_
  rw [hcard]
  rfl

end SphincsG.HW.Proof.Corr
