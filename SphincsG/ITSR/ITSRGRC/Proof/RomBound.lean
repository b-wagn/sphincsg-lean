import SphincsG.ITSR.ITSRGRC.Proof.Rom.Loop

/-!
# The ITSR-GRC bound in the random-oracle model

This file states a bound on the ITSR-GRC advantage of SPHINCS-G's hash functions when `H_msg`
and `H^grind` are random oracles (`itsrgrc_rom_bound`) and assembles its proof from the modules
in `Rom/`. It is the first of two proofs; the security statement uses the tighter bound
`itsrgrc_rom_bound_tight` (`SphincsG.ITSR.ITSRGRC.Proof.Union`), whose proof reuses the modules in `Rom/`
but not this file.

## The bound

For an adversary making at most `q₁` resets, `q₂` target queries, `qH` queries to `H_msg` and
`qG` queries to `H^grind`, with `N := B (q₁ + 1) + q₂` the number of *presences* (instances
ever placed into the prepared list: `B` initially, `B` per reset, one per successful target) and
`F := qH + 1 + L q₂` the number of *candidates* (`H_msg` digests ever drawn: the adversary's
queries, its final output, and the up to `L q₂` digests of the grinding attempts),

  Adv ≤ F · Σ_{θ=0}^{F} C(F,θ) (L q₂ / (2^h |Y|))^θ ·
            Σ_{γ=0}^{N} C(N,γ) 2^{-hγ} (1 - 2^{-h})^{N-γ} · (1 - (1 - 2^{-a})^{γ+θ})^k
        + q₂ (qG + q₂) / |𝒲|.

The `θ = 0` summand is the Hülsing–Kudinov ITSR bound with "signatures on the candidate's
instance" replaced by "presences of the candidate's instance", and with every candidate counted
(a failed attempt's digest stays hidden in the random oracle's table, and the adversary may later
query it). `γ` presences of the candidate's instance yield at most `γ` targets on it, each
revealing one uniform leaf per tree, and `1 - (1 - 2^{-a})^γ` is the probability that a fixed
leaf is among `γ` uniform ones.

The summands `θ ≥ 1` pay for *landings*: a grinding attempt whose randomizer lands on a pair the
adversary has already hashed turns that pair into a target, whose leaves may coincide with those
of other candidates on its instance. A candidate lands on a given instance with probability
`2^{-h}` and is turned into a target by one of the at most `L q₂` attempts with probability at
most `L q₂ / |Y|` each; each such event acts as one more presence, and the sum over `θ` is the
union bound over these events. For wallet parameters the correction is negligible.

The last term is the probability that a target's grind seed `W` has a cached `H^grind(W, ·)`
value (so its randomizers are not fresh); this run is charged in full.

## Proof

`Rom/Game.lean` rewrites the experiment as one simulation of the adversary (followed by the hash
of its output) by an explicit handler with a known-seed flag. `Rom/State.lean` defines the
potential on the handler's state: each candidate's covering term is averaged, union-bound style,
over which other candidates on its instance may be revealed by a landing (`powSum`) and over how
many future candidates may land and be revealed (`Fterm`). `Rom/Steps.lean`, `Rom/Fresh.lean`,
`Rom/Target.lean` and `Rom/Loop.lean` prove that no query increases the potential in expectation
(`step_all`), and `Rom/Potential.lean` turns that into the bound; the initial potential is the
right-hand side above (`Φ_init_expect`). The main theorem (`SphincsG.HW.Proof.Main`) applies it to
the reduction B₂ at the adversary's budget, where it is the statement's `romTerm`.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof



/-! ### The bound

The closed form `itsrgrcBound` is defined in `ITSRGRC/ClosedForm.lean`. This is the first
proof of a random-oracle bound on ITSR-GRC; the security statement uses the tighter bound
`itsrgrc_rom_bound_tight` of `SphincsG.ITSR.ITSRGRC.Proof.Union` instead, and this theorem is kept as an
independent result. -/

/-! ### The initial potential -/

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem revealed_nil (I : Inst gp) (j : Fin gp.params.toParams.k) :
    revealed core [] I j = ∅ := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hmsgSet_empty : hmsgSet core (∅ : Cache core) = ∅ := by
  ext RM
  simp [mem_hmsgSet, QueryCache.empty_apply]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem seeds_empty : seeds core (∅ : Cache core) = 0 := by
  unfold seeds
  rw [tsum_eq_zero_iff]
  intro W
  rw [ite_eq_right]
  rintro ⟨ctr, -, h⟩
  simp [QueryCache.empty_apply] at h

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem σIS_init (Prep : ITSRGRC.Prepared (Inst gp) gp.params.B) (I : Inst gp) :
    σIS core (init core Prep) I ∅ = fun _ => 0 := by
  funext j
  unfold σIS selT
  simp [init, revealed_nil]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The initial potential: no candidates, `Fcnt` future candidates, no known seeds. -/
theorem Φ_init (Prep : ITSRGRC.Prepared (Inst gp) gp.params.B) (b : Budget) :
    Φ core b (init core Prep) =
      ((Fcnt gp b : ℕ) : ℝ≥0∞) * (qInst gp * ∑ I, Fterm (pLeaf gp) (qInst gp)
          (fun _ : Fin gp.params.toParams.k => (0 : ℝ≥0∞)) (uCount Prep I) (nDraws gp b)
          (xw gp (wgt core b)) (Fcnt gp b)) +
      (b.target : ℝ≥0∞) * (b.grind + b.target) / cardW core := by
  have hfin : (hmsgSet core (init core Prep).cache).Finite := by
    show (hmsgSet core (∅ : Cache core)).Finite
    rw [hmsgSet_empty]; exact Set.finite_empty
  have hE : hfin.toFinset = ∅ := by
    ext RM
    simp [Set.Finite.mem_toFinset, mem_hmsgSet, init, QueryCache.empty_apply]
  rw [Φ_of_finite core b (s := init core Prep) rfl hfin, hE]
  unfold ΦE candSumT avgA instA
  simp only [Finset.sum_empty, zero_add, powSum_empty, gI, cind_empty, one_mul, σIS_init]
  show _ + (b.target : ℝ≥0∞) * (seeds core (∅ : Cache core) + b.grind + b.target) / cardW core = _
  rw [seeds_empty, zero_add]
  rfl

omit [SampleableType (Bytes gp.params.m)] in
/-- The covering term of a fresh instance with `θ` presences and all `N` draws to come. -/
theorem term_zero_eq_coverProbFrom (θ N : ℕ) :
    term (pLeaf gp) (qInst gp) (fun _ : Fin gp.params.toParams.k => (0 : ℝ≥0∞)) θ N =
      coverProbFrom θ N gp.params.toParams.k (qInst gp) (pLeaf gp) := by
  unfold term coverProbFrom binomExp treeTerm cov
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Finset.prod_const]

omit [SampleableType (Bytes gp.params.m)] in
theorem card_Inst : (Fintype.card (Inst gp) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ gp.params.toParams.h := by
  have hle : gp.params.toParams.hp ≤ gp.params.toParams.h := by
    rw [gp.valid.h_eq_layers]
    exact Nat.le_mul_of_pos_left _ gp.valid.d_pos
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.sub_add_cancel hle]
  push_cast
  rfl

omit [SampleableType (Bytes gp.params.m)] in
theorem card_Leaf : (Fintype.card (LeafIdx gp) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ gp.params.toParams.a := by
  rw [Fintype.card_fin]; push_cast; rfl

omit [SampleableType (Bytes gp.params.m)] in
/-- The expectation of the shifted term of a fresh instance over the uniform prepared list is the
landing-corrected covering probability. -/
theorem expect_Fterm_init (n : ℕ) (x : ℝ≥0∞) (F : ℕ) (I : Inst gp) :
    expect ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B : ProbComp (ITSRGRC.Prepared (Inst gp) gp.params.B))
        (fun P => Fterm (pLeaf gp) (qInst gp) (fun _ : Fin gp.params.toParams.k => (0 : ℝ≥0∞))
          (uCount P I) n x F) =
      landingCover F x (n + gp.params.B) gp.params.toParams.k (qInst gp) (pLeaf gp) := by
  unfold Fterm landingCover
  rw [expect_finset_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [expect_mul_left]
  congr 1
  unfold expect
  rw [tsum_fintype]
  have h := sum_uniform_prepared (gp := gp)
    (fun v => term (pLeaf gp) (qInst gp) (fun _ : Fin gp.params.toParams.k => (0 : ℝ≥0∞)) (v + θ) n) I
  beta_reduce at h
  rw [h, ← term_zero_eq_coverProbFrom, term_shift_add]
  congr 1
  funext γ
  rw [add_comm]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The expected initial potential is the bound.** -/
theorem Φ_init_expect [Fintype core.Y] [Fintype core.W] (q₁ q₂ qH qG : ℕ) :
    expect ($ᵗ ITSRGRC.Prepared (Inst gp) gp.params.B)
        (fun Prep => Φ core (qH + 1, qG, q₁, q₂) (init core Prep)) ≤
      itsrgrcBound gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
        (Nat.card core.W) := by
  simp_rw [Φ_init]
  rw [expect_add, expect_mul_left, expect_mul_left, expect_sum]
  simp_rw [expect_Fterm_init]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq : qInst gp * ((Fintype.card (Inst gp) : ℝ≥0∞) * landingCover (Fcnt gp (qH + 1, qG, q₁, q₂))
      (xw gp (wgt core (qH + 1, qG, q₁, q₂))) (nDraws gp (qH + 1, qG, q₁, q₂) + gp.params.B)
      gp.params.toParams.k (qInst gp) (pLeaf gp)) =
      landingCover (Fcnt gp (qH + 1, qG, q₁, q₂)) (xw gp (wgt core (qH + 1, qG, q₁, q₂)))
        (nDraws gp (qH + 1, qG, q₁, q₂) + gp.params.B) gp.params.toParams.k (qInst gp) (pLeaf gp) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_pos.ne')
      (natCast_ne_top _), one_mul]
  rw [hq]
  have hN : nDraws gp (qH + 1, qG, q₁, q₂) + gp.params.B = presenceCount gp.params.B q₁ q₂ := by
    simp [nDraws, presenceCount, Budget.reset, Budget.target]; ring
  have hF : Fcnt gp (qH + 1, qG, q₁, q₂) = candCount gp.params.L q₂ qH := by
    simp [Fcnt, candCount, Budget.hmsg, Budget.target]
  have hx : xw gp (wgt core (qH + 1, qG, q₁, q₂)) =
      ((2 : ℝ≥0∞) ^ gp.params.toParams.h)⁻¹ *
        ((gp.params.L : ℝ≥0∞) * q₂ / ((Nat.card core.Y : ℕ) : ℝ≥0∞)) := by
    simp only [xw, wgt, qInst, Budget.target, cardY, card_Inst]
  rw [hN, hF, hx]
  unfold itsrgrcBound
  rw [← card_Inst, ← card_Leaf]
  simp only [Budget.grind, Budget.target]
  exact add_le_add le_rfl (expect_const_le _ _)

/-! ### Budgets of the extended program -/

/-- The final `H_msg` query is cached in the final state. -/
theorem roStep_support (t : (hashSpec core).Domain) (s : FState core) (z)
    (hz : z ∈ support ((roStep core t).run s)) : z.2.cache t = some z.1 := by
  rw [roStep_run] at hz
  split at hz
  · rename_i u hu
    rw [mem_support_pure_iff] at hz; subst hz; exact hu
  · obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at hz; subst hz
    exact QueryCache.cacheQuery_self _ _ _

theorem ext_support_cache (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) (s : FState core) (z)
    (hz : z ∈ support ((simulateQ (KF core) (ext core adv Prep₀)).run s)) :
    z.2.cache (hIdx core z.1.1 z.1.2.1) = some z.1.2.2 := by
  unfold ext at hz
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, StateT.run_bind,
    StateT.run_pure] at hz
  obtain ⟨⟨⟨R, M⟩, s₁⟩, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  simp only [KF] at hz
  obtain ⟨⟨y, s₂⟩, hy, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rw [mem_support_pure_iff] at hz; subst hz
  exact roStep_support core (hIdx core R M) s₁ (y, s₂) hy

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The budget predicates of the main statement agree with the matcher predicates of the game. -/
theorem isResetQ_iff (t : (advSpec core).Domain) :
    (t matches .inr (.inl _)) ↔ IsResetQ core t := by
  rcases t with (_ | _) | (_ | _) <;> simp [IsResetQ]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem isTargetQ_iff (t : (advSpec core).Domain) :
    (t matches .inr (.inr _)) ↔ IsTargetQ core t := by
  rcases t with (_ | _) | (_ | _) <;> simp [IsTargetQ]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The extended program stays within the budget `(qH + 1, qG, q₁, q₂)`. -/
theorem ext_withinBudget (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (q₁ q₂ qH qG : ℕ) (hq : adv.QueryBound q₁ q₂) (hH : HmsgQueryBound adv qH)
    (hG : GrindQueryBound adv qG) (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    WithinBudget (P₁ := IsHmsgQuery core) (P₂ := IsGrindQuery core) (P₃ := IsResetQ core)
      (P₄ := IsTargetQ core) (ext core adv Prep₀) (qH + 1, qG, q₁, q₂) := by
  have htail : ∀ (P : (advSpec core).Domain → Prop) [DecidablePred P] (R : core.Y) (M : HmsgInput core),
      IsQueryBoundP ((liftM ((advSpec core).query (.inl (.inr (hIdx core R M)))) >>=
        fun y => pure (R, M, y)) : OracleComp (advSpec core) _) P
        (if P (.inl (.inr (hIdx core R M))) then 1 else 0) := by
    intro P _ R M
    rw [isQueryBoundP_query_bind_iff]
    split_ifs with h <;> simp [h]
  have hH1 : ∀ (R : core.Y) (M : HmsgInput core),
      IsQueryBoundP ((liftM ((advSpec core).query (.inl (.inr (hIdx core R M)))) >>=
        fun y => pure (R, M, y)) : OracleComp (advSpec core) _) (IsHmsgQuery core) 1 := by
    intro R M
    have := htail (IsHmsgQuery core) R M
    rwa [ite_eq_left (by simp [IsHmsgQuery])] at this
  have hG0 : ∀ (R : core.Y) (M : HmsgInput core),
      IsQueryBoundP ((liftM ((advSpec core).query (.inl (.inr (hIdx core R M)))) >>=
        fun y => pure (R, M, y)) : OracleComp (advSpec core) _) (IsGrindQuery core) 0 := by
    intro R M
    have := htail (IsGrindQuery core) R M
    rwa [ite_eq_right (by simp [IsGrindQuery])] at this
  have hR0 : ∀ (R : core.Y) (M : HmsgInput core),
      IsQueryBoundP ((liftM ((advSpec core).query (.inl (.inr (hIdx core R M)))) >>=
        fun y => pure (R, M, y)) : OracleComp (advSpec core) _) (IsResetQ core) 0 := by
    intro R M
    have := htail (IsResetQ core) R M
    rwa [ite_eq_right (by simp [IsResetQ])] at this
  have hT0 : ∀ (R : core.Y) (M : HmsgInput core),
      IsQueryBoundP ((liftM ((advSpec core).query (.inl (.inr (hIdx core R M)))) >>=
        fun y => pure (R, M, y)) : OracleComp (advSpec core) _) (IsTargetQ core) 0 := by
    intro R M
    have := htail (IsTargetQ core) R M
    rwa [ite_eq_right (by simp [IsTargetQ])] at this
  have hRes : IsQueryBoundP (adv.main Prep₀) (IsResetQ core) q₁ :=
    (isQueryBoundP_congr_pred fun t => by
      rcases t with (_ | _) | (_ | _) <;> simp [IsResetQ]).1 (hq Prep₀).1
  have hTar : IsQueryBoundP (adv.main Prep₀) (IsTargetQ core) q₂ :=
    (isQueryBoundP_congr_pred fun t => by
      rcases t with (_ | _) | (_ | _) <;> simp [IsTargetQ]).1 (hq Prep₀).2
  unfold ext
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isQueryBoundP_bind (m := 1) (hH Prep₀) fun RM _ => ?_
    obtain ⟨R, M⟩ := RM
    exact hH1 R M
  · refine isQueryBoundP_bind (m := 0) (hG Prep₀) fun RM _ => ?_
    obtain ⟨R, M⟩ := RM
    exact hG0 R M
  · refine isQueryBoundP_bind (m := 0) hRes fun RM _ => ?_
    obtain ⟨R, M⟩ := RM
    exact hR0 R M
  · refine isQueryBoundP_bind (m := 0) hTar fun RM _ => ?_
    obtain ⟨R, M⟩ := RM
    exact hT0 R M

/-! ### The theorem -/

/-- **ITSR-GRC of `(H_msg, H^grind)` in the random-oracle model.** -/
theorem itsrgrc_rom_bound (adv : ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L)
    (q₁ q₂ qH qG : ℕ) (hq : adv.QueryBound q₁ q₂) (hH : HmsgQueryBound adv qH)
    (hG : GrindQueryBound adv qG) :
    ITSRGRC.advantage (runtime core) adv ≤
      itsrgrcBound gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
        (Nat.card core.W) := by
  let : Fintype core.Y := Fintype.ofFinite core.Y
  let : Fintype core.W := Fintype.ofFinite core.W
  rw [advantage_eq]
  refine le_trans ?_ (Φ_init_expect core q₁ q₂ qH qG)
  unfold expect
  refine tsum_le_tsum fun Prep₀ => mul_le_mul_of_nonneg_left ?_ zero_le
  -- the winning event implies the cached winning event
  refine (prEvent_mono_of_support _ _
    (fun z => WinsAt z ∧ z.2.cache (hIdx core z.1.1 z.1.2.1) = some z.1.2.2)
    fun z hz hw => ⟨hw, ext_support_cache core adv Prep₀ _ z hz⟩).trans ?_
  -- the potential bound
  refine probEvent_le_potential_budget (P₁ := IsHmsgQuery core) (P₂ := IsGrindQuery core)
    (P₃ := IsResetQ core) (P₄ := IsTargetQ core) (KF core) (Φ core) (Φ_mono core) ?_ _
    (fun z hz => one_le_Φ_of_wins core 0 z hz.1 hz.2) _ _ (ext_withinBudget core adv q₁ q₂ qH qG hq hH hG Prep₀) _
  intro t b s
  exact step_all core t b s

end SphincsG.ITSR.ITSRGRC.Proof
