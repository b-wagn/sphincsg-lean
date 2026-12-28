import SphincsG.HW.Proof.QueryBounds.ThashOnly
import SphincsG.HW.Reductions

/-!
# Query-counting toolkit and the query budgets of the scheme's subroutines

Generic transfer lemmas for `IsQueryBoundP` (through simulation with per-step costs, through
`embed`, through lifted uniform sampling and `Vector.ofFnM`), and the query budgets of the
scheme's subroutines: key generation, `HTSign`, `FORSSign`, `prepare`, `Boot` make no `H_msg`
and no `H^grind` queries (`Proof/QueryBounds/ThashOnly.lean`); `Grind` makes no `T_ℓ` queries.
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR

namespace SphincsG.HW.Proof

universe u

/-! ### Generic transfer lemmas -/

/-- `StateT.lift` applied to a state, without `run`. -/
@[simp] theorem StateT.lift_apply' {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α) s = x >>= fun a => pure (a, s) := rfl

section generic

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ α β : Type}

theorem isQueryBoundP_bind_zero {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α}
    {ob : α → OracleComp spec β} (h : IsQueryBoundP oa p 0)
    (h' : ∀ x, IsQueryBoundP (ob x) p 0) : IsQueryBoundP (oa >>= ob) p 0 :=
  isQueryBoundP_bind h fun x _ => h' x

theorem isQueryBoundP_bind_zero_left {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α}
    {ob : α → OracleComp spec β} {n : ℕ} (h : IsQueryBoundP oa p 0)
    (h' : ∀ x, IsQueryBoundP (ob x) p n) : IsQueryBoundP (oa >>= ob) p n := by
  simpa using isQueryBoundP_bind h fun x _ => h' x

theorem isQueryBoundP_bind_zero_right {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α}
    {ob : α → OracleComp spec β} {n : ℕ} (h : IsQueryBoundP oa p n)
    (h' : ∀ x, IsQueryBoundP (ob x) p 0) : IsQueryBoundP (oa >>= ob) p n := by
  simpa using isQueryBoundP_bind h fun x _ => h' x

/-- A single primitive query costs one if it satisfies the predicate and nothing otherwise. -/
theorem isQueryBoundP_liftM_query_ite {p : ι → Prop} [DecidablePred p] (t : spec.Domain) :
    IsQueryBoundP (liftM (spec.query t) : OracleComp spec _) p (if p t then 1 else 0) := by
  rw [isQueryBoundP_query_iff]
  intro h
  simp [h]

private theorem aux_mul_le {n k : ℕ} (hn : 0 < n) : k + (n - 1) * k ≤ n * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Nat.succ_mul, Nat.add_comm]

/-- Simulation transfer with two source predicates and per-step costs `k₁`, `k₂`. -/
theorem isQueryBoundP_simulateQ_run_of_step₂ {p₁ p₂ : ι → Prop} [DecidablePred p₁]
    [DecidablePred p₂] {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} {oa : OracleComp spec α}
    {n₁ n₂ k₁ k₂ : ℕ} (h₁ : IsQueryBoundP oa p₁ n₁) (h₂ : IsQueryBoundP oa p₂ n₂)
    (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) q
      ((if p₁ t then k₁ else 0) + (if p₂ t then k₂ else 0))) (s : σ) :
    IsQueryBoundP ((simulateQ impl oa).run s) q (n₁ * k₁ + n₂ * k₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ s with
  | pure x => simp [simulateQ_pure]
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h₁ h₂
      rw [simulateQ_query_bind, StateT.run_bind]
      have hrest : ∀ x ∈ support ((impl t).run s),
          IsQueryBoundP ((simulateQ impl (mx x.1)).run x.2) q
            ((if p₁ t then n₁ - 1 else n₁) * k₁ + (if p₂ t then n₂ - 1 else n₂) * k₂) :=
        fun x _ => ih x.1 (h₁.2 x.1) (h₂.2 x.1) x.2
      refine (isQueryBoundP_bind (hstep t s) hrest).mono ?_
      by_cases hp₁ : p₁ t <;> by_cases hp₂ : p₂ t <;> simp only [hp₁, hp₂, ite_true, ite_false]
      · have hn₁ := h₁.1.resolve_left (not_not.mpr hp₁)
        have hn₂ := h₂.1.resolve_left (not_not.mpr hp₂)
        have := aux_mul_le (k := k₁) hn₁
        have := aux_mul_le (k := k₂) hn₂
        omega
      · have hn₁ := h₁.1.resolve_left (not_not.mpr hp₁)
        have := aux_mul_le (k := k₁) hn₁
        omega
      · have hn₂ := h₂.1.resolve_left (not_not.mpr hp₂)
        have := aux_mul_le (k := k₂) hn₂
        omega
      · omega

/-- Simulation transfer with one source predicate and per-step cost `k`. -/
theorem isQueryBoundP_simulateQ_run_of_step_mul {p : ι → Prop} [DecidablePred p]
    {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} {oa : OracleComp spec α}
    {n k : ℕ} (h : IsQueryBoundP oa p n)
    (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) q (if p t then k else 0)) (s : σ) :
    IsQueryBoundP ((simulateQ impl oa).run s) q (n * k) := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure x => simp [simulateQ_pure]
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rw [simulateQ_query_bind, StateT.run_bind]
      have hrest : ∀ x ∈ support ((impl t).run s),
          IsQueryBoundP ((simulateQ impl (mx x.1)).run x.2) q ((if p t then n - 1 else n) * k) :=
        fun x _ => ih x.1 (h.2 x.1) x.2
      refine (isQueryBoundP_bind (hstep t s) hrest).mono ?_
      by_cases hp : p t <;> simp only [hp, ite_true, ite_false]
      · exact aux_mul_le (h.1.resolve_left (not_not.mpr hp))
      · omega

/-- Zero-cost simulation steps give a zero-query simulation. -/
theorem isQueryBoundP_simulateQ_run_zero {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} (oa : OracleComp spec α)
    (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) q 0) (s : σ) :
    IsQueryBoundP ((simulateQ impl oa).run s) q 0 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp [simulateQ_pure]
  | query_bind t mx ih =>
      rw [simulateQ_query_bind, StateT.run_bind]
      exact isQueryBoundP_bind_zero (hstep t s) fun x => ih x.1 x.2

/-- `Vector.ofFnM` of components costing `k` each costs `n * k`. -/
theorem isQueryBoundP_ofFnM {p : ι → Prop} [DecidablePred p] {k : ℕ} :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec α), (∀ i, IsQueryBoundP (f i) p k) →
      IsQueryBoundP (Vector.ofFnM f) p (n * k)
  | 0, f, _ => by simp
  | n + 1, f, h => by
      rw [Vector.ofFnM_succ']
      refine (isQueryBoundP_bind (h 0) fun a _ =>
        isQueryBoundP_bind_zero_right (isQueryBoundP_ofFnM (fun i => f i.succ) fun i => h i.succ)
          fun _ => isQueryBoundP_pure _ _ _).mono ?_
      simp [Nat.succ_mul, Nat.add_comm]

end generic

/-! ### Transfer through the embeddings of the reductions -/

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- A bound on a scheme program transfers to its embedding into a reduction's world. -/
theorem isQueryBoundP_embed {κ : Type} (X : OracleSpec κ)
    (P : (romSpec core + X).Domain → Prop) [DecidablePred P] {α : Type}
    (x : OracleComp (romSpec core) α) {n : ℕ} (h : IsQueryBoundP x (fun t => P (.inl t)) n) :
    IsQueryBoundP (embed core X x) P n := by
  induction x using OracleComp.inductionOn generalizing n with
  | pure a => simp [embed]
  | query_bind t oa ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      simp only [embed, simulateQ_bind, simulateQ_spec_query]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩

/-- A bound on a forgery adversary transfers to its embedding into a reduction's world. -/
theorem isQueryBoundP_embedHw {κ : Type} (X : OracleSpec κ)
    (P : (romSpec core + hwSpec' core).Domain → Prop) [DecidablePred P]
    (P' : ((romSpec core + X) + hwSpec' core).Domain → Prop) [DecidablePred P']
    (hl : ∀ t, P' (.inl (.inl t)) ↔ P (.inl t)) (hr : ∀ t, P' (.inr t) ↔ P (.inr t))
    {α : Type} (oa : OracleComp (romSpec core + hwSpec' core) α) {n : ℕ}
    (h : IsQueryBoundP oa P n) : IsQueryBoundP (embedHw core X oa) P' n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [embedHw]
  | query_bind t oa ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rcases t with t | t
      · simp only [embedHw, simulateQ_bind, simulateQ_spec_query]
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨by simpa [hl] using h.1, fun u => ?_⟩
        have := ih u (h.2 u)
        rw [embedHw] at this
        simpa [hl] using this
      · simp only [embedHw, simulateQ_bind, simulateQ_spec_query]
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨by simpa [hr] using h.1, fun u => ?_⟩
        have := ih u (h.2 u)
        rw [embedHw] at this
        simpa [hr] using this

/-- A lifted `ProbComp` only makes uniform-sampling queries. -/
theorem isQueryBoundP_liftM_probComp {κ : Type} {X : OracleSpec κ}
    (P : (unifSpec + X).Domain → Prop) [DecidablePred P] (hU : ∀ n, ¬ P (.inl n)) {α : Type}
    (oa : ProbComp α) : IsQueryBoundP (liftM oa : OracleComp (unifSpec + X) α) P 0 := by
  rw [← liftComp_eq_liftM, liftComp_def]
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query,
        isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hU t), fun u => by simpa [hU] using ih u⟩

/-! ### The query predicates -/

theorem isHmsgQuery_inl_iff {κ κ' : Type} (t : (romSpec core).Domain) :
    IsHmsgQuery core (κ := κ) (.inl t) ↔ IsHmsgQuery core (κ := κ') (.inl t) := by
  rcases t with n | (q | g)
  · simp [IsHmsgQuery]
  · cases q <;> simp [IsHmsgQuery]
  · simp [IsHmsgQuery]

theorem isGrindQuery_inl_iff {κ κ' : Type} (t : (romSpec core).Domain) :
    IsGrindQuery core (κ := κ) (.inl t) ↔ IsGrindQuery core (κ := κ') (.inl t) := by
  rcases t with n | (q | g)
  · simp [IsGrindQuery]
  · cases q <;> simp [IsGrindQuery]
  · simp [IsGrindQuery]

theorem isThashQuery_inl_iff {κ κ' : Type} (t : (romSpec core).Domain) :
    IsThashQuery core (κ := κ) (.inl t) ↔ IsThashQuery core (κ := κ') (.inl t) := by
  rcases t with n | (q | g)
  · simp [IsThashQuery]
  · cases q <;> simp [IsThashQuery]
  · simp [IsThashQuery]

@[simp] theorem not_isHmsgQuery_inr {κ : Type} (t : κ) : ¬ IsHmsgQuery core (κ := κ) (.inr t) := by
  simp [IsHmsgQuery]

theorem not_isHmsgQuery_unif {κ : Type} (n : ℕ) : ¬ IsHmsgQuery core (κ := κ) (.inl (.inl n)) := by
  simp [IsHmsgQuery]

theorem not_isHmsgQuery_thash {κ : Type} (pk : core.PkSeed) (k : core.AdrsKey) (ys : List core.Y) :
    ¬ IsHmsgQuery core (κ := κ) (.inl (.inr (.inl (.thash pk k ys)))) := by
  simp [IsHmsgQuery]

theorem not_isGrindQuery_unif {κ : Type} (n : ℕ) :
    ¬ IsGrindQuery core (κ := κ) (.inl (.inl n)) := by
  simp [IsGrindQuery]

theorem not_isGrindQuery_thash {κ : Type} (pk : core.PkSeed) (k : core.AdrsKey)
    (ys : List core.Y) : ¬ IsGrindQuery core (κ := κ) (.inl (.inr (.inl (.thash pk k ys)))) := by
  simp [IsGrindQuery]

theorem not_isThashQuery_unif {κ : Type} (n : ℕ) :
    ¬ IsThashQuery core (κ := κ) (.inl (.inl n)) := by
  simp [IsThashQuery]

theorem not_isThashQuery_hmsg {κ : Type} (R : core.Y) (s : core.PkSeed) (t : core.Y)
    (msg : List Byte) : ¬ IsThashQuery core (κ := κ) (.inl (.inr (.inl (.hmsg R s t msg)))) := by
  simp [IsThashQuery]

theorem not_isThashQuery_grind {κ : Type} (d : core.W × ℕ) :
    ¬ IsThashQuery core (κ := κ) (.inl (.inr (.inr d))) := by
  simp [IsThashQuery]

@[simp] theorem not_isGrindQuery_inr {κ : Type} (t : κ) :
    ¬ IsGrindQuery core (κ := κ) (.inr t) := by
  simp [IsGrindQuery]

@[simp] theorem not_isThashQuery_inr {κ : Type} (t : κ) :
    ¬ IsThashQuery core (κ := κ) (.inr t) := by
  simp [IsThashQuery]

/-! ### Query budgets of the scheme's subroutines -/

section subroutines

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  (P : (romSpec core).Domain → Prop) [DecidablePred P]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H^grind` as a primitive query. -/
theorem hgrind_eq (W : core.W) (ctr : ℕ) :
    (hgrind core W ctr : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (.inr (W, ctr)))) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `H_msg` as a primitive query. -/
theorem hmsg_eq' (R : core.Y) (s : core.PkSeed) (t : core.Y) (msg : List Byte) :
    (PublicHash.hmsg core R s t msg : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (.inl (.hmsg R s t msg)))) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hmsg_isQueryBoundP (R : core.Y) (s : core.PkSeed) (t : core.Y) (msg : List Byte) :
    IsQueryBoundP (PublicHash.hmsg core R s t msg : OracleComp (romSpec core) _) P
      (if P (.inr (.inl (.hmsg R s t msg))) then 1 else 0) := by
  rw [hmsg_eq']
  exact isQueryBoundP_liftM_query_ite _

variable (hT : ∀ pk k ys, ¬ P (.inr (.inl (.thash pk k ys)))) (hU : ∀ n, ¬ P (.inl n))

include hT in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem forsSign_zero (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams)
    (md : Digest gp) : IsQueryBoundP (forsSign core sk I md : OracleComp (romSpec core) _) P 0 := by
  unfold forsSign
  rw [forsSignM_eq]
  exact thashHom_isQueryBoundP_zero core P hT _

include hT in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem htSign_zero (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams) :
    IsQueryBoundP (htSign core sk I : OracleComp (romSpec core) _) P 0 := by
  unfold htSign
  refine isQueryBoundP_bind_zero ?_ fun forsPk => ?_
  · rw [forsPkGenM_eq]
    exact thashHom_isQueryBoundP_zero core P hT _
  · rw [signM_eq]
    exact thashHom_isQueryBoundP_zero core P hT _

include hT in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem prepare_zero (sk : SecretKeyCore core) (I : ForsInstance gp.params.toParams) :
    IsQueryBoundP (prepare core sk I : OracleComp (romSpec core) _) P 0 :=
  isQueryBoundP_bind_zero (htSign_zero core P hT sk I) fun _ => isQueryBoundP_pure _ _ _

include hT in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem prepareAll_zero (sk : SecretKeyCore core)
    (Is : Vector (ForsInstance gp.params.toParams) gp.params.B) :
    IsQueryBoundP (prepareAll core sk Is : OracleComp (romSpec core) _) P 0 := by
  unfold prepareAll
  refine isQueryBoundP_bind_zero ?_ fun _ => isQueryBoundP_pure _ _ _
  simpa using isQueryBoundP_ofFnM (k := 0) _ fun i => htSign_zero core P hT sk Is[i]

include hT hU in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem boot_zero (sk : SecretKeyCore core) :
    IsQueryBoundP (boot core sk : OracleComp (romSpec core) _) P 0 := by
  unfold boot
  exact isQueryBoundP_bind_zero (isQueryBoundP_liftM_probComp P hU _) fun Is =>
    prepareAll_zero core P hT sk Is

include hT hU in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem keygen_zero : IsQueryBoundP (keygen core : OracleComp (romSpec core) _) P 0 := by
  unfold keygen GeneralScheme.keygenInternalM
  refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_probComp P hU _) fun _ => ?_
  refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_probComp P hU _) fun _ => ?_
  refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_probComp P hU _) fun _ => ?_
  refine isQueryBoundP_bind_zero ?_ fun _ => isQueryBoundP_pure _ _ _
  rw [rootM_eq]
  exact thashHom_isQueryBoundP_zero core P hT _

variable (hG : ∀ d, ¬ P (.inr (.inr d)))
  (hH : ∀ R s t msg, ¬ P (.inr (.inl (.hmsg R s t msg))))

include hG hH in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem grindFrom_zero (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) : ∀ (ctr fuel : ℕ),
    IsQueryBoundP (grindFrom core pk hst msg W ctr fuel : OracleComp (romSpec core) _) P 0
  | _, 0 => by simp [grindFrom]
  | ctr, fuel + 1 => by
      simp only [grindFrom, grindStep, bind_assoc, pure_bind]
      refine isQueryBoundP_bind_zero ?_ fun R => isQueryBoundP_bind_zero ?_ fun d => ?_
      · rw [hgrind_eq, isQueryBoundP_query_iff]
        simp [hG]
      · rw [hmsg_eq', isQueryBoundP_query_iff]
        simp [hH]
      · split
        · exact isQueryBoundP_pure _ _ _
        · exact grindFrom_zero pk hst msg W (ctr + 1) fuel

include hG hH in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem grind_zero (pk : PublicKeyCore core) (hst : HwState gp core) (msg : List Byte)
    (W : core.W) : IsQueryBoundP (grind core pk hst msg W : OracleComp (romSpec core) _) P 0 :=
  grindFrom_zero core P hG hH pk hst msg W 0 gp.params.L

end subroutines

end SphincsG.HW.Proof
