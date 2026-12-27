import SphincsG.HW.Proof.QueryBounds.Basic
import SphincsG.HW.Proof.PrfIdeal
import SphincsG.HW.Reductions

/-!
# Query budgets of the reductions

The companion statements of the decomposition: the three reductions stay within budgets
determined by the adversary's budget.

* B₁ (`prfReduction`) makes at most `q_S` function queries (one per signing query).
* B₂ (`itsrReduction`) makes at most `q_B` resets (one per `Boot`; the initial hardware state
  comes from the game's initial prepared list) and `q_S` target queries, and forwards `H_msg` and
  `H^grind` queries one-to-one: its own subroutines only query `T_ℓ`
  (`Proof/QueryBounds/ThashOnly.lean`).
* B₃ (`forsHtReduction`) makes at most `B · (q_B + 1) + q_S` `HtSign` and `q_S` `ForsSign`
  queries, and forwards `T_ℓ` queries one-to-one: it never runs an SLH-DSA subroutine itself.
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR

namespace SphincsG.HW.Proof

open SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Shared pieces -/

/-- A program makes no query at indices where the predicate never holds. -/
theorem isQueryBoundP_zero_of_forall_not {ι : Type} {spec : OracleSpec ι} {P : ι → Prop}
    [DecidablePred P] (hP : ∀ t, ¬ P t) {α : Type} (x : OracleComp spec α) :
    IsQueryBoundP x P 0 := by
  induction x using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t oa ih =>
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hP t), fun u => by simpa [hP] using ih u⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- An embedded scheme program makes no game-oracle query. -/
theorem embed_zero_of_inl {κ : Type} (X : OracleSpec κ) (P : (romSpec core + X).Domain → Prop)
    [DecidablePred P] (hP : ∀ t, ¬ P (.inl t)) {α : Type} (x : OracleComp (romSpec core) α) :
    IsQueryBoundP (embed core X x) P 0 :=
  isQueryBoundP_embed core X P x (isQueryBoundP_zero_of_forall_not hP x)

/-- A lifted primitive query in `StateT`, run: cost one iff the predicate holds. -/
theorem lift_query_run_ite {ι : Type} {spec : OracleSpec ι} {σ : Type} (P : ι → Prop)
    [DecidablePred P] (t : spec.Domain) (s : σ) :
    IsQueryBoundP ((StateT.lift (liftM (spec.query t)) : StateT σ (OracleComp spec) _).run s) P
      (if P t then 1 else 0) := by
  rw [StateT.run_lift]
  exact isQueryBoundP_bind_zero_right (isQueryBoundP_liftM_query_ite t) fun _ =>
    isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The ambient forwarding step of the reductions. -/
theorem ambientImpl_run_ite {κ : Type} (X : OracleSpec κ) {σ : Type}
    (P : (romSpec core + X).Domain → Prop) [DecidablePred P] (t : (romSpec core).Domain) (s : σ) :
    IsQueryBoundP ((ambientImpl core X (σ := σ) t).run s) P (if P (.inl t) then 1 else 0) :=
  lift_query_run_ite P (.inl t) s

/-! ### Named query predicates

Every `(· matches …)` elaborates to its own matcher constant, so the predicates are named once
here and the adversary's budget is converted to them. -/

/-- `Boot` queries of a forgery adversary. -/
abbrev IsBootQ : (romSpec core + hwSpec' core).Domain → Prop := (· matches .inr (.inl _))

/-- `SigUpd` queries of a forgery adversary. -/
abbrev IsSigQ : (romSpec core + hwSpec' core).Domain → Prop := (· matches .inr (.inr _))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
theorem adv_boot_bound (adv : WSHS.UnforgeableAdversary (romScheme core)) (q : QueryBudget)
    (hq : adv.WithinBudget q) (pk : PublicKeyCore core) (hst : HwState gp core) :
    IsQueryBoundP (adv.main pk hst) (IsBootQ core) q.boot :=
  (isQueryBoundP_congr_pred fun t => by rcases t with t | ⟨⟩ | m <;> simp).1 (hq.1 pk hst).1

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
theorem adv_sig_bound (adv : WSHS.UnforgeableAdversary (romScheme core)) (q : QueryBudget)
    (hq : adv.WithinBudget q) (pk : PublicKeyCore core) (hst : HwState gp core) :
    IsQueryBoundP (adv.main pk hst) (IsSigQ core) q.sigUpd :=
  (isQueryBoundP_congr_pred fun t => by rcases t with t | ⟨⟩ | m <;> simp).1 (hq.1 pk hst).2

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The initial `Boot` followed by the adversary: one more `Boot` than the adversary. -/
theorem withBoot_boot_bound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (pk : PublicKeyCore core) (q : QueryBudget) (hq : adv.WithinBudget q) :
    IsQueryBoundP (withBoot core adv pk) (IsBootQ core) (q.boot + 1) := by
  unfold withBoot
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (Nat.succ_pos _), fun hst₀ => by simpa using adv_boot_bound core adv q hq pk hst₀⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The initial `Boot` is not a signing query. -/
theorem withBoot_sig_bound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (pk : PublicKeyCore core) (q : QueryBudget) (hq : adv.WithinBudget q) :
    IsQueryBoundP (withBoot core adv pk) (IsSigQ core) q.sigUpd := by
  unfold withBoot
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp), fun hst₀ => by simpa using adv_sig_bound core adv q hq pk hst₀⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The initial `Boot` is not a hash query. -/
theorem withBoot_hash_bound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (pk : PublicKeyCore core) (P : (romSpec core + hwSpec' core).Domain → Prop) [DecidablePred P]
    (hP : ∀ t, ¬ P (.inr t)) {n : ℕ} (h : ∀ hst, IsQueryBoundP (adv.main pk hst) P n) :
    IsQueryBoundP (withBoot core adv pk) P n := by
  unfold withBoot
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (hP _), fun hst₀ => by simpa [hP] using h hst₀⟩

/-! ### B₁ -/

/-- The function-query index of the PRF distinguisher's world. -/
abbrev IsFnQuery : (prfWorldSpec core).Domain → Prop := (· matches .inr _)

/-- The function-query index of the PRF oracle specification. -/
abbrev IsPrfFnQuery : (PRFScheme.PRFOracleSpec (core.Opt × List Byte) core.W).Domain → Prop :=
  (· matches .inr _)

/-- Queries of the PRF world game that cost one function query: signing queries and direct
function queries (the latter are never made by an embedded forgery adversary). -/
abbrev IsFnOrSigQ : (prfWorldSpec core + hwSpec' core).Domain → Prop :=
  fun t => (t matches .inr (.inr _)) ∨ (t matches .inl (.inr _))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The oracle-seeded scheme's hardware handler makes one function query per signing query. -/
theorem prfWorld_hw_step (sk : SecretKeyCore core) (t : (prfWorldSpec core + hwSpec' core).Domain)
    (s : WSHS.HwOracleState (List Byte) (HwState gp core) (SignatureCore gp.params.toParams core)) :
    IsQueryBoundP ((prfHwHandler core sk t).run s) (IsFnQuery core)
      (if IsFnOrSigQ core t then 1 else 0) := by
  rcases t with (t | d) | ⟨⟩ | msg
  · rw [prfHwHandler_inl_run]
    show IsQueryBoundP _ _ 0
    exact isQueryBoundP_bind_zero_right (by rw [isQueryBoundP_query_iff]; exact fun h => nomatch h)
      fun _ => isQueryBoundP_pure _ _ _
  · rw [prfHwHandler_inl_run]
    show IsQueryBoundP _ _ 1
    exact isQueryBoundP_bind_zero_right (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos)
      fun _ => isQueryBoundP_pure _ _ _
  · rw [prfHwHandler_inr]
    simp only [WSHS.hwOracles, schemeOracleSeed_boot, StateT.run_bind, StateT.run_modify,
      StateT.run_pure, liftM_run_StateT', liftM_self, bind_assoc, pure_bind]
    show IsQueryBoundP _ _ 0
    exact isQueryBoundP_bind_zero (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _) fun _ =>
      isQueryBoundP_pure _ _ _
  · rw [prfHwHandler_inr]
    simp only [WSHS.hwOracles, schemeOracleSeed, seedOracle, StateT.run_bind, StateT.run_get,liftM_run_StateT', liftM_self, bind_assoc, pure_bind]
    show IsQueryBoundP _ _ 1
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _)
      fun Opt => ?_
    refine isQueryBoundP_bind (n := 1) (m := 0)
      (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos) fun W _ => ?_
    refine isQueryBoundP_bind_zero (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _) fun r => ?_
    rcases r with _ | ⟨σ, hst'⟩ <;> simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The PRF world game makes at most `q_S` function queries. -/
theorem prfWorldGame_fnBound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) (hq : adv.WithinBudget q) :
    IsQueryBoundP (prfWorldGame core adv) (IsFnQuery core) q.sigUpd := by
  unfold prfWorldGame WSHS.forgeExperiment WSHS.runWithHwOracles
  simp only [schemeOracleSeed_keygen, schemeOracleSeed_boot, schemeOracleSeed_verify]
  refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _)
    fun pksk => ?_
  rcases pksk with ⟨pk, sk⟩
  dsimp only
  refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _)
    fun hst₀ => ?_
  refine isQueryBoundP_bind_zero_right ?_ fun r => ?_
  · have hsrc : IsQueryBoundP (embedHw core (prfSpec core) (adv.main pk hst₀)) (IsFnOrSigQ core)
        q.sigUpd :=
      isQueryBoundP_embedHw core (prfSpec core) (IsSigQ core) (IsFnOrSigQ core)
        (fun t => ⟨fun h => h.elim (fun h => nomatch h) (fun h => nomatch h), fun h => nomatch h⟩)
        (fun t => by rcases t with ⟨⟩ | m <;> simp [IsFnOrSigQ, IsSigQ]) _
        (adv_sig_bound core adv q hq pk hst₀)
    have := isQueryBoundP_simulateQ_run_of_step_mul (k := 1) hsrc
      (fun t s => prfWorld_hw_step core sk t s) (hst₀, [])
    simpa using this
  · rcases r with ⟨⟨msg, σ⟩, _, Q⟩
    dsimp only
    exact isQueryBoundP_bind_zero (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _) fun _ =>
      isQueryBoundP_pure _ _ _

/-- **B₁ makes at most `q_S` function queries** (one per signing query). -/
theorem prfReduction_queryBound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) (hq : adv.WithinBudget q) :
    (prfReduction core adv).IsQueryBoundP (IsPrfFnQuery core) q.sigUpd := by
  unfold prfReduction
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  have hstep : ∀ t s, IsQueryBoundP ((prfSimImpl core t).run s) (IsPrfFnQuery core)
      (if IsFnQuery core t then 1 else 0) := by
    intro t s
    rcases t with (n | h) | d
    · show IsQueryBoundP _ _ 0
      simp only [prfSimImpl]
      exact isQueryBoundP_bind_zero_right
        (by rw [isQueryBoundP_query_iff]; exact fun h => nomatch h) fun _ =>
          isQueryBoundP_pure _ _ _
    · show IsQueryBoundP _ _ 0
      simp only [prfSimImpl, StateT.run_mk]
      exact isQueryBoundP_liftM_probComp _ (fun _ h => nomatch h) _
    · show IsQueryBoundP _ _ 1
      simp only [prfSimImpl]
      exact isQueryBoundP_bind_zero_right
        (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos) fun _ =>
          isQueryBoundP_pure _ _ _
  simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1) (prfWorldGame_fnBound core adv q hq)
    hstep ∅


/-! ### B₂ -/

/-- B₂'s handler. -/
abbrev itsrHandler (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpec' core)
      (StateT (HwState gp core) (OracleComp (itsrWorldSpec core))) :=
  ambientImpl core (itsrOracleSpec core) (σ := HwState gp core) + itsrTranslate core pk sk

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma itsrHandler_inl (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core).Domain) :
    itsrHandler core pk sk (.inl t) = ambientImpl core (itsrOracleSpec core) t := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma itsrHandler_inr (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (hwSpec' core).Domain) : itsrHandler core pk sk (.inr t) = itsrTranslate core pk sk t := rfl

/-- `Reset` queries. -/
abbrev IsResetQ : (itsrWorldSpec core).Domain → Prop := (· matches .inr (.inl _))

/-- `Target` queries. -/
abbrev IsTargetQ : (itsrWorldSpec core).Domain → Prop := (· matches .inr (.inr _))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
theorem itsr_step_reset (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpec' core).Domain) (s : HwState gp core) :
    IsQueryBoundP ((itsrHandler core pk sk t).run s) (IsResetQ core)
      (if IsBootQ core t then 1 else 0) := by
  rcases t with t | ⟨⟩ | msg
  · show IsQueryBoundP _ _ 0
    exact lift_query_run_ite (IsResetQ core) (.inl t) s
  · show IsQueryBoundP _ _ 1
    simp only [itsrHandler_inr, itsrTranslate, StateT.run_bind, StateT.run_lift, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind]
    refine isQueryBoundP_bind (n := 1) (m := 0)
      (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos) fun Prep _ => ?_
    exact isQueryBoundP_bind_zero (embed_zero_of_inl core _ (IsResetQ core) (fun _ h => nomatch h) _)
      fun _ => isQueryBoundP_pure _ _ _
  · show IsQueryBoundP _ _ 0
    simp only [itsrHandler_inr, itsrTranslate, StateT.run_bind, StateT.run_get, StateT.run_lift,bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero (embed_zero_of_inl core _ (IsResetQ core) (fun _ h => nomatch h) _)
      fun _Opt => ?_
    refine isQueryBoundP_bind_zero (by rw [isQueryBoundP_query_iff]; exact fun h => nomatch h)
      fun hit => ?_
    rcases hit with _ | ⟨R, y, i, I'⟩
    · simp
    · simp only [StateT.run_bind, StateT.run_lift,StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      exact isQueryBoundP_bind_zero (embed_zero_of_inl core _ (IsResetQ core) (fun _ h => nomatch h) _)
        fun _ => isQueryBoundP_bind_zero
          (embed_zero_of_inl core _ (IsResetQ core) (fun _ h => nomatch h) _) fun _ =>
            isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
theorem itsr_step_target (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpec' core).Domain) (s : HwState gp core) :
    IsQueryBoundP ((itsrHandler core pk sk t).run s) (IsTargetQ core)
      (if IsSigQ core t then 1 else 0) := by
  rcases t with t | ⟨⟩ | msg
  · show IsQueryBoundP _ _ 0
    exact lift_query_run_ite (IsTargetQ core) (.inl t) s
  · show IsQueryBoundP _ _ 0
    simp only [itsrHandler_inr, itsrTranslate, StateT.run_bind, StateT.run_lift, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero (by rw [isQueryBoundP_query_iff]; exact fun h => nomatch h)
      fun Prep => ?_
    exact isQueryBoundP_bind_zero
      (embed_zero_of_inl core _ (IsTargetQ core) (fun _ h => nomatch h) _) fun _ =>
        isQueryBoundP_pure _ _ _
  · show IsQueryBoundP _ _ 1
    simp only [itsrHandler_inr, itsrTranslate, StateT.run_bind, StateT.run_get, StateT.run_lift,bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero_left
      (embed_zero_of_inl core _ (IsTargetQ core) (fun _ h => nomatch h) _) fun _Opt => ?_
    refine isQueryBoundP_bind (n := 1) (m := 0)
      (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos) fun hit _ => ?_
    rcases hit with _ | ⟨R, y, i, I'⟩
    · simp
    · simp only [StateT.run_bind, StateT.run_lift,StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      exact isQueryBoundP_bind_zero
        (embed_zero_of_inl core _ (IsTargetQ core) (fun _ h => nomatch h) _) fun _ =>
          isQueryBoundP_bind_zero
            (embed_zero_of_inl core _ (IsTargetQ core) (fun _ h => nomatch h) _) fun _ =>
              isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- B₂'s handler forwards hash queries one-to-one and adds none of its own, for any family of
hash predicates (indexed by the game-oracle index type) that is false on game oracles, uniform
sampling and `thash`: this covers `H_msg` and `H^grind`. -/
theorem itsr_step_hash (Q : ∀ κ : Type, (romSpec core).Domain ⊕ κ → Prop)
    [∀ κ, DecidablePred (Q κ)] (hinl : ∀ (κ κ' : Type) t, Q κ (.inl t) ↔ Q κ' (.inl t))
    (hinr : ∀ (κ : Type) (t : κ), ¬ Q κ (.inr t)) (hU : ∀ (κ : Type) n, ¬ Q κ (.inl (.inl n)))
    (hT : ∀ (κ : Type) pk k ys, ¬ Q κ (.inl (.inr (.inl (.thash pk k ys)))))
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpec' core).Domain) (s : HwState gp core) :
    IsQueryBoundP ((itsrHandler core pk sk t).run s) (Q _) (if Q _ t then 1 else 0) := by
  rcases t with t | ⟨⟩ | msg
  · have := lift_query_run_ite (spec := itsrWorldSpec core) (Q _) (Sum.inl t) s
    rwa [if_congr (hinl _ _ t) rfl rfl] at this
  · rw [ite_eq_right (hinr _ _)]
    simp only [itsrHandler_inr, itsrTranslate, StateT.run_bind, StateT.run_lift, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero
      (by rw [isQueryBoundP_query_iff]; exact fun h => absurd h (hinr _ _)) fun Prep => ?_
    exact isQueryBoundP_bind_zero (isQueryBoundP_embed core _ _ _
      (prepareAll_zero core (fun u => Q _ (.inl u)) (hT _) sk Prep)) fun _ =>
        isQueryBoundP_pure _ _ _
  · rw [ite_eq_right (hinr _ _)]
    simp only [itsrHandler_inr, itsrTranslate, StateT.run_bind, StateT.run_get, StateT.run_lift,bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero (isQueryBoundP_embed core _ (Q _) _
      (isQueryBoundP_liftM_probComp (fun u => Q _ (.inl u)) (hU _) _)) fun _Opt => ?_
    refine isQueryBoundP_bind_zero
      (by rw [isQueryBoundP_query_iff]; exact fun h => absurd h (hinr _ _)) fun hit => ?_
    rcases hit with _ | ⟨R, y, i, I'⟩
    · simp
    · simp only [StateT.run_bind, StateT.run_lift,StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      exact isQueryBoundP_bind_zero (isQueryBoundP_embed core _ (Q _) _
        (forsSign_zero core (fun u => Q _ (.inl u)) (hT _) sk _ _)) fun _ =>
        isQueryBoundP_bind_zero (isQueryBoundP_embed core _ (Q _) _
          (prepare_zero core (fun u => Q _ (.inl u)) (hT _) sk I')) fun _ =>
            isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- B₂'s hash queries are the adversary's. -/
theorem itsrReduction_hashBound (Q : ∀ κ : Type, (romSpec core).Domain ⊕ κ → Prop)
    [∀ κ, DecidablePred (Q κ)] (hinl : ∀ (κ κ' : Type) t, Q κ (.inl t) ↔ Q κ' (.inl t))
    (hinr : ∀ (κ : Type) (t : κ), ¬ Q κ (.inr t)) (hU : ∀ (κ : Type) n, ¬ Q κ (.inl (.inl n)))
    (hT : ∀ (κ : Type) pk k ys, ¬ Q κ (.inl (.inr (.inl (.thash pk k ys)))))
    (adv : WSHS.UnforgeableAdversary (romScheme core)) {n : ℕ}
    (hadv : ∀ pk hst, IsQueryBoundP (adv.main pk hst) (Q _) n) (Prep₀) :
    IsQueryBoundP ((itsrReduction core adv).main Prep₀) (Q _) n := by
  unfold itsrReduction
  dsimp only
  refine isQueryBoundP_bind_zero_left (isQueryBoundP_embed core _ _ _
    (keygen_zero core (fun u => Q _ (.inl u)) (hT _) (hU _))) fun pksk => ?_
  rcases pksk with ⟨pk, sk⟩
  dsimp only
  refine isQueryBoundP_bind_zero_left (isQueryBoundP_embed core _ _ _
    (prepareAll_zero core (fun u => Q _ (.inl u)) (hT _) sk Prep₀)) fun hst₀ => ?_
  refine isQueryBoundP_bind_zero_right ?_ fun r => ?_
  · simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1) (hadv pk hst₀)
      (itsr_step_hash core Q hinl hinr hU hT pk sk) hst₀
  · rcases r with ⟨⟨msg, σ⟩, hst⟩
    exact isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₂ makes at most `q_B` resets and `q_S` target queries.** -/
theorem itsrReduction_queryBound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) (hq : adv.WithinBudget q) :
    (itsrReduction core adv).QueryBound q.boot q.sigUpd := by
  intro Prep₀
  have hmain : ∀ (P : (itsrWorldSpec core).Domain → Prop) [DecidablePred P]
      (pS : (romSpec core + hwSpec' core).Domain → Prop) [DecidablePred pS] (n : ℕ),
      (∀ t, ¬ P (.inl t)) → (∀ pk hst, IsQueryBoundP (adv.main pk hst) pS n) →
      (∀ pk sk t s, IsQueryBoundP ((itsrHandler core pk sk t).run s) P (if pS t then 1 else 0)) →
      IsQueryBoundP ((itsrReduction core adv).main Prep₀) P n := by
    intro P _ pS _ n hP hsrc hstep
    unfold itsrReduction
    dsimp only
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ hP _) fun pksk => ?_
    rcases pksk with ⟨pk, sk⟩
    dsimp only
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ hP _) fun hst₀ => ?_
    refine isQueryBoundP_bind_zero_right ?_ fun r => ?_
    · simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1) (hsrc pk hst₀) (hstep pk sk)
        hst₀
    · rcases r with ⟨⟨msg, σ⟩, hst⟩
      exact isQueryBoundP_pure _ _ _
  refine ⟨(isQueryBoundP_congr_pred fun t => ?_).1 (hmain (IsResetQ core) (IsBootQ core) _
      (fun _ h => nomatch h) (adv_boot_bound core adv q hq) (itsr_step_reset core)),
    (isQueryBoundP_congr_pred fun t => ?_).1 (hmain (IsTargetQ core) (IsSigQ core) _
      (fun _ h => nomatch h) (adv_sig_bound core adv q hq) (itsr_step_target core))⟩
  · rcases t with t | ⟨⟩ | m <;> simp
  · rcases t with t | ⟨⟩ | m <;> simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₂ forwards `H_msg` queries one-to-one.** -/
theorem itsrReduction_hmsgQueryBound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) (hq : adv.WithinBudget q) :
    ITSRGRC.HmsgQueryBound (itsrReduction core adv) q.hmsg :=
  itsrReduction_hashBound core (fun κ => IsHmsgQuery core (κ := κ))
    (fun κ κ' t => isHmsgQuery_inl_iff core (κ := κ) (κ' := κ') t)
    (fun _ t => not_isHmsgQuery_inr core t) (fun _ n => not_isHmsgQuery_unif core n)
    (fun _ pk k ys => not_isHmsgQuery_thash core pk k ys) adv (fun pk hst => (hq.2 pk hst).1)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₂ forwards `H^grind` queries one-to-one.** -/
theorem itsrReduction_grindQueryBound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) (hq : adv.WithinBudget q) :
    ITSRGRC.GrindQueryBound (itsrReduction core adv) q.grind :=
  itsrReduction_hashBound core (fun κ => IsGrindQuery core (κ := κ))
    (fun κ κ' t => isGrindQuery_inl_iff core (κ := κ) (κ' := κ') t)
    (fun _ t => not_isGrindQuery_inr core t) (fun _ n => not_isGrindQuery_unif core n)
    (fun _ pk k ys => not_isGrindQuery_thash core pk k ys) adv (fun pk hst => (hq.2 pk hst).2.1)

/-! ### B₃ -/

/-- B₃'s handler. -/
abbrev fhHandler (pk : PublicKeyCore core) :
    QueryImpl (romSpec core + hwSpec' core) (StateT (FhState core) (OracleComp (fhWorldSpec core))) :=
  HAdd.hAdd (ambientImpl core (ForsHt.oracleSpec core) (σ := FhState core)) (fhTranslate core pk)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma fhHandler_inl (pk : PublicKeyCore core) (t : (romSpec core).Domain) :
    fhHandler core pk (.inl t) = ambientImpl core (ForsHt.oracleSpec core) t := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma fhHandler_inr (pk : PublicKeyCore core) (t : (hwSpec' core).Domain) :
    fhHandler core pk (.inr t) = fhTranslate core pk t := rfl

/-- `HtSign` queries. -/
abbrev IsHtQ : (fhWorldSpec core).Domain → Prop := (· matches .inr (.inl _))

/-- `ForsSign` queries. -/
abbrev IsForsQ : (fhWorldSpec core).Domain → Prop := (· matches .inr (.inr _))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
theorem fh_step_ht (pk : PublicKeyCore core) (t : (romSpec core + hwSpec' core).Domain)
    (s : FhState core) :
    IsQueryBoundP ((fhHandler core pk t).run s) (IsHtQ core)
      ((if IsBootQ core t then gp.params.B else 0) + (if IsSigQ core t then 1 else 0)) := by
  rcases t with t | ⟨⟩ | msg
  · show IsQueryBoundP _ _ 0
    exact lift_query_run_ite (IsHtQ core) (.inl t) s
  · show IsQueryBoundP _ _ gp.params.B
    simp only [fhHandler_inr, fhTranslate, fhBoot, StateT.run_bind, StateT.run_lift,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ (IsHtQ core) (fun _ h => nomatch h) _)
      fun Is => ?_
    refine isQueryBoundP_bind_zero_right ?_ fun σs => isQueryBoundP_pure _ _ _
    refine (isQueryBoundP_ofFnM (p := IsHtQ core) (k := 1) _ fun i => ?_).mono (by simp)
    rw [isQueryBoundP_query_iff]
    exact fun _ => one_pos
  · show IsQueryBoundP _ _ 1
    simp only [fhHandler_inr, fhTranslate, fhSeed, fhPrepare, StateT.run_bind,StateT.run_get, StateT.run_lift,bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ (IsHtQ core) (fun _ h => nomatch h) _)
      fun Opt => ?_
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ (IsHtQ core) (fun _ h => nomatch h) _)
      fun Wf => ?_
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ (IsHtQ core) (fun _ h => nomatch h) _)
      fun hit => ?_
    rcases hit with _ | ⟨i, R, digest⟩
    · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [StateT.run_bind, StateT.run_lift,StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ (IsHtQ core) (fun _ h => nomatch h) _)
        fun I' => ?_
      refine isQueryBoundP_bind_zero_left
        (by rw [isQueryBoundP_query_iff]; exact fun h => nomatch h) fun forsSig => ?_
      refine isQueryBoundP_bind (n := 1) (m := 0)
        (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos) fun σ _ => ?_
      exact isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
theorem fh_step_fors (pk : PublicKeyCore core) (t : (romSpec core + hwSpec' core).Domain)
    (s : FhState core) :
    IsQueryBoundP ((fhHandler core pk t).run s) (IsForsQ core) (if IsSigQ core t then 1 else 0) := by
  rcases t with t | ⟨⟩ | msg
  · show IsQueryBoundP _ _ 0
    exact lift_query_run_ite (IsForsQ core) (.inl t) s
  · show IsQueryBoundP _ _ 0
    simp only [fhHandler_inr, fhTranslate, fhBoot, StateT.run_bind, StateT.run_lift,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ (IsForsQ core) (fun _ h => nomatch h) _)
      fun Is => ?_
    refine isQueryBoundP_bind_zero_right ?_ fun σs => isQueryBoundP_pure _ _ _
    refine (isQueryBoundP_ofFnM (p := IsForsQ core) (k := 0) _ fun i => ?_).mono (by simp)
    rw [isQueryBoundP_query_iff]
    exact fun h => nomatch h
  · show IsQueryBoundP _ _ 1
    simp only [fhHandler_inr, fhTranslate, fhSeed, fhPrepare, StateT.run_bind,StateT.run_get, StateT.run_lift,bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ (IsForsQ core) (fun _ h => nomatch h) _)
      fun Opt => ?_
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ (IsForsQ core) (fun _ h => nomatch h) _)
      fun Wf => ?_
    refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ (IsForsQ core) (fun _ h => nomatch h) _)
      fun hit => ?_
    rcases hit with _ | ⟨i, R, digest⟩
    · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [StateT.run_bind, StateT.run_lift,StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ (IsForsQ core) (fun _ h => nomatch h) _)
        fun I' => ?_
      refine isQueryBoundP_bind (n := 1) (m := 0)
        (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos) fun forsSig _ => ?_
      exact isQueryBoundP_bind_zero
        (by rw [isQueryBoundP_query_iff]; exact fun h => nomatch h) fun σ =>
          isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- B₃'s handler forwards `T_ℓ` queries one-to-one and makes none of its own. -/
theorem fh_step_thash (pk : PublicKeyCore core) (t : (romSpec core + hwSpec' core).Domain)
    (s : FhState core) :
    IsQueryBoundP ((fhHandler core pk t).run s) (IsThashQuery core)
      (if IsThashQuery core t then 1 else 0) := by
  rcases t with t | ⟨⟩ | msg
  · have := lift_query_run_ite (spec := fhWorldSpec core) (IsThashQuery core) (Sum.inl t) s
    rwa [if_congr (isThashQuery_inl_iff core t) rfl rfl] at this
  · rw [ite_eq_right (not_isThashQuery_inr core _)]
    simp only [fhHandler_inr, fhTranslate, fhBoot, StateT.run_bind, StateT.run_lift,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero (isQueryBoundP_embed core _ _ _
      (isQueryBoundP_liftM_probComp _ (fun n => not_isThashQuery_unif core n) _)) fun Is => ?_
    refine isQueryBoundP_bind_zero_right ?_ fun σs => isQueryBoundP_pure _ _ _
    refine (isQueryBoundP_ofFnM (p := IsThashQuery core) (k := 0) _ fun i => ?_).mono (by simp)
    rw [isQueryBoundP_query_iff]
    exact fun h => absurd h (not_isThashQuery_inr core _)
  · rw [ite_eq_right (not_isThashQuery_inr core _)]
    simp only [fhHandler_inr, fhTranslate, fhSeed, fhPrepare, StateT.run_bind,StateT.run_get, StateT.run_lift,bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero (isQueryBoundP_embed core _ _ _
      (isQueryBoundP_liftM_probComp _ (fun n => not_isThashQuery_unif core n) _)) fun Opt => ?_
    refine isQueryBoundP_bind_zero (isQueryBoundP_embed core _ _ _
      (isQueryBoundP_liftM_probComp _ (fun n => not_isThashQuery_unif core n) _)) fun Wf => ?_
    refine isQueryBoundP_bind_zero (isQueryBoundP_embed core _ _ _
      (grind_zero core _ (fun d => not_isThashQuery_grind core d)
        (fun R s t msg => not_isThashQuery_hmsg core R s t msg) pk _ msg _)) fun hit => ?_
    rcases hit with _ | ⟨i, R, digest⟩
    · exact isQueryBoundP_pure _ _ _
    · simp only [StateT.run_bind, StateT.run_lift,StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      refine isQueryBoundP_bind_zero (isQueryBoundP_embed core _ _ _
        (isQueryBoundP_liftM_probComp _ (fun n => not_isThashQuery_unif core n) _)) fun I' => ?_
      refine isQueryBoundP_bind_zero
        (by rw [isQueryBoundP_query_iff]; exact fun h => absurd h (not_isThashQuery_inr core _))
        fun forsSig => ?_
      exact isQueryBoundP_bind_zero
        (by rw [isQueryBoundP_query_iff]; exact fun h => absurd h (not_isThashQuery_inr core _))
        fun σ => isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₃ makes at most `B · (q_B + 1)` hypertree and `q_S` FORS signing queries.** -/
theorem forsHtReduction_queryBound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) (hq : adv.WithinBudget q) :
    (forsHtReduction core adv).QueryBound (gp.params.B * (q.boot + 1) + q.sigUpd) q.sigUpd := by
  intro pk
  have hmain : ∀ (P : (fhWorldSpec core).Domain → Prop) [DecidablePred P] (n : ℕ),
      (∀ t, ¬ P (.inl t)) →
      IsQueryBoundP ((simulateQ (fhHandler core pk) (withBoot core adv pk)).run
        (dummyHst core)) P n →
      IsQueryBoundP ((forsHtReduction core adv).main pk) P n := by
    intro P _ n hP hrun
    unfold forsHtReduction
    dsimp only
    refine isQueryBoundP_bind_zero_right hrun fun r => ?_
    rcases r with ⟨⟨msg, σ⟩, st⟩
    dsimp only
    exact isQueryBoundP_bind_zero (embed_zero_of_inl core _ _ hP _) fun _ =>
      isQueryBoundP_pure _ _ _
  refine ⟨(isQueryBoundP_congr_pred fun t => ?_).1 (hmain (IsHtQ core) _ (fun _ h => nomatch h) ?_),
    (isQueryBoundP_congr_pred fun t => ?_).1 (hmain (IsForsQ core) _ (fun _ h => nomatch h) ?_)⟩
  · rcases t with t | I | q <;> simp
  · refine (isQueryBoundP_simulateQ_run_of_step₂ (withBoot_boot_bound core adv pk q hq)
      (withBoot_sig_bound core adv pk q hq) (fh_step_ht core pk) (dummyHst core)).mono ?_
    rw [Nat.mul_one, Nat.mul_comm]
  · rcases t with t | I | q <;> simp
  · simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1) (withBoot_sig_bound core adv pk q hq)
      (fh_step_fors core pk) (dummyHst core)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₃ forwards `T_ℓ` queries one-to-one**, so it makes at most `q_T` of them. -/
theorem forsHtReduction_thashQueryBound (adv : WSHS.UnforgeableAdversary (romScheme core))
    (q : QueryBudget) (hq : adv.WithinBudget q) :
    ∀ pk, ((forsHtReduction core adv).main pk).IsQueryBoundP (IsThashQuery core) q.thash := by
  intro pk
  unfold forsHtReduction
  dsimp only
  refine isQueryBoundP_bind_zero_right ?_ fun r => ?_
  · simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1)
      (withBoot_hash_bound core adv pk (IsThashQuery core) (fun t => not_isThashQuery_inr core t)
        (fun hst => (hq.2 pk hst).2.2))
      (fh_step_thash core pk) (dummyHst core)
  · rcases r with ⟨⟨msg, σ⟩, st⟩
    dsimp only
    refine isQueryBoundP_bind_zero ?_ fun _ => isQueryBoundP_pure _ _ _
    have := isQueryBoundP_embed core (ForsHt.oracleSpec core) (IsThashQuery core) _
      (hmsg_isQueryBoundP core (fun u => IsThashQuery core (κ := (ForsHt.oracleSpec core).Domain)
        (.inl u)) σ.randomness pk.pkSeed pk.pkRoot msg)
    rwa [ite_eq_right (not_isThashQuery_hmsg core _ _ _ _)] at this

end SphincsG.HW.Proof
