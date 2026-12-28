import SphincsG.HW.Proof.QueryBounds.Reductions
import SphincsG.SW.Proof.Pure.QueryBounds.Basic
import SphincsG.SW.Proof.Pure.Security

/-!
# Query budgets of the software-assisted reductions

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

The companion statements of the decomposition: the three reductions stay within budgets
determined by the adversary's budget.

* B₁ (`prfReductionPure`) makes at most `q_S` function queries (one per first move).
* B₂ (`itsrsReductionPure`) makes at most `q_B` resets (one per `Boot`), `q_S` starts (one per
  `Sig₀`) and `q_F` finishes (one per `Sig₁`), and forwards `H_msg` and `H^grind` queries
  one-to-one: its own subroutines only query `T_ℓ`; the dead `Opt` sample of `Sig₀` is an ambient
  uniform query.
* B₃ (`forsHtReductionPure`) makes at most `B · (q_B + 1) + q_F` `HtSign` and `q_F` `ForsSign`
  queries, and forwards `T_ℓ` queries one-to-one: its grind queries only `H_msg`/`H^grind`.
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-! ### Named query predicates -/

/-- `Boot` queries of a forgery adversary. -/
abbrev IsBootQSW : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop :=
  (· matches .inr (.inl _))

/-- `Sig₀` queries of a forgery adversary. -/
abbrev IsSig0QSW : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop :=
  (· matches .inr (.inr (.inl _)))

/-- `Sig₁` queries of a forgery adversary. -/
abbrev IsSig1QSW : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop :=
  (· matches .inr (.inr (.inr _)))

section budget

variable (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
theorem adv_boot_boundSW (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) (pk : PublicKeyCore core) (bm hst) :
    IsQueryBoundP (adv.main pk bm hst) (IsBootQSW core (Pf := Pf)) q.boot :=
  (isQueryBoundP_congr_pred fun t => by rcases t with t | ⟨⟩ | m | p <;> simp).1
    (hq.1 pk bm hst).1

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
theorem adv_sig0_boundSW (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) (pk : PublicKeyCore core) (bm hst) :
    IsQueryBoundP (adv.main pk bm hst) (IsSig0QSW core (Pf := Pf)) q.sig0 :=
  (isQueryBoundP_congr_pred fun t => by rcases t with t | ⟨⟩ | m | p <;> simp).1
    (hq.1 pk bm hst).2.1

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
theorem adv_sig1_boundSW (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) (pk : PublicKeyCore core) (bm hst) :
    IsQueryBoundP (adv.main pk bm hst) (IsSig1QSW core (Pf := Pf)) q.sig1 :=
  (isQueryBoundP_congr_pred fun t => by rcases t with t | ⟨⟩ | m | p <;> simp).1
    (hq.1 pk bm hst).2.2

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The initial `Boot` followed by the adversary: one more `Boot` than the adversary. -/
theorem withBoot_boot_boundSW (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (pk : PublicKeyCore core) (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    IsQueryBoundP (withBootPure core arg adv pk) (IsBootQSW core (Pf := Pf)) (q.boot + 1) := by
  unfold withBootPure
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (Nat.succ_pos _), fun ⟨bm, hst⟩ => by simpa using adv_boot_boundSW core arg adv q hq pk bm hst⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The initial `Boot` is not a `Sig₁` query. -/
theorem withBoot_sig1_boundSW (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (pk : PublicKeyCore core) (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    IsQueryBoundP (withBootPure core arg adv pk) (IsSig1QSW core (Pf := Pf)) q.sig1 := by
  unfold withBootPure
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp), fun ⟨bm, hst⟩ => by simpa using adv_sig1_boundSW core arg adv q hq pk bm hst⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The initial `Boot` is not a hash query. -/
theorem withBoot_hash_boundSW (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (pk : PublicKeyCore core)
    (P : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop) [DecidablePred P]
    (hP : ∀ t, ¬ P (.inr t)) {n : ℕ} (h : ∀ bm hst, IsQueryBoundP (adv.main pk bm hst) P n) :
    IsQueryBoundP (withBootPure core arg adv pk) P n := by
  unfold withBootPure
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (hP _), fun ⟨bm, hst⟩ => by simpa [hP] using h bm hst⟩
end budget

/-! ### B₁ -/

/-- The function-query index of the PRF distinguisher's world. -/
abbrev IsFnQuerySW : (prfWorldSpec core).Domain → Prop := (· matches .inr _)

/-- The function-query index of the PRF oracle specification. -/
abbrev IsPrfFnQuerySW : (PRFScheme.PRFOracleSpec (core.Opt × List Byte) core.W).Domain → Prop :=
  (· matches .inr _)

/-- Queries of the PRF world game that cost one function query: first moves and direct
function queries (the latter are never made by an embedded forgery adversary). -/
abbrev IsFnOrSig0QSW : (prfWorldSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop :=
  fun t => (t matches .inr (.inr (.inl _))) ∨ (t matches .inl (.inr _))

/-- The forgery game's handler in the PRF world. -/
abbrev prfHwHandlerSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    QueryImpl (prfWorldSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (WSSHS.HwOracleState (List Byte)
        (SignatureCore gp.params.toParams core) (HwStateSW gp core)) (OracleComp (prfWorldSpec core))) :=
  (prfWorldSpec core).passthrough + WSSHS.hwOracles (schemeOracleSeedPure core arg) sk

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma prfHwHandlerSW_inl_run (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (t : (prfWorldSpec core).Domain)
    (st : WSSHS.HwOracleState (List Byte)
      (SignatureCore gp.params.toParams core) (HwStateSW gp core)) :
    (prfHwHandlerSW core arg sk (.inl t)).run st =
      (liftM ((prfWorldSpec core).query t) : OracleComp (prfWorldSpec core) _) >>=
        fun a => pure (a, st) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma prfHwHandlerSW_inr (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (t : (hwSpecSW (gp := gp) core (Pf := Pf)).Domain) :
    prfHwHandlerSW core arg sk (.inr t) = WSSHS.hwOracles (schemeOracleSeedPure core arg) sk t := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The oracle-seeded scheme's hardware handler makes one function query per first move. -/
theorem prfWorld_hw_stepSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : (prfWorldSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (s : WSSHS.HwOracleState (List Byte)
      (SignatureCore gp.params.toParams core) (HwStateSW gp core)) :
    IsQueryBoundP ((prfHwHandlerSW core arg sk t).run s) (IsFnQuerySW core)
      (if IsFnOrSig0QSW core t then 1 else 0) := by
  rcases t with (t | d) | ⟨⟩ | msg | p₂
  · rw [prfHwHandlerSW_inl_run]
    show IsQueryBoundP _ _ 0
    exact isQueryBoundP_bind_zero_right (by rw [isQueryBoundP_query_iff]; exact fun h => nomatch h)
      fun _ => isQueryBoundP_pure _ _ _
  · rw [prfHwHandlerSW_inl_run]
    show IsQueryBoundP _ _ 1
    exact isQueryBoundP_bind_zero_right (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos)
      fun _ => isQueryBoundP_pure _ _ _
  · rw [prfHwHandlerSW_inr]
    show IsQueryBoundP _ _ 0
    simp only [WSSHS.hwOracles, schemeOracleSeedPure, StateT.run_bind, StateT.run_modify,
      StateT.run_pure, liftM_run_StateT', liftM_self, bind_assoc, pure_bind]
    exact isQueryBoundP_bind_zero (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _) fun _ =>
      isQueryBoundP_pure _ _ _
  · rw [prfHwHandlerSW_inr]
    show IsQueryBoundP _ _ 1
    simp only [WSSHS.hwOracles, schemeOracleSeedPure, hwSign₀With, seedOracle, StateT.run_bind,
      StateT.run_get, liftM_run_StateT', liftM_self, bind_assoc, pure_bind]
    rcases hp : s.1.pending with _ | ⟨m, W⟩
    · simp only [bind_assoc, pure_bind]
      refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _)
        fun Opt => ?_
      refine isQueryBoundP_bind (n := 1) (m := 0)
        (by rw [isQueryBoundP_query_iff]; exact fun _ => one_pos) fun W _ => ?_
      simp
    · simp
  · rw [prfHwHandlerSW_inr]
    show IsQueryBoundP _ _ 0
    simp only [WSSHS.hwOracles, schemeOracleSeedPure, StateT.run_bind, StateT.run_get,
      liftM_run_StateT', liftM_self, bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _) fun r => ?_
    rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeOracleSeedPure_keygen (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) :
    (schemeOracleSeedPure core arg).keygen = embed core (prfSpec core) (keygen core) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma schemeOracleSeedPure_hwBoot (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) :
    (schemeOracleSeedPure core arg).hwBoot sk = embed core (prfSpec core) (hwBoot core sk) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- The PRF world game makes at most `q_S` function queries. -/
theorem prfWorldGame_fnBoundSW (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    IsQueryBoundP (prfWorldGamePure core arg adv) (IsFnQuerySW core) q.sig0 := by
  unfold prfWorldGamePure WSSHS.forgeExperiment WSSHS.runWithHwOracles
  simp only [schemeOracleSeedPure_keygen, schemeOracleSeedPure_hwBoot]
  refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _)
    fun pksk => ?_
  rcases pksk with ⟨pk, sk⟩
  dsimp only
  refine isQueryBoundP_bind_zero_left (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _)
    fun r₀ => ?_
  rcases r₀ with ⟨bm, hst₀⟩
  dsimp only
  refine isQueryBoundP_bind_zero_right ?_ fun r => ?_
  · have hsrc : IsQueryBoundP (embedHwSW core (prfSpec core) (adv.main pk bm hst₀))
        (IsFnOrSig0QSW core (Pf := Pf)) q.sig0 :=
      isQueryBoundP_embedHwSW core (prfSpec core) (IsSig0QSW core (Pf := Pf))
        (IsFnOrSig0QSW core (Pf := Pf))
        (fun t => ⟨fun h => h.elim (fun h => nomatch h) (fun h => nomatch h), fun h => nomatch h⟩)
        (fun t => by rcases t with ⟨⟩ | m | p <;> simp [IsFnOrSig0QSW, IsSig0QSW]) _
        (adv_sig0_boundSW core arg adv q hq pk bm hst₀)
    have := isQueryBoundP_simulateQ_run_of_step_mul (k := 1) hsrc
      (fun t s => prfWorld_hw_stepSW core arg sk t s) (hst₀, [])
    simpa using this
  · rcases r with ⟨⟨msg, σ⟩, _, Q⟩
    dsimp only
    exact isQueryBoundP_bind_zero (embed_zero_of_inl core _ _ (fun _ h => nomatch h) _) fun _ =>
      isQueryBoundP_pure _ _ _

/-- **B₁ makes at most `q_S` function queries** (one per first move). -/
theorem prfReductionPure_queryBound (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (c : (hashSpec core).QueryCache) (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    (prfReductionPure core arg adv c).IsQueryBoundP (IsPrfFnQuerySW core) q.sig0 := by
  unfold prfReductionPure
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  have hstep : ∀ t s, IsQueryBoundP ((prfSimImpl core t).run s) (IsPrfFnQuerySW core)
      (if IsFnQuerySW core t then 1 else 0) := by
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
  simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1)
    (prfWorldGame_fnBoundSW core arg adv q hq) hstep c

/-! ### B₂ -/

/-- B₂'s handler. -/
abbrev itsrsHandler (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwStateSW gp core) (OracleComp (itsrsWorldSpec core))) :=
  HAdd.hAdd (ambientImpl core (itsrsOracleSpec core) (σ := HwStateSW gp core))
    (itsrsTranslatePure core arg pk sk)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma itsrsHandler_inl (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (t : (romSpec core).Domain) :
    itsrsHandler core arg pk sk (.inl t) = ambientImpl core (itsrsOracleSpec core) t := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma itsrsHandler_inr (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (hwSpecSW (gp := gp) core (Pf := Pf)).Domain) :
    itsrsHandler core arg pk sk (.inr t) = itsrsTranslatePure core arg pk sk t := rfl

/-- `Reset` queries. -/
abbrev IsResetQSW : (itsrsWorldSpec core).Domain → Prop := (· matches .inr (.inl _))

/-- `Start` queries. -/
abbrev IsStartQSW : (itsrsWorldSpec core).Domain → Prop := (· matches .inr (.inr (.inl _)))

/-- `Finish` queries. -/
abbrev IsFinishQSW : (itsrsWorldSpec core).Domain → Prop := (· matches .inr (.inr (.inr _)))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- **The step bound of B₂'s handler**, for any query predicate `P` that holds at no uniform
sampling query and no `thash` query: one query to the game oracle per hardware oracle, the
ambient queries forwarded unchanged, and nothing else (the dead `Opt` sample is a uniform query).
Instances: `Reset`, `Start`, `Finish`, `H_msg`, `H^grind`. -/
theorem itsrs_step (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (P : (itsrsWorldSpec core).Domain → Prop) [DecidablePred P]
    (hU : ∀ n, ¬ P (.inl (.inl n)))
    (hT : ∀ pk k ys, ¬ P (.inl (.inr (.inl (.thash pk k ys)))))
    (pk : PublicKeyCore core) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : HwStateSW gp core) :
    IsQueryBoundP ((itsrsHandler core arg pk sk t).run s) P
      (match t with
        | .inl a => if P (.inl a) then 1 else 0
        | .inr (.inl u) => if P (.inr (.inl u)) then 1 else 0
        | .inr (.inr (.inl m)) => if P (.inr (.inr (.inl (pk.pkSeed, pk.pkRoot, m)))) then 1 else 0
        | .inr (.inr (.inr _)) => if P (.inr (.inr (.inr ()))) then 1 else 0) := by
  have hU' : ∀ n, ¬ (fun u => P (.inl u)) (.inl n) := hU
  rcases t with t | ⟨⟩ | msg | ⟨ctr, π⟩
  · exact lift_query_run_ite P (.inl t) s
  · simp only [itsrsHandler_inr, itsrsTranslatePure, StateT.run_bind, StateT.run_lift, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind]
    refine isQueryBoundP_bind (n := _) (m := 0) (isQueryBoundP_liftM_query_ite _) fun Prep _ => ?_
    exact isQueryBoundP_bind_zero (isQueryBoundP_embed core _ _ _
      (prepareAll_zero core (fun u => P (.inl u)) hT sk Prep)) fun _ => isQueryBoundP_pure _ _ _
  · rcases s with ⟨prep, pend⟩
    rcases pend with _ | ⟨m, W⟩
    · simp only [itsrsHandler_inr, itsrsTranslatePure, StateT.run_bind, StateT.run_get,
        StateT.run_lift, bind_assoc, pure_bind]
      refine isQueryBoundP_bind_zero_left (isQueryBoundP_embed core _ _ _
        (isQueryBoundP_liftM_probComp (fun u => P (.inl u)) hU' _)) fun _ => ?_
      refine isQueryBoundP_bind (n := _) (m := 0) (isQueryBoundP_liftM_query_ite _) fun x _ => ?_
      rcases x with _ | W <;> simp
    · simp only [itsrsHandler_inr, itsrsTranslatePure, StateT.run_bind, StateT.run_get,
        pure_bind]
      simp
  · rcases s with ⟨prep, pend⟩
    rcases pend with _ | ⟨m, W⟩
    · simp [itsrsTranslatePure]
    · simp only [itsrsHandler_inr, itsrsTranslatePure, StateT.run_bind, StateT.run_get,
        pure_bind]
      by_cases h1 : ctr < gp.params.L
      · rw [ite_eq_left h1]
        by_cases h2 : arg.verify { W := W, msg := m, pk := pk, insts := insts prep, ctr := ctr } π = true
        · rw [ite_eq_left h2]
          simp only [StateT.run_bind, StateT.run_lift,
            bind_assoc, pure_bind]
          refine isQueryBoundP_bind (n := _) (m := 0) (isQueryBoundP_liftM_query_ite _)
            fun fin _ => ?_
          rcases fin with _ | ⟨R, y, i, I'⟩
          · simp
          · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
              bind_assoc, pure_bind]
            exact isQueryBoundP_bind_zero (isQueryBoundP_embed core _ _ _
              (forsSign_zero core (fun u => P (.inl u)) hT sk _ _)) fun _ =>
              isQueryBoundP_bind_zero (isQueryBoundP_embed core _ _ _
                (prepare_zero core (fun u => P (.inl u)) hT sk I')) fun _ =>
                  isQueryBoundP_pure _ _ _
        · rw [ite_eq_right h2]; simp
      · rw [ite_eq_right h1]; simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- B₂ transfers a source bound to a world bound through its handler. -/
theorem itsrsReductionPure_main_bound (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (Prep₀)
    (P : (itsrsWorldSpec core).Domain → Prop) [DecidablePred P]
    (pS : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop) [DecidablePred pS]
    (n : ℕ) (hU : ∀ n, ¬ P (.inl (.inl n)))
    (hT : ∀ pk k ys, ¬ P (.inl (.inr (.inl (.thash pk k ys)))))
    (hsrc : ∀ pk bm hst, IsQueryBoundP (adv.main pk bm hst) pS n)
    (hstep : ∀ pk sk t s, IsQueryBoundP ((itsrsHandler core arg pk sk t).run s) P
      (if pS t then 1 else 0)) :
    IsQueryBoundP ((itsrsReductionPure core arg adv).main Prep₀) P n := by
  unfold itsrsReductionPure
  dsimp only
  refine isQueryBoundP_bind_zero_left (isQueryBoundP_embed core _ _ _
    (keygen_zero core (fun u => P (.inl u)) hT hU)) fun pksk => ?_
  rcases pksk with ⟨pk, sk⟩
  dsimp only
  refine isQueryBoundP_bind_zero_left (isQueryBoundP_embed core _ _ _
    (prepareAll_zero core (fun u => P (.inl u)) hT sk Prep₀)) fun hst₀ => ?_
  refine isQueryBoundP_bind_zero_right ?_ fun r => ?_
  · simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1) (hsrc pk hst₀ ⟨hst₀, none⟩)
      (hstep pk sk) ⟨hst₀, none⟩
  · rcases r with ⟨⟨msg, σ⟩, hst⟩
    exact isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₂ makes at most `q_B` resets, `q_S` starts and `q_F` finishes.** -/
theorem itsrsReductionPure_queryBound (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    (itsrsReductionPure core arg adv).QueryBound q.boot q.sig0 q.sig1 := by
  intro Prep₀
  have hU : ∀ (P : (itsrsWorldSpec core).Domain → Prop), (∀ t, ¬ P (.inl t)) →
      ∀ n, ¬ P (.inl (.inl n)) := fun P h n => h _
  have hT : ∀ (P : (itsrsWorldSpec core).Domain → Prop), (∀ t, ¬ P (.inl t)) →
      ∀ pk k ys, ¬ P (.inl (.inr (.inl (.thash pk k ys)))) := fun P h _ _ _ => h _
  refine ⟨(isQueryBoundP_congr_pred fun t => ?_).1
      (itsrsReductionPure_main_bound core arg adv Prep₀ (IsResetQSW core) (IsBootQSW core) _
        (hU _ fun _ h => nomatch h) (hT _ fun _ h => nomatch h)
        (adv_boot_boundSW core arg adv q hq) fun pk sk t s => ?_),
    (isQueryBoundP_congr_pred fun t => ?_).1
      (itsrsReductionPure_main_bound core arg adv Prep₀ (IsStartQSW core) (IsSig0QSW core) _
        (hU _ fun _ h => nomatch h) (hT _ fun _ h => nomatch h)
        (adv_sig0_boundSW core arg adv q hq) fun pk sk t s => ?_),
    (isQueryBoundP_congr_pred fun t => ?_).1
      (itsrsReductionPure_main_bound core arg adv Prep₀ (IsFinishQSW core) (IsSig1QSW core) _
        (hU _ fun _ h => nomatch h) (hT _ fun _ h => nomatch h)
        (adv_sig1_boundSW core arg adv q hq) fun pk sk t s => ?_)⟩
  · rcases t with t | ⟨⟩ | m | p <;> simp
  · have := itsrs_step core arg (IsResetQSW core) (fun _ h => nomatch h)
      (fun _ _ _ h => nomatch h) pk sk t s
    rcases t with t | ⟨⟩ | m | p <;> simpa using this
  · rcases t with t | ⟨⟩ | m | p <;> simp
  · have := itsrs_step core arg (IsStartQSW core) (fun _ h => nomatch h)
      (fun _ _ _ h => nomatch h) pk sk t s
    rcases t with t | ⟨⟩ | m | p <;> simpa using this
  · rcases t with t | ⟨⟩ | m | p <;> simp
  · have := itsrs_step core arg (IsFinishQSW core) (fun _ h => nomatch h)
      (fun _ _ _ h => nomatch h) pk sk t s
    rcases t with t | ⟨⟩ | m | p <;> simpa using this

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- B₂'s hash queries are the adversary's, for any family of hash predicates (indexed by the
game-oracle index type) that is false on game oracles, uniform sampling and `thash`: this covers
`H_msg` and `H^grind`. -/
theorem itsrsReductionPure_hashBound (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (Q : ∀ κ : Type, (romSpec core).Domain ⊕ κ → Prop)
    [∀ κ, DecidablePred (Q κ)] (hinl : ∀ (κ κ' : Type) t, Q κ (.inl t) ↔ Q κ' (.inl t))
    (hinr : ∀ (κ : Type) (t : κ), ¬ Q κ (.inr t)) (hU : ∀ (κ : Type) n, ¬ Q κ (.inl (.inl n)))
    (hT : ∀ (κ : Type) pk k ys, ¬ Q κ (.inl (.inr (.inl (.thash pk k ys)))))
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) {n : ℕ}
    (hadv : ∀ pk bm hst, IsQueryBoundP (adv.main pk bm hst) (Q _) n) (Prep₀) :
    IsQueryBoundP ((itsrsReductionPure core arg adv).main Prep₀) (Q _) n := by
  refine itsrsReductionPure_main_bound core arg adv Prep₀ (Q _) (Q _) n (hU _) (hT _) hadv
    fun pk sk t s => ?_
  have := itsrs_step core arg (Q _) (hU _) (hT _) pk sk t s
  rcases t with t | ⟨⟩ | m | p
  · have e : (if Q (itsrsOracleSpec core).Domain (Sum.inl t) then 1 else 0 : ℕ) =
        if Q (hwSpecSW (gp := gp) core (Pf := Pf)).Domain (Sum.inl t) then 1 else 0 :=
      if_congr (hinl _ _ t) rfl rfl
    dsimp only at this
    rw [e] at this
    exact this
  · simpa [hinr] using this
  · simpa [hinr] using this
  · simpa [hinr] using this

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₂ forwards `H_msg` queries one-to-one.** -/
theorem itsrsReductionPure_hmsgQueryBound (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    ITSRGRCS.HmsgQueryBound (itsrsReductionPure core arg adv) q.hmsg :=
  fun Prep₀ => itsrsReductionPure_hashBound core arg (fun κ => IsHmsgQuery core (κ := κ))
    (fun κ κ' t => isHmsgQuery_inl_iff core (κ := κ) (κ' := κ') t)
    (fun _ t => not_isHmsgQuery_inr core t) (fun _ n => not_isHmsgQuery_unif core n)
    (fun _ pk k ys => not_isHmsgQuery_thash core pk k ys) adv
    (fun pk bm hst => (hq.2 pk bm hst).1) Prep₀

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₂ forwards `H^grind` queries one-to-one.** -/
theorem itsrsReductionPure_grindQueryBound (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    ITSRGRCS.GrindQueryBound (itsrsReductionPure core arg adv) q.grind :=
  fun Prep₀ => itsrsReductionPure_hashBound core arg (fun κ => IsGrindQuery core (κ := κ))
    (fun κ κ' t => isGrindQuery_inl_iff core (κ := κ) (κ' := κ') t)
    (fun _ t => not_isGrindQuery_inr core t) (fun _ n => not_isGrindQuery_unif core n)
    (fun _ pk k ys => not_isGrindQuery_thash core pk k ys) adv
    (fun pk bm hst => (hq.2 pk bm hst).2.1) Prep₀

/-! ### B₃ -/

/-- B₃'s handler. -/
abbrev fhsHandler (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (HwStateSW gp core) (OracleComp (fhWorldSpec core))) :=
  HAdd.hAdd (ambientImpl core (ForsHt.oracleSpec core) (σ := HwStateSW gp core))
    (fhsTranslatePure core arg pk)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma fhsHandler_inl (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (t : (romSpec core).Domain) :
    fhsHandler core arg pk (.inl t) = ambientImpl core (ForsHt.oracleSpec core) t := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
@[simp] lemma fhsHandler_inr (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (pk : PublicKeyCore core) (t : (hwSpecSW (gp := gp) core (Pf := Pf)).Domain) :
    fhsHandler core arg pk (.inr t) = fhsTranslatePure core arg pk t := rfl

/-- `HtSign` queries. -/
abbrev IsHtQSW : (fhWorldSpec core).Domain → Prop := (· matches .inr (.inl _))

/-- `ForsSign` queries. -/
abbrev IsForsQSW : (fhWorldSpec core).Domain → Prop := (· matches .inr (.inr _))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- **The step bound of B₃'s handler**, for any predicate `P` that holds at no uniform sampling
query, no `H^grind` query and no `H_msg` query, and whose value on the `HtSign` (resp.
`ForsSign`) oracle is the constant `a` (resp. `b`): `B` oracle queries per `Boot`, one `HtSign` and
one `ForsSign` per successful `Sig₁`, nothing at `Sig₀`, and the ambient queries forwarded
unchanged. Instances: `HtSign`, `ForsSign`, `T_ℓ`. -/
theorem fhs_step (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (P : (fhWorldSpec core).Domain → Prop) [DecidablePred P] (a b : Prop) [Decidable a]
    [Decidable b]
    (hU : ∀ n, ¬ P (.inl (.inl n)))
    (hG : ∀ d, ¬ P (.inl (.inr (.inr d))))
    (hH : ∀ R s t msg, ¬ P (.inl (.inr (.inl (.hmsg R s t msg)))))
    (hHt : ∀ I, P (.inr (.inl I)) ↔ a) (hFo : ∀ x, P (.inr (.inr x)) ↔ b)
    (pk : PublicKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : HwStateSW gp core) :
    IsQueryBoundP ((fhsHandler core arg pk t).run s) P
      (match t with
        | .inl a' => if P (.inl a') then 1 else 0
        | .inr (.inl _) => gp.params.B * (if a then 1 else 0)
        | .inr (.inr (.inl _)) => 0
        | .inr (.inr (.inr _)) => (if a then 1 else 0) + (if b then 1 else 0)) := by
  have hU' : ∀ n, ¬ (fun u => P (.inl u)) (.inl n) := hU
  have hsamp : ∀ {α : Type} (x : ProbComp α), IsQueryBoundP
      (embed core (ForsHt.oracleSpec core) (liftM x)) P 0 := fun x =>
    isQueryBoundP_embed core _ _ _ (isQueryBoundP_liftM_probComp (fun u => P (.inl u)) hU' _)
  have hprep : ∀ I, IsQueryBoundP (fhPrepare core I) P (if a then 1 else 0) := fun I => by
    unfold fhPrepare
    have h := isQueryBoundP_liftM_query_ite (p := P) (spec := fhWorldSpec core)
      (Sum.inr (Sum.inl I))
    simp only [hHt] at h
    refine isQueryBoundP_bind (n := _) (m := 0) h fun σ _ => ?_
    exact isQueryBoundP_pure _ _ _
  rcases t with t | ⟨⟩ | msg | ⟨ctr, π⟩
  · exact lift_query_run_ite P (.inl t) s
  · simp only [fhsHandler_inr, fhsTranslatePure, fhBoot, StateT.run_bind, StateT.run_lift,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    refine isQueryBoundP_bind_zero_left (hsamp _) fun Is => ?_
    refine isQueryBoundP_bind_zero_right ?_ fun σs => isQueryBoundP_pure _ _ _
    refine isQueryBoundP_ofFnM (k := if a then 1 else 0) _ fun i => ?_
    have h := isQueryBoundP_liftM_query_ite (p := P) (spec := fhWorldSpec core)
      (Sum.inr (Sum.inl Is[i]))
    simpa [hHt] using h
  · rcases s with ⟨prep, pend⟩
    rcases pend with _ | ⟨m, W⟩
    · simp only [fhsHandler_inr, fhsTranslatePure, fhSeed, StateT.run_bind, StateT.run_get,
        StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      exact isQueryBoundP_bind_zero (hsamp _) fun _ => isQueryBoundP_bind_zero (hsamp _) fun _ =>
        isQueryBoundP_pure _ _ _
    · simp [fhsTranslatePure]
  · rcases s with ⟨prep, pend⟩
    rcases pend with _ | ⟨m, W⟩
    · simp [fhsTranslatePure]
    · simp only [fhsHandler_inr, fhsTranslatePure, StateT.run_bind, StateT.run_get,
        pure_bind]
      by_cases h1 : ctr < gp.params.L
      · rw [ite_eq_left h1]
        by_cases h2 : arg.verify { W := W, msg := m, pk := pk, insts := insts prep, ctr := ctr } π = true
        · rw [ite_eq_left h2]
          simp only [StateT.run_bind, StateT.run_lift,
            bind_assoc, pure_bind]
          refine isQueryBoundP_bind_zero_left (isQueryBoundP_embed core _ _ _
            (grind_zero_sw core (fun u => P (.inl u)) hG hH pk _ _ _)) fun hit => ?_
          rcases hit with _ | ⟨_, i, R, digest⟩
          · simp
          · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
              bind_assoc, pure_bind]
            refine isQueryBoundP_bind_zero_left (hsamp _) fun I' => ?_
            refine (isQueryBoundP_bind (n := if b then 1 else 0) (m := if a then 1 else 0)
              ?_ fun fs _ => isQueryBoundP_bind_zero_right (hprep _) fun _ =>
                isQueryBoundP_pure _ _ _).mono (le_of_eq (Nat.add_comm _ _))
            have h := isQueryBoundP_liftM_query_ite (p := P) (spec := fhWorldSpec core)
              (Sum.inr (Sum.inr ((splitDigest gp.params.toParams digest).forsInstance,
                (splitDigest gp.params.toParams digest).md)))
            simpa [hFo] using h
        · rw [ite_eq_right h2]; simp
      · rw [ite_eq_right h1]; simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₃ makes at most `B · (q_B + 1) + q_F` hypertree and `q_F` FORS signing queries.** -/
theorem forsHtReductionPure_queryBound (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    (forsHtReductionPure core arg adv).QueryBound (gp.params.B * (q.boot + 1) + q.sig1) q.sig1 := by
  intro pk
  have hmain : ∀ (P : (fhWorldSpec core).Domain → Prop) [DecidablePred P] (n : ℕ),
      (∀ t, ¬ P (.inl t)) →
      IsQueryBoundP ((simulateQ (fhsHandler core arg pk) (withBootPure core arg adv pk)).run
        (⟨dummyHst core, none⟩ : HwStateSW gp core)) P n →
      IsQueryBoundP ((forsHtReductionPure core arg adv).main pk) P n := by
    intro P _ n hP hrun
    unfold forsHtReductionPure
    dsimp only
    refine isQueryBoundP_bind_zero_right hrun fun r => ?_
    rcases r with ⟨⟨msg, σ⟩, st⟩
    dsimp only
    exact isQueryBoundP_bind_zero (embed_zero_of_inl core _ _ hP _) fun _ =>
      isQueryBoundP_pure _ _ _
  refine ⟨(isQueryBoundP_congr_pred fun t => ?_).1 (hmain (IsHtQSW core) _ (fun _ h => nomatch h) ?_),
    (isQueryBoundP_congr_pred fun t => ?_).1 (hmain (IsForsQSW core) _ (fun _ h => nomatch h) ?_)⟩
  · rcases t with t | I | q <;> simp
  · refine (isQueryBoundP_simulateQ_run_of_step₂ (impl := fhsHandler core arg pk) (k₁ := gp.params.B) (k₂ := 1) (withBoot_boot_boundSW core arg adv pk q hq)
      (withBoot_sig1_boundSW core arg adv pk q hq)
      (fun t s => ?_) (⟨dummyHst core, none⟩ : HwStateSW gp core)).mono ?_
    · have := fhs_step core arg (IsHtQSW core) True False (fun _ h => nomatch h)
        (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ => by simp)
        (fun _ => by simp) pk t s
      rcases t with t | ⟨⟩ | m | p <;> simpa using this
    · rw [Nat.mul_one, Nat.mul_comm]
  · rcases t with t | I | q <;> simp
  · simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1) (impl := fhsHandler core arg pk)
      (withBoot_sig1_boundSW core arg adv pk q hq)
      (fun t s => by
        have := fhs_step core arg (IsForsQSW core) False True (fun _ h => nomatch h)
          (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ => by simp)
          (fun _ => by simp) pk t s
        rcases t with t | ⟨⟩ | m | p <;> simpa using this) (⟨dummyHst core, none⟩ : HwStateSW gp core)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- **B₃ forwards `T_ℓ` queries one-to-one**, so it makes at most `q_T` of them. -/
theorem forsHtReductionPure_thashQueryBound (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    ∀ pk, ((forsHtReductionPure core arg adv).main pk).IsQueryBoundP (IsThashQuery core) q.thash := by
  intro pk
  unfold forsHtReductionPure
  dsimp only
  refine isQueryBoundP_bind_zero_right ?_ fun r => ?_
  · simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1) (impl := fhsHandler core arg pk)
      (withBoot_hash_boundSW core arg adv pk (IsThashQuery core)
        (fun t => not_isThashQuery_inr core t) (fun bm hst => (hq.2 pk bm hst).2.2))
      (fun t s => by
        have := fhs_step core arg (IsThashQuery core) False False (fun n => not_isThashQuery_unif core n)
          (fun d => not_isThashQuery_grind core d)
          (fun R s t msg => not_isThashQuery_hmsg core R s t msg)
          (fun _ => by simp) (fun _ => by simp) pk t s
        rcases t with t | ⟨⟩ | m | p
        · have e : (if IsThashQuery core (κ := (ForsHt.oracleSpec core).Domain) (Sum.inl t)
              then 1 else 0 : ℕ) =
              if IsThashQuery core (κ := (hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
                (Sum.inl t) then 1 else 0 :=
            if_congr (isThashQuery_inl_iff core t) rfl rfl
          dsimp only at this
          rw [e] at this
          exact this
        all_goals simpa [not_isThashQuery_inr] using this)
      (⟨dummyHst core, none⟩ : HwStateSW gp core)
  · rcases r with ⟨⟨msg, σ⟩, st⟩
    dsimp only
    refine isQueryBoundP_bind_zero ?_ fun _ => isQueryBoundP_pure _ _ _
    have := isQueryBoundP_embed core (ForsHt.oracleSpec core) (IsThashQuery core) _
      (hmsg_isQueryBoundP core (fun u => IsThashQuery core (κ := (ForsHt.oracleSpec core).Domain)
        (.inl u)) σ.randomness pk.pkSeed pk.pkRoot msg)
    rwa [ite_eq_right (not_isThashQuery_hmsg core _ _ _ _)] at this

/-! ### S

The soundness adversary `S` has no game oracles: it runs the adversary, simulates the real
hardware itself and, at every accepted second move, performs the dead grind. Its `H_msg` and
`H^grind` queries are therefore the adversary's plus at most `L + 1` per second move (the dead
grind, `L` attempts, plus the real second move's one `grindStep`). `T_ℓ` queries are not tracked:
they are those of the honest hardware (key generation, boot, FORS and hypertree signing). -/

section soundness

variable (P : (romSpec core).Domain → Prop) [DecidablePred P]
  (hU : ∀ n, ¬ P (.inl n)) (hT : ∀ pk k ys, ¬ P (.inr (.inl (.thash pk k ys))))
  (kG kH : ℕ) (hG' : ∀ d, (if P (.inr (.inr d)) then 1 else 0) ≤ kG)
  (hH' : ∀ R s t msg, (if P (.inr (.inl (.hmsg R s t msg))) then 1 else 0) ≤ kH)

include hU hT in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- `HWBoot` makes no `P`-queries (for `P` false on uniform sampling and `T_ℓ`). -/
theorem hwBoot_zero (sk : SecretKeyCore core) :
    IsQueryBoundP (hwBoot core sk : OracleComp (romSpec core) _) P 0 :=
  isQueryBoundP_bind_zero (boot_zero core P hT hU sk) fun _ => isQueryBoundP_pure _ _ _

include hU in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `HWSign₀` makes no `P`-queries: the seed is a PRF of a uniform nonce. -/
theorem hwSign₀_zero (sk : SecretKeyCore core) (hst : HwStateSW gp core) (msg : List Byte) :
    IsQueryBoundP (hwSign₀ core sk hst msg : OracleComp (romSpec core) _) P 0 := by
  unfold hwSign₀ hwSign₀With seedPrf
  rcases hst with ⟨prep, pend⟩
  rcases pend with _ | ⟨m, W⟩
  · dsimp only
    simp only [bind_assoc, pure_bind]
    exact isQueryBoundP_bind_zero (isQueryBoundP_liftM_probComp P hU _) fun _ =>
      isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

include hU hT hG' hH' in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] [SampleableType core.Y] in
/-- The real second move costs at most `kG + kH`: one `grindStep` at the submitted counter, the
rest is uniform sampling and `T_ℓ`. -/
theorem hwSign₁_bound (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core) (hst : HwStateSW gp core) (p₂ : ℕ × Pf) :
    IsQueryBoundP (hwSign₁Pure core arg sk hst p₂ : OracleComp (romSpec core) _) P (kG + kH) := by
  unfold hwSign₁Pure hwSign₁WithPure
  rcases hst with ⟨prep, pend⟩
  rcases pend with _ | ⟨msg, W⟩
  · exact isQueryBoundP_pure _ _ _
  · rcases p₂ with ⟨ctr, π⟩
    dsimp only
    split_ifs with hL hV
    · simp only [locateAt, grindStep, bind_assoc, pure_bind]
      refine isQueryBoundP_bind (n := kG) (m := kH) ?_ fun R _ =>
        isQueryBoundP_bind_zero_right ?_ fun d => ?_
      · rw [hgrind_eq]
        exact (isQueryBoundP_liftM_query_ite _).mono (hG' _)
      · rw [hmsg_eq']
        exact (isQueryBoundP_liftM_query_ite _).mono (hH' _ _ _ _)
      · split
        · exact isQueryBoundP_pure _ _ _
        · refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_probComp P hU _) fun I' => ?_
          refine isQueryBoundP_bind_zero (forsSign_zero core P hT sk _ _) fun _ => ?_
          exact isQueryBoundP_bind_zero (prepare_zero core P hT sk I') fun _ =>
            isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

include hU hT hG' hH' in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] in
/-- **The step bound of S's handler**: an ambient query passes through (cost one iff the source
predicate `p₁`, which agrees with `P` on ambient queries, holds), `Boot` and `Sig₀` make no
`P`-queries, and `Sig₁` costs at most the dead grind plus the real second move,
`(L + 1)(kG + kH)`. -/
theorem snd_step (p₁ : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop)
    [DecidablePred p₁] (hp₁ : ∀ a, p₁ (.inl a) ↔ P a) (hp₁r : ∀ u, ¬ p₁ (.inr u))
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : SndStatePure gp core Pf) :
    IsQueryBoundP ((((romSpec core).passthrough + sndImplPure core arg sk) t).run s) P
      ((if p₁ t then 1 else 0) +
        (if IsSig1QSW core (Pf := Pf) t then (gp.params.L + 1) * (kG + kH) else 0)) := by
  obtain ⟨hst, w⟩ := s
  rcases t with a | ⟨⟩ | msg | ⟨ctr, π⟩
  · rw [show (if p₁ (.inl a) then 1 else 0) +
        (if IsSig1QSW core (Pf := Pf) (.inl a) then (gp.params.L + 1) * (kG + kH) else 0) =
        if P a then 1 else 0 by simp [hp₁]]
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl]
    exact lift_query_run_ite P a (hst, w)
  · rw [show (if p₁ (.inr (.inl ())) then 1 else 0) +
        (if IsSig1QSW core (Pf := Pf) (.inr (.inl ())) then (gp.params.L + 1) * (kG + kH) else 0) =
        0 by simp [hp₁r]]
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, sndImplPure, StateT.run_bind,
      StateT.run_lift, StateT.run_modify, bind_assoc, pure_bind]
    exact isQueryBoundP_bind_zero (hwBoot_zero core P hU hT sk) fun r => by
      rcases r with ⟨bm, hst'⟩; simp
  · rw [show (if p₁ (.inr (.inr (.inl msg))) then 1 else 0) +
        (if IsSig1QSW core (Pf := Pf) (.inr (.inr (.inl msg))) then (gp.params.L + 1) * (kG + kH)
          else 0) = 0 by simp [hp₁r]]
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, sndImplPure, StateT.run_bind,
      StateT.run_get, StateT.run_lift, bind_assoc, pure_bind]
    exact isQueryBoundP_bind_zero (hwSign₀_zero core P hU sk hst msg) fun r => by
      rcases r with _ | ⟨W, hst'⟩ <;> simp [StateT.run_modify]
  · rw [show (if p₁ (.inr (.inr (.inr (ctr, π)))) then 1 else 0) +
        (if IsSig1QSW core (Pf := Pf) (.inr (.inr (.inr (ctr, π)))) then
          (gp.params.L + 1) * (kG + kH) else 0) = (gp.params.L + 1) * (kG + kH) by simp [hp₁r]]
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, sndImplPure, StateT.run_bind,
      StateT.run_get, pure_bind]
    rcases hp : hst.pending with _ | ⟨msg, W⟩
    · dsimp only
      simp
    · by_cases hL : ctr < gp.params.L
      · by_cases hV : arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = true
        · simp only [hL, hV, ite_true, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          refine (isQueryBoundP_bind (n := gp.params.L * (kG + kH)) (m := kG + kH)
            (grindLang_bound_sw core P kG kH hG' hH' _) fun b _ => ?_).mono
            (le_of_eq (by ring))
          rcases b with _ | _ <;>
            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              StateT.run_modify, bind_assoc, pure_bind] <;>
            exact isQueryBoundP_bind_zero_right (hwSign₁_bound core P hU hT kG kH hG' hH' arg sk _ _)
              fun r => by rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp [StateT.run_modify]
        · simp only [hL, hV, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_lift, bind_assoc, pure_bind]
          refine (isQueryBoundP_bind_zero_right
            (hwSign₁_bound core P hU hT kG kH hG' hH' arg sk _ _) fun r => by
              rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp [StateT.run_modify]).mono
            (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      · simp only [hL, ↓reduceIte, StateT.run_bind, StateT.run_lift, bind_assoc,
          pure_bind]
        refine (isQueryBoundP_bind_zero_right
          (hwSign₁_bound core P hU hT kG kH hG' hH' arg sk _ _) fun r => by
            rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp [StateT.run_modify]).mono
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

include hU hT hG' hH' in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- S's `P`-queries are the adversary's `p₁`-queries plus `(L + 1)(kG + kH)` per `Sig₁`. -/
theorem soundnessAdvPure_main_bound [Nonempty Pf]
    (p₁ : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop)
    [DecidablePred p₁] (hp₁ : ∀ a, p₁ (.inl a) ↔ P a) (hp₁r : ∀ u, ¬ p₁ (.inr u))
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) {n : ℕ}
    (hadv : ∀ pk bm hst, IsQueryBoundP (adv.main pk bm hst) p₁ n)
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    IsQueryBoundP (soundnessAdvPure core arg adv).main P
      (n + q.sig1 * ((gp.params.L + 1) * (kG + kH))) := by
  unfold soundnessAdvPure
  dsimp only
  refine isQueryBoundP_bind_zero_left (keygen_zero core P hT hU) fun pksk => ?_
  rcases pksk with ⟨pk, sk⟩
  dsimp only
  refine isQueryBoundP_bind_zero_left (hwBoot_zero core P hU hT sk) fun r => ?_
  rcases r with ⟨bm, hst₀⟩
  dsimp only
  refine isQueryBoundP_bind_zero_right ?_ fun r => ?_
  · simpa using isQueryBoundP_simulateQ_run_of_step₂ (k₁ := 1) (hadv pk bm hst₀)
      (adv_sig1_boundSW core arg adv q hq pk bm hst₀)
      (snd_step core P hU hT kG kH hG' hH' p₁ hp₁ hp₁r arg sk) (hst₀, none)
  · rcases r with ⟨_, _, w?⟩
    exact isQueryBoundP_pure _ _ _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- **S makes at most `q_H + q_F (L + 1)` queries to `H_msg`.** -/
theorem soundnessAdvPure_hmsgQueryBound [Nonempty Pf]
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    IsQueryBoundP (soundnessAdvPure core arg adv).main (IsHmsgQuery₀ core)
      (q.hmsg + q.sig1 * (gp.params.L + 1)) := by
  have h := soundnessAdvPure_main_bound core (IsHmsgQuery₀ core) (fun n => not_isHmsgQuery_unif core n)
    (fun pk k ys => not_isHmsgQuery_thash core pk k ys) 0 1
    (fun d => by simp [IsHmsgQuery]) (fun R s t msg => by split_ifs <;> omega)
    (IsHmsgQuery core) (fun a => isHmsgQuery_inl_iff core a) (fun u => not_isHmsgQuery_inr core u)
    arg adv (fun pk bm hst => (hq.2 pk bm hst).1) q hq
  simpa using h

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [SampleableType core.Y] in
/-- **S makes at most `q_G + q_F (L + 1)` queries to `H^grind`.** -/
theorem soundnessAdvPure_grindQueryBound [Nonempty Pf]
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg))
    (q : QueryBudgetPure) (hq : adv.WithinBudgetPure arg q) :
    IsQueryBoundP (soundnessAdvPure core arg adv).main (IsGrindQuery₀ core)
      (q.grind + q.sig1 * (gp.params.L + 1)) := by
  have h := soundnessAdvPure_main_bound core (IsGrindQuery₀ core)
    (fun n => not_isGrindQuery_unif core n) (fun pk k ys => not_isGrindQuery_thash core pk k ys) 1 0
    (fun d => by split_ifs <;> omega) (fun R s t msg => by simp [IsGrindQuery])
    (IsGrindQuery core) (fun a => isGrindQuery_inl_iff core a)
    (fun u => not_isGrindQuery_inr core u) arg adv (fun pk bm hst => (hq.2 pk bm hst).2.1) q hq
  simpa using h

end soundness

end SphincsG.SW.Proof
