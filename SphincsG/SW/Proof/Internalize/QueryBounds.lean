import SphincsG.SW.Proof.Internalize.Device
import SphincsG.SW.Proof.Pure.QueryBounds.Reductions
import SphincsG.SW.Reductions

/-!
# Query bounds for the reductions of `scheme`

* `internalize_withinBudget`: the internalized forger (`Proof/Internalize/Device.lean`) makes the
  same hardware queries and the same queries to the scheme's hash functions as the forger; its
  simulation of the argument's oracle and its evaluations of the verifier only sample. Hence the
  query bounds of `B₁`, `B₂`, `B₃` are those of the pure-verifier development.
* `soundnessAdvSW_hmsgQueryBound`, `soundnessAdvSW_grindQueryBound`: `S` makes at most
  `q_H + q_F (L + 1)` queries to `H_msg` and `q_G + q_F (L + 1)` to `H^grind` (the forger's, and
  per second move a dead grind of at most `L` attempts and one attempt at the submitted counter).
* `soundnessAdvSW_argQueryBound`: `S` makes at most `q_ρ + q_F · v` queries to the argument's
  oracle if the verifier makes at most `v` (the forger's, and one run of the verifier per second
  move).
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

/-! ### A generic transfer lemma -/

/-- A bound on a program over the right summand transfers to its lift into the sum world. -/
theorem isQueryBoundP_liftComp_right {ι κ : Type} {spec : OracleSpec ι} {aSpec : OracleSpec κ}
    (P : (spec + aSpec).Domain → Prop) [DecidablePred P] {α : Type} (v : OracleComp aSpec α)
    {n : ℕ} (h : IsQueryBoundP v (fun t => P (.inr t)) n) :
    IsQueryBoundP (liftComp v (spec + aSpec)) P n := by
  rw [liftComp_def]
  induction v using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind t oa ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_right_query,
        isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-! ### The internalized forger -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The step bound of the internalized forger's translation.** For a target predicate `Q` that
no uniform-sampling query satisfies and a source predicate `P` that holds on a forger's query
whenever `Q` holds on the query it is forwarded as, one query of the forger costs at most one
`Q`-query if it satisfies `P` and none otherwise: scheme and hardware queries are forwarded
one-to-one, queries to the argument's oracle and the evaluation of the verifier only sample. -/
theorem internImpl_step [Nonempty Pf]
    (Q : (internSpec gp core Pf).Domain → Prop) [DecidablePred Q]
    (P : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop)
    [DecidablePred P] (hU : ∀ n, ¬ Q (.inl (.inl n)))
    (h₁ : ∀ t, Q (.inl t) → P (.inl (.inl t)))
    (h₂ : Q (.inr (.inl ())) → P (.inr (.inl ())))
    (h₃ : ∀ msg, Q (.inr (.inr (.inl msg))) → P (.inr (.inr (.inl msg))))
    (h₄ : ∀ ctr π e, Q (.inr (.inr (.inr (ctr, (π, e))))) → P (.inr (.inr (.inr (ctr, π)))))
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) (pk : PublicKeyCore core)
    (t : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (s : aSpec.QueryCache × HwStateSW gp core) :
    IsQueryBoundP ((internImpl core aSpec arg pk t).run s) Q (if P t then 1 else 0) := by
  have hsample : ∀ {α : Type} (p : ProbComp α),
      IsQueryBoundP (embed core (hwSpecSW (gp := gp) core (Pf := Pf × Bool))
        (liftComp p (romSpec core))) Q 0 := fun p =>
    isQueryBoundP_embed core _ Q _
      (by rw [liftComp_eq_liftM]; exact isQueryBoundP_liftM_probComp _ hU p)
  have hite : ∀ {a b : Prop} [Decidable a] [Decidable b], (a → b) →
      (if a then 1 else 0) ≤ (if b then 1 else 0) := by
    intro a b _ _ h
    by_cases ha : a
    · simp [ha, h ha]
    · simp [ha]
  rcases t with (t | t) | ⟨⟩ | msg | ⟨ctr, π⟩
  · exact (lift_query_run_ite Q (.inl t) s).mono (hite (h₁ t))
  · simp only [internImpl, StateT.run_mk]
    exact (isQueryBoundP_bind_zero (hsample _) fun _ => isQueryBoundP_pure _ _ _).mono
      (Nat.zero_le _)
  · simp only [internImpl, StateT.run_mk]
    exact (isQueryBoundP_bind_zero_right (isQueryBoundP_liftM_query_ite _) fun _ =>
      isQueryBoundP_pure _ _ _).mono (hite h₂)
  · simp only [internImpl, StateT.run_mk]
    exact (isQueryBoundP_bind_zero_right (isQueryBoundP_liftM_query_ite _) fun r => by
      rcases r with _ | ⟨W, hst'⟩ <;> exact isQueryBoundP_pure _ _ _).mono (hite (h₃ msg))
  · simp only [internImpl, StateT.run_mk]
    refine isQueryBoundP_bind_zero_left (hsample _) fun v => ?_
    exact (isQueryBoundP_bind_zero_right (isQueryBoundP_liftM_query_ite _) fun r => by
      rcases r with _ | ⟨p₃, hst'⟩ <;> exact isQueryBoundP_pure _ _ _).mono (hite (h₄ ctr π _))

/-- The budget of the internalized forger in the pure-gate development: the forger's budget
without the queries to the argument's oracle. -/
def _root_.SphincsG.SW.QueryBudgetSW.toPure (q : QueryBudgetSW) : QueryBudgetPure :=
  ⟨q.boot, q.sig0, q.sig1, q.hmsg, q.grind, q.thash⟩

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A bound on the forger's `P`-queries is a bound on the internalized forger's `Q`-queries. -/
theorem internalize_bound [Nonempty Pf]
    (Q : (internSpec gp core Pf).Domain → Prop) [DecidablePred Q]
    (P : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop)
    [DecidablePred P] (hU : ∀ n, ¬ Q (.inl (.inl n)))
    (h₁ : ∀ t, Q (.inl t) → P (.inl (.inl t)))
    (h₂ : Q (.inr (.inl ())) → P (.inr (.inl ())))
    (h₃ : ∀ msg, Q (.inr (.inr (.inl msg))) → P (.inr (.inr (.inl msg))))
    (h₄ : ∀ ctr π e, Q (.inr (.inr (.inr (ctr, (π, e))))) → P (.inr (.inr (.inr (ctr, π)))))
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) {n : ℕ}
    (pk : PublicKeyCore core) (bm : HwState gp core) (hst : HwStateSW gp core)
    (hadv : IsQueryBoundP (adv.main pk bm hst) P n) :
    IsQueryBoundP ((internalize core aSpec arg adv).main pk bm hst) Q n := by
  unfold internalize
  simp only [StateT.run'_eq]
  rw [isQueryBoundP_map_iff]
  simpa using isQueryBoundP_simulateQ_run_of_step_mul (k := 1) hadv
    (internImpl_step core aSpec Q P hU h₁ h₂ h₃ h₄ arg pk) (∅, hst)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The internalized forger stays within the forger's budget**: it makes the same hardware
queries and the same queries to the scheme's hash functions. -/
theorem internalize_withinBudget [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (q : QueryBudgetSW)
    (hq : adv.WithinBudgetSW arg q) :
    (internalize core aSpec arg adv).WithinBudgetPure (verdictArg core Pf) q.toPure := by
  refine ⟨fun pk bm hst => ⟨?_, ?_, ?_⟩, fun pk bm hst => ⟨?_, ?_, ?_⟩⟩
  · exact internalize_bound core aSpec _ _ (by simp) (by simp) (by simp) (by simp) (by simp)
      arg adv pk bm hst (hq.1 pk bm hst).1
  · exact internalize_bound core aSpec _ _ (by simp) (by simp) (by simp) (by simp) (by simp)
      arg adv pk bm hst (hq.1 pk bm hst).2.1
  · exact internalize_bound core aSpec _ _ (by simp) (by simp) (by simp) (by simp) (by simp)
      arg adv pk bm hst (hq.1 pk bm hst).2.2
  · exact internalize_bound core aSpec (IsHmsgQuery core) (inWorld (IsHmsgQuery core))
      (fun n => not_isHmsgQuery_unif core n)
      (fun t h => (isHmsgQuery_inl_iff core t).1 h) (by simp) (by simp) (by simp)
      arg adv pk bm hst (hq.2 pk bm hst).1
  · exact internalize_bound core aSpec (IsGrindQuery core) (inWorld (IsGrindQuery core))
      (fun n => not_isGrindQuery_unif core n)
      (fun t h => (isGrindQuery_inl_iff core t).1 h) (by simp) (by simp) (by simp)
      arg adv pk bm hst (hq.2 pk bm hst).2.1
  · exact internalize_bound core aSpec (IsThashQuery core) (inWorld (IsThashQuery core))
      (fun n => not_isThashQuery_unif core n)
      (fun t h => (isThashQuery_inl_iff core t).1 h) (by simp) (by simp) (by simp)
      arg adv pk bm hst (hq.2 pk bm hst).2.2.1

/-! ### The soundness adversary -/

/-- `Sig₁` queries of a forger against `scheme`. -/
abbrev IsSig1Q :
    ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop :=
  (· matches .inr (.inr (.inr _)))

section sound

variable (P₀ : (romSpec core).Domain → Prop) [DecidablePred P₀]
  (hU₀ : ∀ n, ¬ P₀ (.inl n)) (hT₀ : ∀ pk k ys, ¬ P₀ (.inr (.inl (.thash pk k ys))))
  (kG kH : ℕ) (hG₀ : ∀ d, (if P₀ (.inr (.inr d)) then 1 else 0) ≤ kG)
  (hH₀ : ∀ R s t msg, (if P₀ (.inr (.inl (.hmsg R s t msg))) then 1 else 0) ≤ kH)

include hU₀ hT₀ hG₀ hH₀ in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The second move after the gate costs at most `kG + kH`: one `grindStep` at the submitted
counter, the rest is uniform sampling and `T_ℓ`. -/
theorem hwFinish_bound (sk : SecretKeyCore core) (hst : HwStateSW gp core) (msg : List Byte)
    (x : GrindStatement gp core) :
    IsQueryBoundP (hwFinish core (locateAt core) sk hst msg x : OracleComp (romSpec core) _) P₀
      (kG + kH) := by
  unfold hwFinish
  simp only [locateAt, grindStep, bind_assoc, pure_bind]
  refine isQueryBoundP_bind (n := kG) (m := kH) ?_ fun R _ =>
    isQueryBoundP_bind_zero_right ?_ fun d => ?_
  · rw [hgrind_eq]
    exact (isQueryBoundP_liftM_query_ite _).mono (hG₀ _)
  · rw [hmsg_eq']
    exact (isQueryBoundP_liftM_query_ite _).mono (hH₀ _ _ _ _)
  · split
    · exact isQueryBoundP_pure _ _ _
    · refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_probComp P₀ hU₀ _) fun I' => ?_
      refine isQueryBoundP_bind_zero (forsSign_zero core P₀ hT₀ sk _ _) fun _ => ?_
      exact isQueryBoundP_bind_zero (prepare_zero core P₀ hT₀ sk I') fun _ =>
        isQueryBoundP_pure _ _ _

include hU₀ hT₀ hG₀ hH₀ in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The instrumented second move after the gate costs at most `(L + 1)(kG + kH)`: the dead
grind and the real second move. -/
theorem sndFinish_bound (sk : SecretKeyCore core) (hst : HwStateSW gp core)
    (w : Option (GrindStatement gp core × Pf)) (msg : List Byte) (x : GrindStatement gp core)
    (π : Pf) :
    IsQueryBoundP (sndFinish core sk hst w msg x π) P₀ ((gp.params.L + 1) * (kG + kH)) := by
  unfold sndFinish
  refine (isQueryBoundP_bind (n := gp.params.L * (kG + kH)) (m := kG + kH)
    (grindLang_bound_sw core P₀ kG kH hG₀ hH₀ _) fun b _ => ?_).mono (le_of_eq (by ring))
  exact isQueryBoundP_bind_zero_right (hwFinish_bound core P₀ hU₀ hT₀ kG kH hG₀ hH₀ sk hst msg x)
    fun r => by rcases r with _ | ⟨p₃, pred, hst'⟩ <;> exact isQueryBoundP_pure _ _ _

end sound

section soundRO

variable (P : (romSpec core + aSpec).Domain → Prop) [DecidablePred P]
  (hU : ∀ n, ¬ P (.inl (.inl n))) (hT : ∀ pk k ys, ¬ P (.inl (.inr (.inl (.thash pk k ys)))))
  (kG kH kV : ℕ) (hG' : ∀ d, (if P (.inl (.inr (.inr d))) then 1 else 0) ≤ kG)
  (hH' : ∀ R s t msg, (if P (.inl (.inr (.inl (.hmsg R s t msg)))) then 1 else 0) ≤ kH)

include hU hT hG' hH' in
omit [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The step bound of S's handler**: an ambient query (to the scheme's oracles or to the
argument's oracle) passes through, `Boot` and `Sig₀` make no `P`-queries, and `Sig₁` costs at
most the verifier's `P`-queries plus the dead grind plus the real second move. -/
theorem sndRO_step
    (p₁ : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop)
    [DecidablePred p₁] (hp₁ : ∀ a, p₁ (.inl a) ↔ P a) (hp₁r : ∀ u, ¬ p₁ (.inr u))
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (hV : ∀ x π, IsQueryBoundP (liftComp (arg.verify x π) (romSpec core + aSpec)) P kV)
    (sk : SecretKeyCore core)
    (t : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (s : SndState gp core Pf) :
    IsQueryBoundP ((((romSpec core + aSpec).passthrough + sndImpl core aSpec arg sk) t).run s) P
      ((if p₁ t then 1 else 0) +
        (if IsSig1Q core aSpec (Pf := Pf) t then kV + (gp.params.L + 1) * (kG + kH) else 0)) := by
  obtain ⟨hst, w⟩ := s
  rcases t with a | ⟨⟩ | msg | ⟨ctr, π⟩
  · rw [show (if p₁ (.inl a) then 1 else 0) +
        (if IsSig1Q core aSpec (Pf := Pf) (.inl a) then kV + (gp.params.L + 1) * (kG + kH)
          else 0) = if P a then 1 else 0 by simp [hp₁]]
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl]
    exact lift_query_run_ite P a (hst, w)
  · rw [show (if p₁ (.inr (.inl ())) then 1 else 0) +
        (if IsSig1Q core aSpec (Pf := Pf) (.inr (.inl ())) then
          kV + (gp.params.L + 1) * (kG + kH) else 0) = 0 by simp [hp₁r]]
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, sndImpl, StateT.run_mk]
    exact isQueryBoundP_bind_zero
      (isQueryBoundP_embed core aSpec P _ (hwBoot_zero core (fun t => P (.inl t)) hU hT sk))
      fun r => isQueryBoundP_pure _ _ _
  · rw [show (if p₁ (.inr (.inr (.inl msg))) then 1 else 0) +
        (if IsSig1Q core aSpec (Pf := Pf) (.inr (.inr (.inl msg))) then
          kV + (gp.params.L + 1) * (kG + kH) else 0) = 0 by simp [hp₁r]]
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, sndImpl, StateT.run_mk]
    exact isQueryBoundP_bind_zero
      (isQueryBoundP_embed core aSpec P _ (hwSign₀_zero core (fun t => P (.inl t)) hU sk hst msg))
      fun r => by rcases r with _ | ⟨W, hst'⟩ <;> exact isQueryBoundP_pure _ _ _
  · rw [show (if p₁ (.inr (.inr (.inr (ctr, π)))) then 1 else 0) +
        (if IsSig1Q core aSpec (Pf := Pf) (.inr (.inr (.inr (ctr, π)))) then
          kV + (gp.params.L + 1) * (kG + kH) else 0) = kV + (gp.params.L + 1) * (kG + kH) by
      simp [hp₁r]]
    simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, sndImpl, StateT.run_mk]
    rcases hp : hst.pending with _ | ⟨msg, W⟩
    · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · by_cases hL : ctr < gp.params.L
      · simp only [hL, ite_true]
        refine isQueryBoundP_bind (hV _ _) fun ok _ => ?_
        rcases ok with _ | _
        · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
        · exact isQueryBoundP_embed core aSpec P _
            (sndFinish_bound core (fun t => P (.inl t)) hU hT kG kH hG' hH' sk hst w msg _ π)
      · simp only [hL, ite_false]
        exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)

include hU hT hG' hH' in
omit [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- S's `P`-queries are the forger's `p₁`-queries plus, per `Sig₁`, the verifier's `P`-queries
and `(L + 1)(kG + kH)`. -/
theorem soundnessAdvSW_main_bound [Nonempty Pf]
    (p₁ : ((romSpec core + aSpec) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop)
    [DecidablePred p₁] (hp₁ : ∀ a, p₁ (.inl a) ↔ P a) (hp₁r : ∀ u, ¬ p₁ (.inr u))
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (hV : ∀ x π, IsQueryBoundP (liftComp (arg.verify x π) (romSpec core + aSpec)) P kV)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) {n qF : ℕ}
    (hadv : ∀ pk bm hst, IsQueryBoundP (adv.main pk bm hst) p₁ n)
    (hsig : ∀ pk bm hst, IsQueryBoundP (adv.main pk bm hst) (IsSig1Q core aSpec (Pf := Pf)) qF) :
    IsQueryBoundP (soundnessAdvSW core aSpec arg adv).main P
      (n + qF * (kV + (gp.params.L + 1) * (kG + kH))) := by
  unfold soundnessAdvSW
  dsimp only
  refine isQueryBoundP_bind_zero_left
    (isQueryBoundP_embed core aSpec P _ (keygen_zero core (fun t => P (.inl t)) hT hU))
    fun pksk => ?_
  rcases pksk with ⟨pk, sk⟩
  dsimp only
  refine isQueryBoundP_bind_zero_left
    (isQueryBoundP_embed core aSpec P _ (hwBoot_zero core (fun t => P (.inl t)) hU hT sk))
    fun r => ?_
  rcases r with ⟨bm, hst₀⟩
  dsimp only
  refine isQueryBoundP_bind_zero_right ?_ fun r => ?_
  · simpa using isQueryBoundP_simulateQ_run_of_step₂ (k₁ := 1) (hadv pk bm hst₀)
      (hsig pk bm hst₀)
      (sndRO_step core aSpec P hU hT kG kH kV hG' hH' p₁ hp₁ hp₁r arg hV sk) (hst₀, none)
  · rcases r with ⟨_, _, w?⟩
    exact isQueryBoundP_pure _ _ _

end soundRO

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] in
/-- The forger's `Sig₁` budget, for the named predicate. -/
theorem adv_sig1_boundRO (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (q : QueryBudgetSW)
    (hq : adv.WithinBudgetSW arg q) (pk : PublicKeyCore core) (bm : HwState gp core)
    (hst : HwStateSW gp core) :
    IsQueryBoundP (adv.main pk bm hst) (IsSig1Q core aSpec (Pf := Pf)) q.sig1 :=
  (isQueryBoundP_congr_pred fun t => by rcases t with t | ⟨⟩ | m | p <;> simp).1
    (hq.1 pk bm hst).2.2

omit [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **S makes at most `q_H + q_F (L + 1)` queries to `H_msg`.** -/
theorem soundnessAdvSW_hmsgQueryBound [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (q : QueryBudgetSW)
    (hq : adv.WithinBudgetSW arg q) :
    IsQueryBoundP (soundnessAdvSW core aSpec arg adv).main (IsHmsgQuery core)
      (q.hmsg + q.sig1 * (gp.params.L + 1)) := by
  have h := soundnessAdvSW_main_bound core aSpec (IsHmsgQuery core)
    (fun n => not_isHmsgQuery_unif core n) (fun pk k ys => not_isHmsgQuery_thash core pk k ys)
    0 1 0 (fun d => by simp [IsHmsgQuery]) (fun R s t msg => by split_ifs <;> omega)
    (inWorld (IsHmsgQuery core)) (fun a => Iff.rfl) (fun u => id) arg
    (fun x π => isQueryBoundP_liftComp_right _ _
      (isQueryBoundP_zero_of_forall_not (fun t => not_isHmsgQuery_inr core t) _))
    adv (fun pk bm hst => (hq.2 pk bm hst).1)
      (fun pk bm hst => adv_sig1_boundRO core aSpec arg adv q hq pk bm hst)
  simpa using h

omit [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **S makes at most `q_G + q_F (L + 1)` queries to `H^grind`.** -/
theorem soundnessAdvSW_grindQueryBound [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (q : QueryBudgetSW)
    (hq : adv.WithinBudgetSW arg q) :
    IsQueryBoundP (soundnessAdvSW core aSpec arg adv).main (IsGrindQuery core)
      (q.grind + q.sig1 * (gp.params.L + 1)) := by
  have h := soundnessAdvSW_main_bound core aSpec (IsGrindQuery core)
    (fun n => not_isGrindQuery_unif core n) (fun pk k ys => not_isGrindQuery_thash core pk k ys)
    1 0 0 (fun d => by split_ifs <;> omega) (fun R s t msg => by simp [IsGrindQuery])
    (inWorld (IsGrindQuery core)) (fun a => Iff.rfl) (fun u => id) arg
    (fun x π => isQueryBoundP_liftComp_right _ _
      (isQueryBoundP_zero_of_forall_not (fun t => not_isGrindQuery_inr core t) _))
    adv (fun pk bm hst => (hq.2 pk bm hst).2.1)
      (fun pk bm hst => adv_sig1_boundRO core aSpec arg adv q hq pk bm hst)
  simpa using h

omit [DecidableEq κ] [(t : κ) → SampleableType (aSpec.Range t)] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **S makes at most `q_ρ + q_F · v` queries to the argument's oracle**, if the verifier makes
at most `v`: the forger's queries, and one run of the verifier per second move. -/
theorem soundnessAdvSW_argQueryBound [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (q : QueryBudgetSW)
    (hq : adv.WithinBudgetSW arg q) (v : ℕ)
    (hv : ∀ x π, (arg.verify x π).IsQueryBoundP (fun _ => True) v) :
    IsQueryBoundP (soundnessAdvSW core aSpec arg adv).main IsArgQuery
      (q.arg + q.sig1 * v) := by
  have h := soundnessAdvSW_main_bound core aSpec IsArgQuery
    (fun n => by simp [IsArgQuery]) (fun pk k ys => by simp [IsArgQuery])
    0 0 v (fun d => by simp [IsArgQuery]) (fun R s t msg => by simp [IsArgQuery])
    (inWorld IsArgQuery) (fun a => Iff.rfl) (fun u => id) arg
    (fun x π => isQueryBoundP_liftComp_right _ _
      ((isQueryBoundP_congr_pred fun t => by simp [IsArgQuery]).1 (hv x π)))
    adv (fun pk bm hst => (hq.2 pk bm hst).2.2.2)
    (fun pk bm hst => adv_sig1_boundRO core aSpec arg adv q hq pk bm hst)
  simpa using h

end SphincsG.SW.Proof
