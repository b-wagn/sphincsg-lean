import SphincsG.HW.Proof.QueryBounds.Basic
import SphincsG.SW.Proof.Pure.Reductions

/-!
# Software-assisted query-counting toolkit

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

The software-assisted analogues of the hardware helpers that mention the hardware oracle
specification (`embedHw`) or the hardware state (`grind`): transfer of a bound through
`embedHwSW`, and the `Grind` subroutine of the software making no `H^grind`/`H_msg` queries
beyond what the predicate allows. Everything generic is reused from
`SphincsG.HW.Proof.QueryBounds.Basic`.
-/

open OracleComp OracleSpec SLHDSA SphincsG.ITSR SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  {Pf : Type}

/-- A bound on a forgery adversary transfers to its embedding into a reduction's world. -/
theorem isQueryBoundP_embedHwSW {κ : Type} (X : OracleSpec κ)
    (P : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop) [DecidablePred P]
    (P' : ((romSpec core + X) + hwSpecSW (gp := gp) core (Pf := Pf)).Domain → Prop)
    [DecidablePred P']
    (hl : ∀ t, P' (.inl (.inl t)) ↔ P (.inl t)) (hr : ∀ t, P' (.inr t) ↔ P (.inr t))
    {α : Type} (oa : OracleComp (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)) α) {n : ℕ}
    (h : IsQueryBoundP oa P n) : IsQueryBoundP (embedHwSW core X oa) P' n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [embedHwSW]
  | query_bind t oa ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rcases t with t | t
      · simp only [embedHwSW, simulateQ_bind, simulateQ_spec_query]
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨by simpa [hl] using h.1, fun u => ?_⟩
        have := ih u (h.2 u)
        rw [embedHwSW] at this
        simpa [hl] using this
      · simp only [embedHwSW, simulateQ_bind, simulateQ_spec_query]
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨by simpa [hr] using h.1, fun u => ?_⟩
        have := ih u (h.2 u)
        rw [embedHwSW] at this
        simpa [hr] using this

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  (P : (romSpec core).Domain → Prop) [DecidablePred P]

variable (hG : ∀ d, ¬ P (.inr (.inr d)))
  (hH : ∀ R s t msg, ¬ P (.inr (.inl (.hmsg R s t msg))))

include hG hH in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem grindFrom_zero_sw (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte)
    (W : core.W) : ∀ (ctr fuel : ℕ),
    IsQueryBoundP (grindFrom core pk Is msg W ctr fuel : OracleComp (romSpec core) _) P 0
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
        · exact grindFrom_zero_sw pk Is msg W (ctr + 1) fuel

include hG hH in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem grind_zero_sw (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte)
    (W : core.W) : IsQueryBoundP (grind core pk Is msg W : OracleComp (romSpec core) _) P 0 :=
  grindFrom_zero_sw core P hG hH pk Is msg W 0 gp.params.L

/-! ### Grinding with per-query costs

Each grinding attempt is one `H^grind` query and one `H_msg` query; with costs `kG`, `kH` per
query (`0` or `1` for the hash-query predicates), `fuel` attempts cost at most `fuel (kG + kH)`.
This bounds the dead grind of the soundness adversary `S`. -/

variable (kG kH : ℕ) (hG' : ∀ d, (if P (.inr (.inr d)) then 1 else 0) ≤ kG)
  (hH' : ∀ R s t msg, (if P (.inr (.inl (.hmsg R s t msg))) then 1 else 0) ≤ kH)

include hG' hH' in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem grindFrom_bound_sw (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte)
    (W : core.W) : ∀ (ctr fuel : ℕ),
    IsQueryBoundP (grindFrom core pk Is msg W ctr fuel : OracleComp (romSpec core) _) P
      (fuel * (kG + kH))
  | _, 0 => by simp [grindFrom]
  | ctr, fuel + 1 => by
      simp only [grindFrom, grindStep, bind_assoc, pure_bind]
      refine (isQueryBoundP_bind (n := kG) (m := kH + fuel * (kG + kH)) ?_ fun R _ =>
        isQueryBoundP_bind (n := kH) (m := fuel * (kG + kH)) ?_ fun d _ => ?_).mono
        (le_of_eq (by ring))
      · rw [hgrind_eq]
        exact (isQueryBoundP_liftM_query_ite _).mono (hG' _)
      · rw [hmsg_eq']
        exact (isQueryBoundP_liftM_query_ite _).mono (hH' _ _ _ _)
      · split
        · exact isQueryBoundP_pure _ _ _
        · exact grindFrom_bound_sw pk Is msg W (ctr + 1) fuel

include hG' hH' in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem grind_bound_sw (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte)
    (W : core.W) : IsQueryBoundP (grind core pk Is msg W : OracleComp (romSpec core) _) P
      (gp.params.L * (kG + kH)) :=
  grindFrom_bound_sw core P kG kH hG' hH' pk Is msg W 0 gp.params.L

include hG' hH' in
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Deciding membership in the language of first hits costs at most `L (kG + kH)`. -/
theorem grindLang_bound_sw (x : GrindStatement gp core) :
    IsQueryBoundP (grindLang core x : OracleComp (romSpec core) Bool) P
      (gp.params.L * (kG + kH)) := by
  unfold grindLang
  refine isQueryBoundP_bind_zero_right (grind_bound_sw core P kG kH hG' hH' _ _ _ _) fun hit => ?_
  rcases hit with _ | ⟨ctr, _, _, _⟩ <;> exact isQueryBoundP_pure _ _ _

end SphincsG.SW.Proof
