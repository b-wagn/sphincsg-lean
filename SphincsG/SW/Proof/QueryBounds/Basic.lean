import SphincsG.HW.Proof.QueryBounds.Basic
import SphincsG.SW.Proof.Statement.Reductions

/-!
# Software-assisted query-counting toolkit

The software-assisted analogues of the hardware helpers that mention the hardware oracle
specification (`embedHw`) or the hardware state (`grind`): transfer of a bound through
`embedHwSW`, and the `Grind` subroutine of the software making no `H^grind`/`H_msg` queries
beyond what the predicate allows. Everything generic is reused from
`SphincsG.HW.Proof.QueryBounds.Basic`.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof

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

end SphincsG.SW.Proof
