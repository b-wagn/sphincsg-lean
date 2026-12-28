import VCVio

/-!
# Potentials with query budgets

The generic engine of the random-oracle bound on ITSR-GRC: a *potential* `Φ b s` on the state
`s` of a simulated oracle and the *remaining query budget* `b` (four counters: `H_msg`,
`H^grind`, `Reset`, `Target` queries). If

* `Φ` is monotone in the budget,
* every query step does not increase `Φ` in expectation, where the step from budget `b + cost t`
  leaves budget `b` (`cost t` is the unit vector of the class of `t`), and
* `Φ 0 s ≥ 1` on every final state satisfying the event,

then the probability of the event at the end of a simulation of a program within budget `b` is
at most `Φ b s₀`. This is the supermartingale method of `probEvent_le_potential`
(`RomBound.lean`) with the budgets made explicit, so that reserve terms of the form
`(remaining queries) × (price per query)` can be part of the potential.
-/

open OracleComp OracleSpec ENNReal

namespace SphincsG.ITSR.ITSRGRC.Proof

/-- Four query budgets, as a product so that addition and the order are componentwise. -/
abbrev Budget := ℕ × ℕ × ℕ × ℕ

namespace Budget

/-- Remaining `H_msg` queries. -/
abbrev hmsg (b : Budget) : ℕ := b.1
/-- Remaining `H^grind` queries. -/
abbrev grind (b : Budget) : ℕ := b.2.1
/-- Remaining `Reset` queries. -/
abbrev reset (b : Budget) : ℕ := b.2.2.1
/-- Remaining `Target` queries. -/
abbrev target (b : Budget) : ℕ := b.2.2.2

end Budget

section potential

variable {ι : Type} {spec : OracleSpec ι} {σ α : Type}

variable (P₁ P₂ P₃ P₄ : ι → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
  [DecidablePred P₄]

/-- The budget consumed by one query: the unit vector of its class(es). -/
def queryCost (t : ι) : Budget :=
  (if P₁ t then 1 else 0, if P₂ t then 1 else 0, if P₃ t then 1 else 0, if P₄ t then 1 else 0)

variable {P₁ P₂ P₃ P₄}

/-- Within budget `b`: each class of queries is bounded by its component. -/
def WithinBudget (oa : OracleComp spec α) (b : Budget) : Prop :=
  oa.IsQueryBoundP P₁ b.hmsg ∧ oa.IsQueryBoundP P₂ b.grind ∧ oa.IsQueryBoundP P₃ b.reset ∧
    oa.IsQueryBoundP P₄ b.target

/-- A query bind within budget `b` has its continuations within a budget `b'` with
`b = b' + cost t`. -/
theorem WithinBudget.query_bind {t : ι} {mx : spec.Range t → OracleComp spec α} {b : Budget}
    (h : WithinBudget (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (P₄ := P₄) (liftM (spec.query t) >>= mx) b) :
    ∃ b' : Budget, b = b' + queryCost P₁ P₂ P₃ P₄ t ∧
      ∀ u, WithinBudget (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (P₄ := P₄) (mx u) b' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [isQueryBoundP_query_bind_iff] at h₁ h₂ h₃ h₄
  refine ⟨(if P₁ t then b.hmsg - 1 else b.hmsg, if P₂ t then b.grind - 1 else b.grind,
    if P₃ t then b.reset - 1 else b.reset, if P₄ t then b.target - 1 else b.target), ?_,
    fun u => ⟨h₁.2 u, h₂.2 u, h₃.2 u, h₄.2 u⟩⟩
  obtain ⟨b₁, b₂, b₃, b₄⟩ := b
  simp only [queryCost, Budget.hmsg, Budget.grind, Budget.reset, Budget.target, Prod.mk_add_mk,
    Prod.mk.injEq] at h₁ h₂ h₃ h₄ ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs with hP <;> simp_all <;> omega

/-- **Potential bound with budgets** (tsum form). -/
theorem tsum_potential_simulateQ_le_budget (impl : QueryImpl spec (StateT σ ProbComp))
    (Φ : Budget → σ → ℝ≥0∞) (hmono : ∀ b b' s, b ≤ b' → Φ b s ≤ Φ b' s)
    (hstep : ∀ (t : ι) (b : Budget) (s : σ),
      ∑' z, Pr{let x ← (impl t).run s}[x = z] * Φ b z.2 ≤ Φ (b + queryCost P₁ P₂ P₃ P₄ t) s)
    (oa : OracleComp spec α) (b : Budget)
    (hoa : WithinBudget (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (P₄ := P₄) oa b) (s : σ) :
    ∑' z, Pr{let x ← (simulateQ impl oa).run s}[x = z] * Φ 0 z.2 ≤ Φ b s := by
  induction oa using OracleComp.inductionOn generalizing b s with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure]
      rw [tsum_eq_single (x, s) (fun z hz => by
        let : Decidable ((x, s) = z) := Classical.dec _
        rw [prEvent_pure]; simp [hz.symm])]
      simpa using hmono 0 b s (by simp)
  | query_bind t oa ih =>
      obtain ⟨b', rfl, hb'⟩ := hoa.query_bind
      rw [simulateQ_query_bind, StateT.run_bind]
      calc ∑' z, Pr{let x ← (impl t).run s >>= fun u => (simulateQ impl (oa u.1)).run u.2}[x = z] *
            Φ 0 z.2
          = ∑' z, (∑' u, Pr{let x ← (impl t).run s}[x = u] *
              Pr{let x ← (simulateQ impl (oa u.1)).run u.2}[x = z]) * Φ 0 z.2 :=
            tsum_congr fun z => by rw [OracleComp.prEvent_bind_eq_tsum]
        _ = ∑' u, Pr{let x ← (impl t).run s}[x = u] *
              ∑' z, Pr{let x ← (simulateQ impl (oa u.1)).run u.2}[x = z] * Φ 0 z.2 := by
            simp_rw [← ENNReal.tsum_mul_right]
            rw [tsum_comm]
            refine tsum_congr fun u => ?_
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun z => by ring
        _ ≤ ∑' u, Pr{let x ← (impl t).run s}[x = u] * Φ b' u.2 := by
            gcongr with u
            exact ih u.1 b' (hb' u.1) u.2
        _ ≤ Φ (b' + queryCost P₁ P₂ P₃ P₄ t) s := hstep t b' s

/-- **Potential bound with budgets.** If a potential is monotone in the budget, at least `1` at
budget `0` on the final states satisfying `P`, and does not increase in expectation along every
query step (consuming the step's cost), then the probability of `P` at the end of a simulation
of a program within budget `b` is at most the potential of the initial state at budget `b`. -/
theorem probEvent_le_potential_budget (impl : QueryImpl spec (StateT σ ProbComp))
    (Φ : Budget → σ → ℝ≥0∞) (hmono : ∀ b b' s, b ≤ b' → Φ b s ≤ Φ b' s)
    (hstep : ∀ (t : ι) (b : Budget) (s : σ),
      ∑' z, Pr{let x ← (impl t).run s}[x = z] * Φ b z.2 ≤ Φ (b + queryCost P₁ P₂ P₃ P₄ t) s)
    (P : α × σ → Prop) (hP : ∀ z, P z → 1 ≤ Φ 0 z.2) (oa : OracleComp spec α) (b : Budget)
    (hoa : WithinBudget (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (P₄ := P₄) oa b) (s : σ) :
    Pr{let x ← (simulateQ impl oa).run s}[P x] ≤ Φ b s := by
  refine le_trans ?_ (tsum_potential_simulateQ_le_budget impl Φ hmono hstep oa b hoa s)
  classical
  rw [OracleComp.prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun z => ?_
  split_ifs with hz
  · exact le_mul_of_one_le_right' (hP z hz)
  · exact zero_le

end potential

end SphincsG.ITSR.ITSRGRC.Proof
