import VCVio

/-!
# Generic lemmas for the simulation proofs

Two equational tools used throughout the proof, both about `simulateQ` with `StateT`-valued
handlers:

* `Vector.ofFnM_run_map_eq_of_map_eq`: state projection through a `Vector.ofFnM` fold (the
  `B`-fold of `Boot`), the analogue of VCVio's `map_run_simulateQ_eq_of_query_map_eq` for
  handlers.
* `simulateQ_run_simulateQ`: composing an outer handler with an inner `StateT`-valued handler is
  simulation by the composed handler. This is what turns "run the reduction inside the game" into
  a single simulation of the original adversary.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace SphincsG

universe u v w

/-- State projection through `Vector.ofFnM`: if each component's run projects correctly, so does
the whole fold. -/
theorem Vector.ofFnM_run_map_eq_of_map_eq {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {σ₁ σ₂ β : Type u} (proj : σ₁ → σ₂) :
    ∀ {n : ℕ} (g : Fin n → StateT σ₁ m β) (g' : Fin n → StateT σ₂ m β)
      (_h : ∀ i s, Prod.map id proj <$> (g i).run s = (g' i).run (proj s)) (s : σ₁),
      Prod.map id proj <$> (Vector.ofFnM g).run s = (Vector.ofFnM g').run (proj s)
  | 0, g, g', _, s => by simp
  | n + 1, g, g', h, s => by
      rw [Vector.ofFnM_succ', Vector.ofFnM_succ']
      simp only [StateT.run_bind, StateT.run_pure, map_bind]
      rw [← h 0 s, bind_map_left]
      refine bind_congr fun x => ?_
      have ih := Vector.ofFnM_run_map_eq_of_map_eq proj (fun i => g i.succ) (fun i => g' i.succ)
        (fun i => h i.succ) x.2
      simp only [Prod.map_fst, Prod.map_snd, id_eq]
      rw [← ih, bind_map_left]
      simp [Prod.map]

/-- The composed handler: answer a `spec` query by running `impl` and simulating the result with
`h`. -/
def composeStateT {ι ι' : Type u} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {n : Type u → Type w} [Monad n] {σ : Type u}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (h : QueryImpl spec' n) :
    QueryImpl spec (StateT σ n) :=
  fun t => StateT.mk fun s => simulateQ h ((impl t).run s)

@[simp] lemma composeStateT_run {ι ι' : Type u} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {n : Type u → Type w} [Monad n] {σ : Type u}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (h : QueryImpl spec' n)
    (t : spec.Domain) (s : σ) :
    (composeStateT impl h t).run s = simulateQ h ((impl t).run s) := rfl

/-- Composing an outer handler `h` with an inner `StateT`-valued handler `impl`: simulating the
inner run with `h` is the simulation by the composed handler. -/
theorem simulateQ_run_simulateQ {ι ι' : Type u} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {n : Type u → Type w} [Monad n] [LawfulMonad n] {σ α : Type u}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (h : QueryImpl spec' n)
    (oa : OracleComp spec α) (s : σ) :
    simulateQ h ((simulateQ impl oa).run s) = (simulateQ (composeStateT impl h) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, composeStateT_run]
      refine bind_congr fun x => ?_
      exact ih x.1 x.2

/-- `simulateQ` commutes with `Vector.ofFnM`. -/
theorem simulateQ_ofFnM {ι : Type u} {spec : OracleSpec ι} {r : Type u → Type w} [Monad r]
    [LawfulMonad r] (impl : QueryImpl spec r) {β : Type u} :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec β),
      simulateQ impl (Vector.ofFnM f) = Vector.ofFnM fun i => simulateQ impl (f i)
  | 0, f => by simp
  | n + 1, f => by
      rw [Vector.ofFnM_succ', Vector.ofFnM_succ']
      simp only [simulateQ_bind, simulateQ_pure]
      refine bind_congr fun a => ?_
      rw [simulateQ_ofFnM impl fun i => f i.succ]

/-- Running a fold of lifted computations in `StateT` leaves the state untouched. -/
theorem ofFnM_lift_run {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ β : Type u} :
    ∀ {n : ℕ} (f : Fin n → m β) (s : σ),
      (Vector.ofFnM fun i => (StateT.lift (f i) : StateT σ m β)).run s =
        (fun v => (v, s)) <$> Vector.ofFnM f
  | 0, f, s => by simp
  | n + 1, f, s => by
      rw [Vector.ofFnM_succ', Vector.ofFnM_succ']
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, map_bind]
      refine bind_congr fun a => ?_
      rw [ofFnM_lift_run (fun i => f i.succ) s]
      simp

/-- Transport a bind along a state projection equation `Prod.map id proj <$> x = y`. -/
theorem bind_of_map_eq {m : Type u → Type v} [Monad m] [LawfulMonad m] {α σ₁ σ₂ β : Type u}
    {x : m (α × σ₁)} {y : m (α × σ₂)} {proj : σ₁ → σ₂} (h : Prod.map id proj <$> x = y)
    (k : α → σ₂ → m β) :
    x >>= (fun a => k a.1 (proj a.2)) = y >>= fun a => k a.1 a.2 := by
  rw [← h, bind_map_left]
  rfl

/-- A nested `StateT` run is the flattened run up to reassociation of the final states. -/
theorem run_run_eq_map_flattenStateT {ι : Type u} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ τ α : Type u}
    (impl : QueryImpl spec (StateT σ (StateT τ m))) (oa : OracleComp spec α) (s : σ) (q : τ) :
    ((simulateQ impl oa).run s).run q =
      (fun p : α × (σ × τ) => ((p.1, p.2.1), p.2.2)) <$>
        (simulateQ impl.flattenStateT oa).run (s, q) := by
  rw [OracleComp.simulateQ_flattenStateT_run]
  simp

/-- A handler extended by a passive component (never updated) runs as the base handler with the
component carried along. -/
theorem simulateQ_extendState_const_run {ι : Type u} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ Q α : Type u}
    (so : QueryImpl spec (StateT σ m)) (oa : OracleComp spec α) (s : σ) (q : Q) :
    (simulateQ (QueryImpl.extendState so fun _ _ _ _ q => q) oa).run (s, q) =
      (fun p : α × σ => (p.1, (p.2, q))) <$> (simulateQ so oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, QueryImpl.extendState_apply, bind_assoc, pure_bind, map_bind]
      exact bind_congr fun x => ih x.1 x.2

/-! ### Distribution-level facts about simulated runs -/

open MeasureTheory in
/-- Congruence for the output distribution of a simulated run under a bind. -/
theorem evalDist_run'_bind_congr {ι : Type} {spec : OracleSpec ι} {σ α β : Type}
    [MeasurableSpace β] (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α)
    (ob₁ ob₂ : α → OracleComp spec β)
    (h : ∀ a s, 𝒟[(simulateQ impl (ob₁ a)).run' s] = 𝒟[(simulateQ impl (ob₂ a)).run' s])
    (s : σ) :
    𝒟[(simulateQ impl (oa >>= ob₁)).run' s] = 𝒟[(simulateQ impl (oa >>= ob₂)).run' s] := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  exact evalDist_bind_congr _ _ _ fun x => by simpa only [StateT.run'_eq] using h x.1 x.2

open MeasureTheory in
/-- A trailing computation whose result is discarded does not change the output distribution of
a simulated run. -/
theorem evalDist_run'_dead_tail {ι : Type} {spec : OracleSpec ι} {σ β γ : Type}
    [MeasurableSpace γ] (impl : QueryImpl spec (StateT σ ProbComp)) (ob : OracleComp spec β)
    (x : γ) (s : σ) :
    𝒟[(simulateQ impl (ob >>= fun _ => pure x)).run' s] =
      𝒟[(simulateQ impl (pure x : OracleComp spec γ)).run' s] := by
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    map_bind, map_pure]
  rw [OracleComp.evalDist_bind_const]

open MeasureTheory in
/-- A leading uniform sample whose value is discarded does not change the output distribution of
a random-oracle run. -/
theorem evalDist_run'_dead_head {ι : Type} {hashSpec : OracleSpec ι} [DecidableEq ι]
    [∀ t, SampleableType (hashSpec.Range t)] {α β : Type} [MeasurableSpace β] (oa : ProbComp α)
    (ob : OracleComp (unifSpec + hashSpec) β) (c : hashSpec.QueryCache) :
    𝒟[(simulateQ hashSpec.romImpl (liftM oa >>= fun _ => ob)).run' c] =
      𝒟[(simulateQ hashSpec.romImpl ob).run' c] := by
  rw [simulateQ_bind, roSim.run'_liftM_bind]
  exact OracleComp.evalDist_bind_const _ _

/-- Running a lifted computation in `StateT` for any lift path: the state is untouched. -/
@[simp] theorem liftM_run_StateT' {m n : Type u → Type v} [Monad n] [MonadLiftT m n]
    {σ α : Type u} (x : m α) (s : σ) :
    (liftM x : StateT σ n α).run s = (liftM x : n α) >>= fun a => pure (a, s) := rfl

/-- Lifting into the same monad is the identity. -/
@[simp] theorem liftM_self {m : Type u → Type v} [Monad m] {α : Type u} (x : m α) :
    (liftM x : m α) = x := rfl

/-! ### A deterministic kernel with an invariant, at the distribution level -/

/-- If two handlers agree per query, as programs, after projecting the second handler's state on
states satisfying an invariant preserved by the second handler, then so do their simulations
followed by any continuation. -/
theorem evalDist_simulateQ_run_eq_of_step_inv {κ : Type} {spec : OracleSpec κ} {σ₁ σ₂ : Type}
    (K₁ : QueryImpl spec (StateT σ₁ ProbComp)) (K₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (proj : σ₂ → σ₁) (Inv : σ₂ → Prop)
    (hstep : ∀ (t : spec.Domain) (d : σ₂), Inv d →
      (K₁ t).run (proj d) = (fun z => (z.1, proj z.2)) <$> (K₂ t).run d)
    (hinv : ∀ (t : spec.Domain) (d : σ₂), Inv d → ∀ z ∈ support ((K₂ t).run d), Inv z.2)
    {α β : Type} [MeasurableSpace β] (oa : OracleComp spec α) (k : α → σ₁ → ProbComp β) :
    ∀ (d : σ₂), Inv d →
      𝒟[(simulateQ K₁ oa).run (proj d) >>= fun p => k p.1 p.2] =
        𝒟[(simulateQ K₂ oa).run d >>= fun p => k p.1 (proj p.2)] := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro d _; simp
  | query_bind t oa ih =>
      intro d hd
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, bind_assoc]
      rw [hstep t d hd, bind_map_left]
      exact evalDist_bind_congr_of_support _ _ _ fun z hz => ih z.1 z.2 (hinv t d hd z hz)


end SphincsG
