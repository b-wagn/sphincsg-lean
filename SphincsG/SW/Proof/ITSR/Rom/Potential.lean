import SphincsG.SW.Proof.ITSR.Rom.Game

/-!
# The ghost potential

The potential of the eager ITSR-GRCS game (`PLAN.md`, §7.2). Its pieces are the hardware proof's
(`HW/Proof/ITSR/Rom/State.lean`) at *derived* hardware states:

* the **all-view** `mk P (Q ++ G) c` of a state with real transcript `Q`, ghosts `G` and cache
  `c`: the candidates are the entries not recorded in `Q ++ G`, their covering terms read the
  leaves revealed by real *and* ghost targets, and the landing subsets range over candidates
  only (`candSumT`, `avgA` of the hardware proof);
* the **own term** of a ghost pair `p` (`ghostT`): the hardware candidate term of `p` at the
  all-view with every target of pair `p` removed (`Qminus`), so that `p` is a candidate there
  whose revealed leaves are those of all *other* targets. The ghost pairs (`ghostPairs`) are the
  pairs of the ghost list that are not pairs of a real target: each counts once, and a pair
  recorded for real cannot win any more;
* the seed reserve `res`: `bS (seeds + bG)/|𝒲| + C(bS, 2)/|𝒲|` with `bS` the remaining `Start`
  budget (the hardware `Budget.target` component), which is the seed term of `itsrgrcsBound` at
  the initial state.

`pot₀` is the potential of a state with no pending hit; on a state whose open session has a
stored hit `(i, (R, M, y))` the potential `pot₁` is the *average over the replacement instance
`I'`* of `pot₀` at `Prep.set i I'` with the hit appended to the ghosts (the `Finish` step, which
draws `I'`, is then a martingale step by definition). The potential `pot` is `1` on flagged
states and `⊤` on states violating the bookkeeping invariant `Good` (every target of the
transcript, the ghosts and the stored hit is cached with its digest), which every reachable
state satisfies.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.SW.Proof.ITSR

open SphincsG SphincsG.SW SphincsG.SW.Proof SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Derived hardware states -/

/-- An unflagged hardware state. -/
abbrev mk (P : Prep gp) (Qall : Trans gp core) (c : Cache core) : FState core := ⟨P, Qall, c, false⟩

/-- Remove every target with the pair `p`. -/
def Qminus (Qall : Trans gp core) (p : core.Y × HmsgInput core) : Trans gp core :=
  Qall.filter fun t => decide (Tgt.pair t ≠ p)

/-- The pairs of a transcript. -/
def pairs (Q : Trans gp core) : Finset (core.Y × HmsgInput core) := (Q.map Tgt.pair).toFinset

/-- The ghost pairs: pairs of the ghosts that are not pairs of a real target. -/
def ghostPairs (Q G : Trans gp core) : Finset (core.Y × HmsgInput core) := pairs core G \ pairs core Q

/-! ### The pieces -/

/-- **The own term of a ghost** with pair `p`, among the entries `E`. -/
noncomputable def ghostT (P : Prep gp) (Qall : Trans gp core) (c : Cache core)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) (p : core.Y × HmsgInput core) :
    ℝ≥0∞ :=
  candT core (mk core P (Qminus core Qall p) c) E w n F p

/-- The sum of the own terms of the ghost pairs. -/
noncomputable def ghostSum (P : Prep gp) (Q G : Trans gp core) (c : Cache core)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) : ℝ≥0∞ :=
  ∑ p ∈ ghostPairs core Q G, ghostT core P (Q ++ G) c E w n F p

/-- The hardware candidate sum and future-candidate reserve of a hardware state. -/
noncomputable def mainE (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) : ℝ≥0∞ :=
  candSumT core s E w n F + (F : ℝ≥0∞) * avgA core s E w n F

/-- **The main part**: the hardware pieces at the all-view, plus the ghosts' own terms. -/
noncomputable def coreE (P : Prep gp) (Q G : Trans gp core) (c : Cache core)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) : ℝ≥0∞ :=
  mainE core (mk core P (Q ++ G) c) E w n F + ghostSum core P Q G c E w n F

/-- **The seed reserve** at budget `b` (`b.target` is the remaining number of `Start` queries). -/
noncomputable def res (b : Budget) (c : Cache core) : ℝ≥0∞ :=
  (b.target : ℝ≥0∞) * (seeds core c + b.grind) / cardW core +
    (b.target.choose 2 : ℝ≥0∞) / cardW core

open Classical in
/-- The potential of a state without a pending hit: the main part at the budget's landing
weight, draw count and future-candidate count, plus the reserve; `1` on infinitely many
entries. -/
noncomputable def pot₀ (b : Budget) (P : Prep gp) (Q G : Trans gp core) (c : Cache core) :
    ℝ≥0∞ :=
  if h : (hmsgSet core c).Finite then
    coreE core P Q G c h.toFinset (wgt core b) (nDraws gp b) (Fcnt gp b) + res core b c
  else 1

/-- The potential of an unflagged state satisfying the invariant: the average over the
replacement instance on an open session with a stored hit. -/
noncomputable def pot₁ (b : Budget) (g : GState core) : ℝ≥0∞ :=
  match g.sess with
  | some (M, _, some (_, i, R, y)) =>
      ∑ I' : Inst gp, qInst gp * pot₀ core b (g.Prep.set i I') g.Q (g.ghosts ++ [(R, M, y)]) g.cache
  | _ => pot₀ core b g.Prep g.Q g.ghosts g.cache

/-! ### The invariant -/

/-- Every target of `Q` is cached with its digest. -/
def Cached (c : Cache core) (Q : Trans gp core) : Prop :=
  ∀ t ∈ Q, c (hIdx core t.1 t.2.1) = some t.2.2

/-- The bookkeeping invariant: the real targets, the ghosts and the stored hit are cached. -/
def Good (g : GState core) : Prop :=
  Cached core g.cache (g.Q ++ g.ghosts ++ sessGhost core g.sess)

open Classical in
/-- **The potential.** -/
noncomputable def pot (b : Budget) (g : GState core) : ℝ≥0∞ :=
  if g.flag then 1 else if Good core g then pot₁ core b g else ⊤

/-! ### Unfolding -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot_flag (b : Budget) {g : GState core} (h : g.flag = true) : pot core b g = 1 := by
  simp [pot, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot_of_bad (b : Budget) {g : GState core} (hf : g.flag = false) (hg : ¬ Good core g) :
    pot core b g = ⊤ := by
  simp [pot, hf, hg]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot_of_good (b : Budget) {g : GState core} (hf : g.flag = false) (hg : Good core g) :
    pot core b g = pot₁ core b g := by
  simp [pot, hf, hg]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot₁_of_closed (b : Budget) {g : GState core} (hs : g.sess = none) :
    pot₁ core b g = pot₀ core b g.Prep g.Q g.ghosts g.cache := by
  simp [pot₁, hs]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot₁_of_miss (b : Budget) {g : GState core} {M : HmsgInput core} {W : core.W}
    (hs : g.sess = some (M, W, none)) :
    pot₁ core b g = pot₀ core b g.Prep g.Q g.ghosts g.cache := by
  simp [pot₁, hs]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot₁_of_hit (b : Budget) {g : GState core} {M : HmsgInput core} {W : core.W} {ctr : ℕ}
    {i : Fin gp.params.B} {R : core.Y} {y : Dig gp} (hs : g.sess = some (M, W, some (ctr, i, R, y))) :
    pot₁ core b g =
      ∑ I' : Inst gp, qInst gp * pot₀ core b (g.Prep.set i I') g.Q (g.ghosts ++ [(R, M, y)]) g.cache := by
  simp [pot₁, hs]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot₀_of_finite (b : Budget) (P : Prep gp) (Q G : Trans gp core) {c : Cache core}
    (h : (hmsgSet core c).Finite) :
    pot₀ core b P Q G c =
      coreE core P Q G c h.toFinset (wgt core b) (nDraws gp b) (Fcnt gp b) + res core b c := by
  simp [pot₀, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot₀_of_infinite (b : Budget) (P : Prep gp) (Q G : Trans gp core) {c : Cache core}
    (h : ¬ (hmsgSet core c).Finite) : pot₀ core b P Q G c = 1 := by
  simp [pot₀, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A state with infinitely many entries has potential `1` whatever its session. -/
theorem pot₁_of_infinite (b : Budget) {g : GState core} (h : ¬ (hmsgSet core g.cache).Finite) :
    pot₁ core b g = 1 := by
  unfold pot₁
  split
  · simp_rw [pot₀_of_infinite core b _ _ _ h, mul_one, sum_qInst]
  · exact pot₀_of_infinite core b _ _ _ h

/-! ### The invariant -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Cached.mono {c c' : Cache core} (hc : c ≤ c') {Q : Trans gp core} (h : Cached core c Q) :
    Cached core c' Q :=
  fun t ht => hc (h t ht)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cached_append {c : Cache core} {Q Q' : Trans gp core} :
    Cached core c (Q ++ Q') ↔ Cached core c Q ∧ Cached core c Q' := by
  unfold Cached
  simp only [List.mem_append, or_imp, forall_and]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cached_singleton {c : Cache core} {t : Tgt gp core} :
    Cached core c [t] ↔ c (hIdx core t.1 t.2.1) = some t.2.2 := by
  unfold Cached
  simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cached_of_mem_iff {c : Cache core} {Q Q' : Trans gp core} (h : ∀ t, t ∈ Q' ↔ t ∈ Q)
    (hQ : Cached core c Q) : Cached core c Q' :=
  fun t ht => hQ t ((h t).1 ht)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A pair of a cached transcript is an entry. -/
theorem mem_hmsgSet_of_mem_pairs {c : Cache core} {Q : Trans gp core} (hQ : Cached core c Q)
    {p : core.Y × HmsgInput core} (hp : p ∈ pairs core Q) : p ∈ hmsgSet core c := by
  unfold pairs at hp
  rw [List.mem_toFinset, List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rw [mem_hmsgSet, hQ t ht]
  rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem mem_pairs {Q : Trans gp core} {p : core.Y × HmsgInput core} :
    p ∈ pairs core Q ↔ ∃ t ∈ Q, Tgt.pair t = p := by
  unfold pairs
  rw [List.mem_toFinset, List.mem_map]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pairs_append (Q Q' : Trans gp core) : pairs core (Q ++ Q') = pairs core Q ∪ pairs core Q' := by
  unfold pairs
  rw [List.map_append, List.toFinset_append]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pairs_singleton (t : Tgt gp core) : pairs core [t] = {Tgt.pair t} := by
  simp [pairs]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A cached transcript whose pair digest differs from the cached one: the pair is absent. -/
theorem notMem_pairs_of_cached {c : Cache core} {Q : Trans gp core} (hQ : Cached core c Q)
    {R : core.Y} {M : HmsgInput core} (h : c (hIdx core R M) = none) : (R, M) ∉ pairs core Q := by
  intro hp
  have := mem_hmsgSet_of_mem_pairs core hQ hp
  rw [mem_hmsgSet] at this
  simp [h] at this

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- In a cached transcript, a target is determined by its pair. -/
theorem mem_of_mem_pairs_of_cached {c : Cache core} {Q : Trans gp core} (hQ : Cached core c Q)
    {R : core.Y} {M : HmsgInput core} {y : Dig gp} (hc : c (hIdx core R M) = some y)
    (hp : (R, M) ∈ pairs core Q) : (R, M, y) ∈ Q := by
  obtain ⟨⟨R', M', y'⟩, ht, hpair⟩ := mem_pairs core |>.1 hp
  simp only [Tgt.pair, Prod.mk.injEq] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  have := hQ _ ht
  simp only at this
  rw [hc] at this
  obtain rfl := Option.some_injective _ this
  exact ht

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Qminus_append (Qall Q' : Trans gp core) (p : core.Y × HmsgInput core) :
    Qminus core (Qall ++ Q') p = Qminus core Qall p ++ Qminus core Q' p := by
  unfold Qminus
  rw [List.filter_append]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Qminus_singleton_of_ne (t : Tgt gp core) {p : core.Y × HmsgInput core} (h : Tgt.pair t ≠ p) :
    Qminus core [t] p = [t] := by
  unfold Qminus
  simp [h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Qminus_singleton_self (t : Tgt gp core) : Qminus core [t] (Tgt.pair t) = [] := by
  unfold Qminus
  simp

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Qminus_of_notMem_pairs (Qall : Trans gp core) {p : core.Y × HmsgInput core}
    (h : p ∉ pairs core Qall) : Qminus core Qall p = Qall := by
  unfold Qminus
  rw [List.filter_eq_self]
  intro t ht
  simp only [decide_eq_true_eq]
  intro hp
  exact h ((mem_pairs core).2 ⟨t, ht, hp⟩)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem mem_Qminus {Qall : Trans gp core} {p : core.Y × HmsgInput core} {t : Tgt gp core} :
    t ∈ Qminus core Qall p ↔ t ∈ Qall ∧ Tgt.pair t ≠ p := by
  unfold Qminus
  simp

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Qminus_congr_mem {Qall Qall' : Trans gp core} (h : ∀ t, t ∈ Qall' ↔ t ∈ Qall)
    (p : core.Y × HmsgInput core) (t : Tgt gp core) :
    t ∈ Qminus core Qall' p ↔ t ∈ Qminus core Qall p := by
  rw [mem_Qminus, mem_Qminus, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cached_Qminus {c : Cache core} {Qall : Trans gp core} (h : Cached core c Qall)
    (p : core.Y × HmsgInput core) : Cached core c (Qminus core Qall p) :=
  fun t ht => h t ((mem_Qminus core).1 ht).1

/-! ### Transcripts enter only through membership -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem revealed_congr_mem {Q Q' : Trans gp core} (h : ∀ t, t ∈ Q' ↔ t ∈ Q) (I : Inst gp)
    (j : Fin gp.params.toParams.k) : revealed core Q' I j = revealed core Q I j := by
  ext l
  simp only [revealed, List.mem_toFinset, List.mem_map, List.mem_filter, h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem fresh3_congr_mem {Q Q' : Trans gp core} (h : ∀ t, t ∈ Q' ↔ t ∈ Q)
    (RM : core.Y × HmsgInput core) (y : Dig gp) : Fresh3 core Q' RM y ↔ Fresh3 core Q RM y := by
  unfold Fresh3
  rw [h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cand_congr_mem {s s' : FState core} (hc : s'.cache = s.cache)
    (h : ∀ t, t ∈ s'.Q ↔ t ∈ s.Q) (I : Inst gp) (RM : core.Y × HmsgInput core) :
    Cand core s' I RM ↔ Cand core s I RM := by
  unfold Cand
  rw [hc]
  exact exists_congr fun y => and_congr_right fun _ => and_congr_left fun _ =>
    fresh3_congr_mem core h RM y

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selT_congr_mem {s s' : FState core} (hc : s'.cache = s.cache)
    (h : ∀ t, t ∈ s'.Q ↔ t ∈ s.Q) (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (j : Fin gp.params.toParams.k) : selT core s' I S j = selT core s I S j := by
  unfold selT
  rw [hc, revealed_congr_mem core h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gC_congr_mem {s s' : FState core} (hP : s'.Prep = s.Prep) (hc : s'.cache = s.cache)
    (h : ∀ t, t ∈ s'.Q ↔ t ∈ s.Q) (w : ℝ≥0∞) (n F : ℕ) (RM : core.Y × HmsgInput core)
    (S : Finset (core.Y × HmsgInput core)) : gC core s' w n F RM S = gC core s w n F RM S := by
  unfold gC
  rw [hc, hP]
  rcases hy : s.cache (hIdx core RM.1 RM.2) with _ | y
  · rfl
  · simp only
    by_cases hfr : Fresh3 core s.Q RM y
    · rw [ite_eq_left ((fresh3_congr_mem core h RM y).2 hfr), ite_eq_left hfr,
        cind_congr core _ S fun c _ => cand_congr_mem core hc h _ c]
      congr 2
      funext j
      unfold σS
      rw [selT_congr_mem core hc h]
    · rw [ite_eq_right (fun h' => hfr ((fresh3_congr_mem core h RM y).1 h')), ite_eq_right hfr]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gI_congr_mem {s s' : FState core} (hP : s'.Prep = s.Prep) (hc : s'.cache = s.cache)
    (h : ∀ t, t ∈ s'.Q ↔ t ∈ s.Q) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) : gI core s' w n F I S = gI core s w n F I S := by
  unfold gI
  rw [hP, cind_congr core _ S fun c _ => cand_congr_mem core hc h _ c]
  congr 2
  funext j
  unfold σIS
  rw [selT_congr_mem core hc h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_congr_mem {s s' : FState core} (hP : s'.Prep = s.Prep) (hc : s'.cache = s.cache)
    (h : ∀ t, t ∈ s'.Q ↔ t ∈ s.Q) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ)
    (RM : core.Y × HmsgInput core) : candT core s' E w n F RM = candT core s E w n F RM :=
  powSum_congr fun S _ => gC_congr_mem core hP hc h w n F RM S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem instA_congr_mem {s s' : FState core} (hP : s'.Prep = s.Prep) (hc : s'.cache = s.cache)
    (h : ∀ t, t ∈ s'.Q ↔ t ∈ s.Q) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ)
    (I : Inst gp) : instA core s' E w n F I = instA core s E w n F I :=
  powSum_congr fun S _ => gI_congr_mem core hP hc h w n F I S

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem mainE_congr_mem {s s' : FState core} (hP : s'.Prep = s.Prep) (hc : s'.cache = s.cache)
    (h : ∀ t, t ∈ s'.Q ↔ t ∈ s.Q) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (n F : ℕ) :
    mainE core s' E w n F = mainE core s E w n F := by
  unfold mainE candSumT avgA
  rw [Finset.sum_congr rfl fun RM _ => candT_congr_mem core hP hc h E w n F RM,
    Finset.sum_congr rfl fun I _ => instA_congr_mem core hP hc h E w n F I]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem ghostT_congr_mem (P : Prep gp) {Qall Qall' : Trans gp core}
    (h : ∀ t, t ∈ Qall' ↔ t ∈ Qall) (c : Cache core) (E : Finset (core.Y × HmsgInput core))
    (w : ℝ≥0∞) (n F : ℕ) (p : core.Y × HmsgInput core) :
    ghostT core P Qall' c E w n F p = ghostT core P Qall c E w n F p :=
  candT_congr_mem core (s := mk core P (Qminus core Qall p) c)
    (s' := mk core P (Qminus core Qall' p) c) rfl rfl (Qminus_congr_mem core h p) E w n F p

/-! ### Monotonicity -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem res_mono {b b' : Budget} (h : b ≤ b') (c : Cache core) : res core b c ≤ res core b' c := by
  obtain ⟨-, h2, -, h4⟩ := h
  unfold res
  have h2' : (b.grind : ℝ≥0∞) ≤ b'.grind := by exact_mod_cast h2
  have h4' : (b.target : ℝ≥0∞) ≤ b'.target := by exact_mod_cast h4
  have hch : ((b.target.choose 2 : ℕ) : ℝ≥0∞) ≤ (b'.target.choose 2 : ℕ) := by
    exact_mod_cast Nat.choose_le_choose 2 h4
  gcongr

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem mainE_mono (s : FState core) (E : Finset (core.Y × HmsgInput core)) {w w' : ℝ≥0∞}
    (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') :
    mainE core s E w n F ≤ mainE core s E w' n' F' := by
  unfold mainE
  have hF' : (F : ℝ≥0∞) ≤ F' := by exact_mod_cast hF
  gcongr
  · exact candSumT_mono core s E hw hn hF
  · exact avgA_mono core s E hw hn hF

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem ghostSum_mono (P : Prep gp) (Q G : Trans gp core) (c : Cache core)
    (E : Finset (core.Y × HmsgInput core)) {w w' : ℝ≥0∞} (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n')
    {F F' : ℕ} (hF : F ≤ F') : ghostSum core P Q G c E w n F ≤ ghostSum core P Q G c E w' n' F' :=
  Finset.sum_le_sum fun p _ => candT_mono core _ E hw hn hF p

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem coreE_mono (P : Prep gp) (Q G : Trans gp core) (c : Cache core)
    (E : Finset (core.Y × HmsgInput core)) {w w' : ℝ≥0∞} (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n')
    {F F' : ℕ} (hF : F ≤ F') : coreE core P Q G c E w n F ≤ coreE core P Q G c E w' n' F' :=
  add_le_add (mainE_mono core _ E hw hn hF) (ghostSum_mono core P Q G c E hw hn hF)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot₀_mono {b b' : Budget} (h : b ≤ b') (P : Prep gp) (Q G : Trans gp core) (c : Cache core) :
    pot₀ core b P Q G c ≤ pot₀ core b' P Q G c := by
  by_cases hfin : (hmsgSet core c).Finite
  · rw [pot₀_of_finite core b P Q G hfin, pot₀_of_finite core b' P Q G hfin]
    exact add_le_add (coreE_mono core P Q G c _ (wgt_mono core h) (nDraws_mono h) (Fcnt_mono h))
      (res_mono core h c)
  · rw [pot₀_of_infinite core b P Q G hfin, pot₀_of_infinite core b' P Q G hfin]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot₁_mono {b b' : Budget} (h : b ≤ b') (g : GState core) : pot₁ core b g ≤ pot₁ core b' g := by
  unfold pot₁
  split
  · exact Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left (pot₀_mono core h _ _ _ _) zero_le
  · exact pot₀_mono core h _ _ _ _

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pot_mono (b b' : Budget) (g : GState core) (h : b ≤ b') : pot core b g ≤ pot core b' g := by
  unfold pot
  split_ifs
  · exact le_rfl
  · exact pot₁_mono core h g
  · exact le_rfl

/-! ### Winning states -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Covering is monotone in the transcript. -/
theorem covered_mono {Q Q' : Trans gp core} (h : ∀ t ∈ Q, t ∈ Q') {y : Dig gp}
    (hcov : ITSRGRC.Covered (hmsgProblem core) Q y) : ITSRGRC.Covered (hmsgProblem core) Q' y := by
  intro l hl
  obtain ⟨t, ht, hI, hl'⟩ := hcov l hl
  exact ⟨t, h t ht, hI, hl'⟩

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- A winning cached output has potential at least `1`, whatever the ghosts. -/
theorem one_le_pot₀_of_wins (b : Budget) (P : Prep gp) (Q G : Trans gp core) (c : Cache core)
    (R : core.Y) (M : HmsgInput core) (y : Dig gp) (hw : ITSRGRC.Wins (hmsgProblem core) Q R M y)
    (hc : c (hIdx core R M) = some y) : 1 ≤ pot₀ core b P Q G c := by
  by_cases hfin : (hmsgSet core c).Finite
  · rw [pot₀_of_finite core b P Q G hfin]
    obtain ⟨hfresh, hcov⟩ := hw
    have hE : (R, M) ∈ hfin.toFinset := by rw [mem_toFinset_hmsgSet, hc]; rfl
    have hnotQ : (R, M) ∉ pairs core Q := by
      intro hp
      obtain ⟨t, ht, hpair⟩ := (mem_pairs core).1 hp
      exact hfresh t ht hpair
    refine le_trans ?_ le_self_add
    unfold coreE
    by_cases hG : (R, M) ∈ pairs core G
    · -- a ghost pair: its own term is at least one
      refine le_trans ?_ le_add_self
      unfold ghostSum
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_sdiff.2 ⟨hG, hnotQ⟩))
      unfold ghostT
      refine one_le_candT core _ _ _ _ _ R M y hc ?_ ?_
      · intro t ht
        exact ((mem_Qminus core).1 ht).2
      · refine covered_mono core (fun t ht => (mem_Qminus core).2 ⟨List.mem_append_left _ ht, ?_⟩) hcov
        exact hfresh t ht
    · -- a candidate of the all-view
      refine le_trans ?_ le_self_add
      unfold mainE
      refine le_trans ?_ le_self_add
      unfold candSumT
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hE)
      refine one_le_candT core _ _ _ _ _ R M y hc ?_ ?_
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact hfresh t ht
        · exact fun hp => hG ((mem_pairs core).2 ⟨t, ht, hp⟩)
      · exact covered_mono core (fun t ht => List.mem_append_left _ ht) hcov
  · rw [pot₀_of_infinite core b P Q G hfin]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- A winning final state whose output pair is cached has potential at least `1`. -/
theorem one_le_pot_of_wins (b : Budget) (z : (core.Y × HmsgInput core × Dig gp) × GState core)
    (hw : WinsAtG z) (hc : z.2.cache (hIdx core z.1.1 z.1.2.1) = some z.1.2.2) :
    1 ≤ pot core b z.2 := by
  unfold pot
  split_ifs with hf hg
  · exact le_rfl
  · unfold pot₁
    split
    · calc (1 : ℝ≥0∞) = ∑ _I' : Inst gp, qInst gp * 1 := by rw [mul_one, sum_qInst]
        _ ≤ _ := Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
          (one_le_pot₀_of_wins core b _ _ _ _ _ _ _ hw hc) zero_le
    · exact one_le_pot₀_of_wins core b _ _ _ _ _ _ _ hw hc
  · exact le_top

end SphincsG.SW.Proof.ITSR
