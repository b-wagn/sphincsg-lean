import SphincsG.ITSR.ITSRGRC.Proof.Union.TableWeighted
import SphincsG.ITSR.ITSRGRC.Proof.Union.Game
import SphincsG.ITSR.ITSRGRC.Proof.Rom.Loop

/-!
# The potential of the hidden-key game

The potential of the tighter bound lives on the state of the hidden-key game `H₁`
(`Game.lean`). Its *entries* are the adversary's cached pairs and the attempt points (by index);
the *table* `tbl d` records their digests and which of them are recorded targets. A point whose
randomizer is still hidden carries the *exposure weight* `ew = bH · cY`: the adversary's `bH`
remaining `H_msg` queries each expose it with probability at most `cY = 1/(|Y| − cap)`, where
`cap` bounds the number of keys ever used for a message within the budget. The potential at
budget `b` on a good state is

  `Σ_{e ∈ E} wt(e) · candTT e + (bH + L bT · ew) · avgAT`

with `w = L bT / |Y|`, `n = B bR + bT` draws, `F = bH + L bT` future entries, where the second
summand reserves `avgAT` for each of the `bH` future adversary digests and `ew · avgAT` for each
of the `L bT` future attempt digests. It is `0` on bad states (the event is `win ∧ ¬bad`) and `1`
on states with infinitely many cached pairs.

This file defines the potential and the invariant of the hidden-key game it relies on, and
identifies the table after each transition with a table update of `Table.lean`.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### The table of a state -/

/-- The digest of an entry. -/
def digOf (d : HState core) : Ent gp core → Option (Dig gp)
  | .inl (R, M) => d.cache (hIdx core R M)
  | .inr i => (d.pts[i]?).map HPt.y

open Classical in
/-- Whether an entry's digest is recorded. -/
noncomputable def recOf (d : HState core) : Ent gp core → Dig gp → Bool
  | .inl (R, M), y => decide (d.cache (hIdx core R M) = some y ∧ (R, M, y) ∈ d.Q)
  | .inr i, y => decide (∃ p, d.pts[i]? = some p ∧ p.y = y ∧ ∃ R, p.key = some R ∧ (R, p.M, y) ∈ d.Q)

/-- The table of a hidden-key state. -/
noncomputable def tbl (d : HState core) : Table gp core := ⟨d.Prep, d.Q, digOf d, recOf d⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem tbl_Prep (d : HState core) : (tbl d).Prep = d.Prep := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem tbl_Q (d : HState core) : (tbl d).Q = d.Q := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem tbl_dig (d : HState core) : (tbl d).dig = digOf d := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem tbl_recd (d : HState core) : (tbl d).recd = recOf d := rfl

/-- The entries: the cached pairs and the points. -/
noncomputable def ents (d : HState core) (hfin : (hmsgSet core d.cache).Finite) : Finset (Ent gp core) :=
  hfin.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (Finset.range d.pts.length).map ⟨Sum.inr, Sum.inr_injective⟩

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem mem_ents (d : HState core) (hfin : (hmsgSet core d.cache).Finite) (e : Ent gp core) :
    e ∈ ents d hfin ↔ (∃ RM, e = .inl RM ∧ (d.cache (hIdx core RM.1 RM.2)).isSome) ∨
      (∃ i, e = .inr i ∧ i < d.pts.length) := by
  unfold ents
  rcases e with RM | i
  · simp [Set.Finite.mem_toFinset, mem_hmsgSet]
  · simp

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem inl_mem_ents (d : HState core) (hfin : (hmsgSet core d.cache).Finite) (RM) :
    (.inl RM : Ent gp core) ∈ ents d hfin ↔ (d.cache (hIdx core RM.1 RM.2)).isSome := by
  rw [mem_ents]; simp

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem inr_mem_ents (d : HState core) (hfin : (hmsgSet core d.cache).Finite) (i : ℕ) :
    (.inr i : Ent gp core) ∈ ents d hfin ↔ i < d.pts.length := by
  rw [mem_ents]; simp

/-- A hidden entry: a point whose key is unknown. -/
def isHid (d : HState core) : Ent gp core → Prop
  | .inl _ => False
  | .inr i => ∃ p, d.pts[i]? = some p ∧ p.key = none

instance (d : HState core) (e : Ent gp core) : Decidable (isHid d e) := by
  unfold isHid; cases e <;> infer_instance

/-- The weight of an entry: the exposure weight `ew` for a hidden point, `1` otherwise. -/
noncomputable def wt (ew : ℝ≥0∞) (d : HState core) (e : Ent gp core) : ℝ≥0∞ :=
  if isHid d e then ew else 1

/-! ### The exposure weight -/

/-- The number of keys visibly used: cached pairs and points with known keys. -/
noncomputable def visCnt (d : HState core) (hfin : (hmsgSet core d.cache).Finite) : ℕ :=
  hfin.toFinset.card + (d.pts.filter fun p => p.key.isSome).length

/-- The number of keys that may ever be used within the budget `b`. -/
noncomputable def cap (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) : ℕ :=
  visCnt d hfin + b.hmsg + b.target

/-- The exposure probability bound `1 / (|Y| − cap)`. -/
noncomputable def cY (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) : ℝ≥0∞ :=
  (cardY core - (cap b d hfin : ℝ≥0∞))⁻¹

/-- The exposure weight of a hidden point: `bH · cY`. -/
noncomputable def ew (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) : ℝ≥0∞ :=
  (b.hmsg : ℝ≥0∞) * cY b d hfin

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cY_mono {b b' : Budget} (hb : b ≤ b') (d : HState core) (hfin : (hmsgSet core d.cache).Finite) :
    cY b d hfin ≤ cY b' d hfin := by
  unfold cY cap
  obtain ⟨h1, -, -, h4⟩ := hb
  refine ENNReal.inv_le_inv.2 (tsub_le_tsub_left ?_ _)
  exact_mod_cast Nat.add_le_add (Nat.add_le_add_left h1 _) h4

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ew_mono {b b' : Budget} (hb : b ≤ b') (d : HState core) (hfin : (hmsgSet core d.cache).Finite) :
    ew b d hfin ≤ ew b' d hfin := by
  unfold ew
  have : (b.hmsg : ℝ≥0∞) ≤ b'.hmsg := by exact_mod_cast hb.1
  exact mul_le_mul' this (cY_mono hb d hfin)

/-! ### The potential -/

/-- The pieces of the potential with explicit parameters: the weighted candidate sum and the
reserve `G · avgAT`. -/
noncomputable def pieces (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (E : Finset (Ent gp core))
    (w : ℝ≥0∞) (n F : ℕ) (G : ℝ≥0∞) : ℝ≥0∞ :=
  wsum ω T E w n F + G * avgAT T E w n F

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem pieces_mono {ω ω' : Ent gp core → ℝ≥0∞} (hω : ∀ e, ω e ≤ ω' e) (T : Table gp core)
    (E : Finset (Ent gp core)) {w w' : ℝ≥0∞} (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ}
    (hF : F ≤ F') {G G' : ℝ≥0∞} (hG : G ≤ G') :
    pieces ω T E w n F G ≤ pieces ω' T E w' n' F' G' :=
  add_le_add ((wsum_mono ω T E hw hn hF).trans (wsum_mono_ω hω T E w' n' F'))
    (mul_le_mul' hG (avgAT_mono T E hw hn hF))

/-- The reserve factor at budget `b`: `bH` future adversary digests plus `L bT` future attempt
digests at the exposure weight. -/
noncomputable def resv (gp : ValidatedParams) (b : Budget) (ew : ℝ≥0∞) : ℝ≥0∞ :=
  (b.hmsg : ℝ≥0∞) + (gp.params.L : ℝ≥0∞) * b.target * ew

/-- The potential on a good finite state with explicit entries. -/
noncomputable def ΦEH (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) : ℝ≥0∞ :=
  pieces (wt (ew b d hfin) d) (tbl d) (ents d hfin) (wgt core b) (nDraws gp b) (Fcnt gp b)
    (resv gp b (ew b d hfin))

open Classical in
/-- **The potential.** -/
noncomputable def ΦH (b : Budget) (d : HState core) : ℝ≥0∞ :=
  if d.bad then 0 else
    if h : (hmsgSet core d.cache).Finite then ΦEH b d h else 1

/-- The reserve factor inside a `Target` query with `f` attempts left. -/
noncomputable def resvIn (gp : ValidatedParams) (f : ℕ) (b : Budget) (ew : ℝ≥0∞) : ℝ≥0∞ :=
  (b.hmsg : ℝ≥0∞) + ((f : ℝ≥0∞) + (gp.params.L : ℝ≥0∞) * b.target) * ew

/-- The exposure weight inside a `Target` query: computed at the pre-query cap, which is the cap
after the query's hit (if any). -/
noncomputable def ewIn (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) : ℝ≥0∞ :=
  (b.hmsg : ℝ≥0∞) * cY (b + (0, 0, 0, 1)) d hfin

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ew_le_ewIn (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) :
    ew b d hfin ≤ ewIn b d hfin :=
  mul_le_mul' le_rfl (cY_mono (by obtain ⟨b1, b2, b3, b4⟩ := b; simp [Prod.le_def]) d hfin)

/-- The inner potential with explicit entries. -/
noncomputable def ΦinEH (f : ℕ) (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) :
    ℝ≥0∞ :=
  pieces (wt (ewIn b d hfin) d) (tbl d) (ents d hfin) (wgtIn core f b) (nDraws gp b + 1) (Fat gp f b)
    (resvIn gp f b (ewIn b d hfin))

open Classical in
/-- **The potential inside a `Target` query** with `f` attempts left and the post-query budget. -/
noncomputable def ΦinH (f : ℕ) (b : Budget) (d : HState core) : ℝ≥0∞ :=
  if d.bad then 0 else
    if h : (hmsgSet core d.cache).Finite then ΦinEH f b d h else 1

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ΦH_bad (b : Budget) {d : HState core} (h : d.bad = true) : ΦH b d = 0 := by
  simp [ΦH, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ΦH_of_finite (b : Budget) {d : HState core} (hb : d.bad = false)
    (h : (hmsgSet core d.cache).Finite) : ΦH b d = ΦEH b d h := by
  simp [ΦH, hb, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ΦH_of_infinite (b : Budget) {d : HState core} (hb : d.bad = false)
    (h : ¬ (hmsgSet core d.cache).Finite) : ΦH b d = 1 := by
  simp [ΦH, hb, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ΦinH_bad (f : ℕ) (b : Budget) {d : HState core} (h : d.bad = true) : ΦinH f b d = 0 := by
  simp [ΦinH, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ΦinH_of_finite (f : ℕ) (b : Budget) {d : HState core} (hb : d.bad = false)
    (h : (hmsgSet core d.cache).Finite) : ΦinH f b d = ΦinEH f b d h := by
  simp [ΦinH, hb, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ΦinH_of_infinite (f : ℕ) (b : Budget) {d : HState core} (hb : d.bad = false)
    (h : ¬ (hmsgSet core d.cache).Finite) : ΦinH f b d = 1 := by
  simp [ΦinH, hb, h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem wt_mono {e₁ e₂ : ℝ≥0∞} (h : e₁ ≤ e₂) (d : HState core) (e : Ent gp core) :
    wt e₁ d e ≤ wt e₂ d e := by
  unfold wt; split_ifs <;> simp [h]

omit [SampleableType (Bytes gp.params.m)] in
theorem resv_mono {b b' : Budget} (hb : b ≤ b') {e₁ e₂ : ℝ≥0∞} (h : e₁ ≤ e₂) :
    resv gp b e₁ ≤ resv gp b' e₂ := by
  unfold resv
  have h1 : (b.hmsg : ℝ≥0∞) ≤ b'.hmsg := by exact_mod_cast hb.1
  have h4 : (b.target : ℝ≥0∞) ≤ b'.target := by exact_mod_cast hb.2.2.2
  exact add_le_add h1 (mul_le_mul' (mul_le_mul' le_rfl h4) h)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The potential is monotone in the budget. -/
theorem ΦH_mono (b b' : Budget) (d : HState core) (h : b ≤ b') : ΦH b d ≤ ΦH b' d := by
  unfold ΦH
  split_ifs with hb hfin
  · exact le_rfl
  · unfold ΦEH
    exact pieces_mono (wt_mono (ew_mono h d hfin) d) _ _ (wgt_mono core h) (nDraws_mono h)
      (Fcnt_mono h) (resv_mono h (ew_mono h d hfin))
  · exact le_rfl

/-! ### The invariant -/

/-- The invariant of the hidden-key game used by the potential. -/
structure PInv (d : HState core) : Prop where
  /-- A point with a known key is not cached as a pair. -/
  key_cache : ∀ p ∈ d.pts, ∀ R, p.key = some R → d.cache (hIdx core R p.M) = none
  /-- Known keys are distinct among the points of one message. -/
  key_inj : ∀ (i j : ℕ) (p q : HPt gp core) (R : core.Y), d.pts[i]? = some p → d.pts[j]? = some q →
    p.key = some R → q.key = some R → p.M = q.M → i = j
  /-- Every recorded target is visible with its digest. -/
  rec_vis : ∀ t ∈ d.Q, visDig d t.1 t.2.1 = some t.2.2
  /-- The hidden points of a message fit into its unused keys. -/
  hid_le : ∀ M, (hiddenIdx d.pts M).length ≤ (unusedKeys d M).card

/-! ### Visibility -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_of_cache {d : HState core} {R : core.Y} {M : HmsgInput core} {y : Dig gp}
    (h : d.cache (hIdx core R M) = some y) : visDig d R M = some y := by
  unfold visDig; rw [h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_eq_none_iff (d : HState core) (R : core.Y) (M : HmsgInput core) :
    visDig d R M = none ↔ d.cache (hIdx core R M) = none ∧
      ∀ p ∈ d.pts, ¬ (p.key = some R ∧ p.M = M) := by
  unfold visDig
  rcases h : d.cache (hIdx core R M) with _ | y
  · simp only [Option.map_eq_none_iff, List.find?_eq_none, true_and]
    simp
  · simp

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_of_pt {d : HState core} {R : core.Y} {M : HmsgInput core} (hc : d.cache (hIdx core R M) = none)
    {p : HPt gp core} (hp : p ∈ d.pts) (hk : p.key = some R) (hM : p.M = M) :
    ∃ q ∈ d.pts, q.key = some R ∧ q.M = M ∧ visDig d R M = some q.y := by
  unfold visDig
  rw [hc]
  simp only
  have hsome : (d.pts.find? fun q => decide (q.key = some R ∧ q.M = M)).isSome := by
    rw [List.find?_isSome]
    exact ⟨p, hp, by simp [hk, hM]⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hsome
  have hqmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [decide_eq_true_eq] at hqp
  exact ⟨q, hqmem, hqp.1, hqp.2, by rw [hq]; rfl⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- An unused key has no recorded target. -/
theorem notMem_Q_of_visDig_none (d : HState core) (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (h : visDig d R M = none) (y : Dig gp) : (R, M, y) ∉ d.Q := by
  intro hmem
  have := hI.rec_vis _ hmem
  simp only at this
  rw [h] at this
  cases this

/-! ### Table identities -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Table equality from the fields. -/
theorem Table.ext' {T T' : Table gp core} (hP : T.Prep = T'.Prep) (hQ : T.Q = T'.Q)
    (hd : ∀ e, T.dig e = T'.dig e) (hr : ∀ e y, T.recd e y = T'.recd e y) : T = T' := by
  obtain ⟨P, Q, dg, rc⟩ := T
  obtain ⟨P', Q', dg', rc'⟩ := T'
  simp only at hP hQ hd hr
  subst hP hQ
  congr 1
  · exact funext hd
  · exact funext fun e => funext fun y => hr e y

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- A cache change at a non-`H_msg` index does not change the table. -/
theorem tbl_cache_other (d : HState core) {t : (hashSpec core).Domain} (u : (hashSpec core).Range t)
    (ht : NotHmsg core t) : tbl { d with cache := d.cache.cacheQuery t u } = tbl d := by
  refine Table.ext' rfl rfl ?_ ?_
  · rintro (⟨R, M⟩ | i)
    · simp only [tbl_dig, digOf]
      exact QueryCache.cacheQuery_of_ne _ _ (ht R M).symm
    · rfl
  · rintro (⟨R, M⟩ | i) y
    · simp only [tbl_recd, recOf]
      rw [QueryCache.cacheQuery_of_ne _ _ (ht R M).symm]
    · rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem tbl_setPrep (d : HState core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    tbl { d with Prep := P } = (tbl d).setPrep P := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem recOf_inl_iff (d : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp) :
    recOf d (.inl (R, M)) y = true ↔ d.cache (hIdx core R M) = some y ∧ (R, M, y) ∈ d.Q := by
  simp [recOf]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem recOf_inr_iff (d : HState core) (i : ℕ) (y : Dig gp) :
    recOf d (.inr i) y = true ↔
      ∃ p, d.pts[i]? = some p ∧ p.y = y ∧ ∃ R, p.key = some R ∧ (R, p.M, y) ∈ d.Q := by
  simp [recOf]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- Caching a fresh pair whose key was unused. -/
theorem tbl_fresh_pair (d : HState core) (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (hv : visDig d R M = none) (y : Dig gp) :
    tbl { d with cache := d.cache.cacheQuery (hIdx core R M) y } = (tbl d).add (.inl (R, M)) y := by
  have hc : d.cache (hIdx core R M) = none := ((visDig_eq_none_iff d R M).1 hv).1
  refine Table.ext' rfl rfl ?_ ?_
  · rintro (⟨R', M'⟩ | i)
    · simp only [tbl_dig, digOf, Table.add]
      by_cases h : (R', M') = (R, M)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp [QueryCache.cacheQuery_self]
      · rw [QueryCache.cacheQuery_of_ne _ _ fun h' => h ((hIdx_inj core).1 h'),
          Function.update_of_ne (by simpa using h)]
        rfl
    · rfl
  · rintro (⟨R', M'⟩ | i) y'
    · simp only [tbl_recd, Table.add]
      rw [Bool.eq_iff_iff, recOf_inl_iff, recOf_inl_iff]
      dsimp only
      by_cases h : (R', M') = (R, M)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [hc, QueryCache.cacheQuery_self]
        simp only [reduceCtorEq, false_and, iff_false, not_and, Option.some.injEq]
        rintro rfl
        exact notMem_Q_of_visDig_none d hI hv _
      · rw [QueryCache.cacheQuery_of_ne _ _ fun h' => h ((hIdx_inj core).1 h')]
    · rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- Exposing a hidden point at an unused key. -/
theorem tbl_expose (d : HState core) (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (hv : visDig d R M = none) {i : ℕ} {p : HPt gp core} (hp : d.pts[i]? = some p) (hM : p.M = M)
    (hk : p.key = none) :
    tbl { d with pts := setKey d.pts i R } = tbl d := by
  refine Table.ext' rfl rfl ?_ ?_
  · rintro (RM | j)
    · rfl
    · simp only [tbl_dig, digOf, setKey]
      by_cases hij : i = j
      · subst hij
        rw [List.getElem?_modify_eq, hp]
        rfl
      · rw [List.getElem?_modify_ne _ _ hij]
  · rintro (RM | j) y
    · rfl
    · simp only [tbl_recd]
      rw [Bool.eq_iff_iff, recOf_inr_iff, recOf_inr_iff]
      dsimp only [setKey]
      by_cases hij : i = j
      · subst hij
        rw [List.getElem?_modify_eq, hp, Option.map_eq_map, Option.map_some]
        constructor
        · rintro ⟨q, hq, hy, R', hR', hmem⟩
          obtain rfl := Option.some_injective _ hq
          simp only [Option.some.injEq] at hR'
          subst hR'
          have hmem' : (R, M, y) ∈ d.Q := by simpa [hM] using hmem
          exact absurd hmem' (notMem_Q_of_visDig_none d hI hv y)
        · rintro ⟨q, hq, hy, R', hR', hmem⟩
          obtain rfl := Option.some_injective _ hq
          rw [hk] at hR'; cases hR'
      · rw [List.getElem?_modify_ne _ _ hij]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- The point `p` with key `R` and message `M` is visible at `(R, M)`. -/
theorem visDig_pt_eq (d : HState core) (hI : PInv d) {i : ℕ} {p : HPt gp core}
    (hp : d.pts[i]? = some p) {R : core.Y} (hk : p.key = some R) :
    visDig d R p.M = some p.y := by
  have hmem : p ∈ d.pts := List.mem_of_getElem? hp
  have hc := hI.key_cache p hmem R hk
  obtain ⟨q, hqmem, hqk, hqM, hvis⟩ := visDig_of_pt hc hmem hk rfl
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hqmem
  have := hI.key_inj i j p q R hp hj hk hqk hqM.symm
  subst this
  rw [hp] at hj
  obtain rfl := Option.some_injective _ hj
  exact hvis

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The common shape of a recording. -/
theorem tbl_hit_of (d d' : HState core) (t : ITSRGRC.Target core.Y (HmsgInput core) (Dig gp))
    (i : Fin gp.params.B) (I' : Inst gp) (e₀ : Ent gp core)
    (hP : d'.Prep = d.Prep.set i I') (hQ : d'.Q = d.Q ++ [t])
    (hdig : ∀ e, digOf d' e = digOf d e)
    (hrec : ∀ e y, recOf d' e y = (recOf d e y || decide (e = e₀ ∧ y = t.2.2))) :
    tbl d' = (tbl d).hit t i I' e₀ :=
  Table.ext' hP hQ hdig hrec

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A hit on a cached pair. -/
theorem tbl_hit_pair (d : HState core) (hI : PInv d) {R : core.Y} {M : HmsgInput core} {y : Dig gp}
    (hc : d.cache (hIdx core R M) = some y) (i : Fin gp.params.B) (I' : Inst gp) :
    tbl { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, y)] } =
      (tbl d).hit (R, M, y) i I' (.inl (R, M)) := by
  refine tbl_hit_of d _ (R, M, y) i I' (.inl (R, M)) rfl rfl (fun e => rfl) ?_
  rintro (⟨R', M'⟩ | j) y'
  · rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, recOf_inl_iff, recOf_inl_iff]
    dsimp only
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Sum.inl.injEq]
    constructor
    · rintro ⟨hcc, hmem | ⟨rfl, rfl, rfl⟩⟩
      · exact Or.inl ⟨hcc, hmem⟩
      · exact Or.inr ⟨⟨rfl, rfl⟩, rfl⟩
    · rintro (⟨hcc, hmem⟩ | ⟨⟨rfl, rfl⟩, rfl⟩)
      · exact ⟨hcc, Or.inl hmem⟩
      · exact ⟨hc, Or.inr ⟨rfl, rfl, rfl⟩⟩
  · rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, recOf_inr_iff, recOf_inr_iff]
    dsimp only
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and, or_false]
    constructor
    · rintro ⟨p, hp, hy, R'', hk, hmem | ⟨hR, hM, hy'⟩⟩
      · exact ⟨p, hp, hy, R'', hk, hmem⟩
      · exfalso
        subst hR
        have := hI.key_cache p (List.mem_of_getElem? hp) R'' hk
        rw [hM, hc] at this
        cases this
    · rintro ⟨p, hp, hy, R'', hk, hmem⟩
      exact ⟨p, hp, hy, R'', hk, Or.inl hmem⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A hit on an exposed point (visible through its key). -/
theorem tbl_hit_exposed (d : HState core) (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (hc : d.cache (hIdx core R M) = none) {j : ℕ} {p : HPt gp core} (hp : d.pts[j]? = some p)
    (hk : p.key = some R) (hM : p.M = M) (i : Fin gp.params.B) (I' : Inst gp) :
    tbl { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, p.y)] } =
      (tbl d).hit (R, M, p.y) i I' (.inr j) := by
  refine tbl_hit_of d _ (R, M, p.y) i I' (.inr j) rfl rfl (fun e => rfl) ?_
  rintro (⟨R', M'⟩ | j') y'
  · rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, recOf_inl_iff, recOf_inl_iff]
    dsimp only
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and, or_false]
    constructor
    · rintro ⟨hcc, hmem | ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨hcc, hmem⟩
      · rw [hc] at hcc; cases hcc
    · rintro ⟨hcc, hmem⟩
      exact ⟨hcc, Or.inl hmem⟩
  · rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, recOf_inr_iff, recOf_inr_iff]
    dsimp only
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq]
    constructor
    · rintro ⟨q, hq, hy, R'', hk', hmem | ⟨hR, hM', hy'⟩⟩
      · exact Or.inl ⟨q, hq, hy, R'', hk', hmem⟩
      · subst hR
        exact Or.inr ⟨hI.key_inj j' j q p R'' hq hp hk' hk (hM'.trans hM.symm), hy'⟩
    · rintro (⟨q, hq, hy, R'', hk', hmem⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, hq, hy, R'', hk', Or.inl hmem⟩
      · exact ⟨p, hp, rfl, R, hk, Or.inr ⟨rfl, hM, rfl⟩⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A hit on a hidden point at an unused key (the key becomes known). -/
theorem tbl_hit_hidden (d : HState core) (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (hv : visDig d R M = none) {j : ℕ} {p : HPt gp core} (hp : d.pts[j]? = some p)
    (hk : p.key = none) (hM : p.M = M) (i : Fin gp.params.B) (I' : Inst gp) :
    tbl { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, p.y)], pts := setKey d.pts j R } =
      (tbl d).hit (R, M, p.y) i I' (.inr j) := by
  obtain ⟨hc, hno⟩ := (visDig_eq_none_iff d R M).1 hv
  refine tbl_hit_of d _ (R, M, p.y) i I' (.inr j) rfl rfl ?_ ?_
  · rintro (RM | j')
    · rfl
    · simp only [digOf, setKey]
      by_cases hjj : j = j'
      · subst hjj
        rw [List.getElem?_modify_eq, hp]
        rfl
      · rw [List.getElem?_modify_ne _ _ hjj]
  · rintro (⟨R', M'⟩ | j') y'
    · rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, recOf_inl_iff, recOf_inl_iff]
      dsimp only
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and,
        or_false]
      constructor
      · rintro ⟨hcc, hmem | ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨hcc, hmem⟩
        · rw [hc] at hcc; cases hcc
      · rintro ⟨hcc, hmem⟩
        exact ⟨hcc, Or.inl hmem⟩
    · rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, recOf_inr_iff, recOf_inr_iff]
      dsimp only [setKey]
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq]
      by_cases hjj : j = j'
      · subst hjj
        rw [List.getElem?_modify_eq, hp, Option.map_eq_map, Option.map_some]
        constructor
        · rintro ⟨q, hq, hy, R'', hk', hmem | ⟨hR, -, hy'⟩⟩
          · obtain rfl := Option.some_injective _ hq
            simp only [Option.some.injEq] at hk'
            subst hk'
            have hmem' : (R, M, y') ∈ d.Q := by simpa [hM] using hmem
            exact absurd hmem' (notMem_Q_of_visDig_none d hI hv y')
          · exact Or.inr ⟨rfl, hy'⟩
        · rintro (⟨q, hq, hy, R'', hk', hmem⟩ | ⟨-, rfl⟩)
          · obtain rfl := Option.some_injective _ hq
            rw [hk] at hk'; cases hk'
          · exact ⟨_, rfl, rfl, R, rfl, Or.inr ⟨rfl, hM, rfl⟩⟩
      · rw [List.getElem?_modify_ne _ _ hjj]
        simp only [Ne.symm hjj, false_and, or_false]
        constructor
        · rintro ⟨q, hq, hy, R'', hk', hmem | ⟨hR, hM', -⟩⟩
          · exact ⟨q, hq, hy, R'', hk', hmem⟩
          · exfalso
            subst hR
            exact hno q (List.mem_of_getElem? hq) ⟨hk', hM'⟩
        · rintro ⟨q, hq, hy, R'', hk', hmem⟩
          exact ⟨q, hq, hy, R'', hk', Or.inl hmem⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A fresh hit: a new point with a known key. -/
theorem tbl_hit_fresh (d : HState core) (hI : PInv d) {R : core.Y} {M : HmsgInput core}
    (hv : visDig d R M = none) (y : Dig gp) (i : Fin gp.params.B) (I' : Inst gp) :
    tbl { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, y)], pts := d.pts ++ [(⟨M, y, some R⟩ : HPt gp core)] } =
      ((tbl d).add (.inr d.pts.length) y).hit (R, M, y) i I' (.inr d.pts.length) := by
  obtain ⟨hc, hno⟩ := (visDig_eq_none_iff d R M).1 hv
  refine Table.ext' rfl rfl ?_ ?_
  · rintro (RM | j)
    · rfl
    · show Option.map HPt.y (d.pts ++ [(⟨M, y, some R⟩ : HPt gp core)])[j]? =
        Function.update (digOf d) (.inr d.pts.length) (some y) (.inr j)
      by_cases hj' : j = d.pts.length
      · subst hj'; simp
      · rw [Function.update_of_ne (by simpa using hj')]
        show _ = Option.map HPt.y d.pts[j]?
        by_cases hj : j < d.pts.length
        · rw [List.getElem?_append_left hj]
        · have : d.pts.length < j := by omega
          rw [List.getElem?_append_right (by omega),
            List.getElem?_eq_none (by rw [List.length_singleton]; omega),
            List.getElem?_eq_none (by omega)]
  · rintro (⟨R', M'⟩ | j) y'
    · simp only [tbl_recd, Table.hit_recd, Table.add]
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, recOf_inl_iff, recOf_inl_iff]
      dsimp only
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and,
        or_false]
      constructor
      · rintro ⟨hcc, hmem | ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨hcc, hmem⟩
        · rw [hc] at hcc; cases hcc
      · rintro ⟨hcc, hmem⟩
        exact ⟨hcc, Or.inl hmem⟩
    · simp only [tbl_recd, Table.hit_recd, Table.add]
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, recOf_inr_iff, recOf_inr_iff]
      dsimp only
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq]
      by_cases hj : j < d.pts.length
      · rw [List.getElem?_append_left hj]
        have hne : ¬ j = d.pts.length := by omega
        simp only [hne, false_and, or_false]
        constructor
        · rintro ⟨q, hq, hy, R'', hk', hmem | ⟨hR, hM', -⟩⟩
          · exact ⟨q, hq, hy, R'', hk', hmem⟩
          · exfalso
            subst hR
            exact hno q (List.mem_of_getElem? hq) ⟨hk', hM'⟩
        · rintro ⟨q, hq, hy, R'', hk', hmem⟩
          exact ⟨q, hq, hy, R'', hk', Or.inl hmem⟩
      · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (show d.pts.length ≤ j by omega)]
        simp only [reduceCtorEq, false_and, exists_false, false_or]
        by_cases hj' : j = d.pts.length
        · subst hj'
          rw [Nat.sub_self, List.getElem?_cons_zero]
          constructor
          · rintro ⟨q, hq, hy, R'', hk', hmem | ⟨-, -, hy'⟩⟩
            · obtain rfl := Option.some_injective _ hq
              simp only [Option.some.injEq] at hk'
              subst hk'
              exact absurd hmem (notMem_Q_of_visDig_none d hI hv _)
            · exact ⟨rfl, hy'⟩
          · rintro ⟨-, rfl⟩
            exact ⟨_, rfl, rfl, R, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
        · have : d.pts.length < j := by omega
          rw [List.getElem?_eq_none (by rw [List.length_singleton]; omega)]
          simp [hj']

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- A fresh miss: a new hidden point. -/
theorem tbl_miss_fresh (d : HState core) (M : HmsgInput core) (y : Dig gp) :
    tbl { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] } = (tbl d).add (.inr d.pts.length) y := by
  refine Table.ext' rfl rfl ?_ ?_
  · rintro (RM | j)
    · rfl
    · show Option.map HPt.y (d.pts ++ [(⟨M, y, none⟩ : HPt gp core)])[j]? =
        Function.update (digOf d) (.inr d.pts.length) (some y) (.inr j)
      by_cases hj' : j = d.pts.length
      · subst hj'; simp
      · rw [Function.update_of_ne (by simpa using hj')]
        show _ = Option.map HPt.y d.pts[j]?
        by_cases hj : j < d.pts.length
        · rw [List.getElem?_append_left hj]
        · have : d.pts.length < j := by omega
          rw [List.getElem?_append_right (by omega),
            List.getElem?_eq_none (by rw [List.length_singleton]; omega),
            List.getElem?_eq_none (by omega)]
  · rintro (RM | j) y'
    · rfl
    · simp only [tbl_recd, Table.add]
      rw [Bool.eq_iff_iff, recOf_inr_iff, recOf_inr_iff]
      dsimp only
      rw [List.getElem?_append]
      by_cases hj : j < d.pts.length
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj]
        by_cases hj' : j = d.pts.length
        · subst hj'
          simp
        · have : d.pts.length < j := by omega
          rw [List.getElem?_eq_none (by rw [List.length_singleton]; omega),
            List.getElem?_eq_none (by omega)]

end SphincsG.ITSR.ITSRGRC.Proof.Union
