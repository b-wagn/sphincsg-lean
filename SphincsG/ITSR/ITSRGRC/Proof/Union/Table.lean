import SphincsG.ITSR.ITSRGRC.Proof.Rom.Updates

/-!
# The entry table

The potential of the tighter bound is the potential of `Rom/State.lean` with the *entries* taken
from a table rather than from a cache: an entry is either one of the adversary's hashed pairs
`(R, M)` or an attempt point (by its index in the hidden-key game's list `pts`). The table
records, for each entry, its digest (if the entry exists) and whether a digest of it has been
recorded as a target. Everything else (the prepared list, the transcript, the covering terms)
is as in the real-game potential; the lemmas of `Rom/Updates.lean` are ported here for the
three table updates: adding a fresh entry (`Table.add`), recording a hit (`Table.hit`), and
refilling the prepared list (`Table.setPrep`).

`Rom/State.lean`'s `Fresh3 Q (R, M) y` (the triple is not recorded) becomes `Fresh T e y`
(`T.recd e y = false`), which `Table.hit` updates abstractly; the hidden-key game's instantiation
(`Pot.lean`) shows that its recorded-ness agrees with the transcript.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- An entry: an adversary pair or an attempt point (by index). -/
abbrev Ent (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  (core.Y × HmsgInput core) ⊕ ℕ

/-- The entry table. -/
structure Table (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] where
  /-- The prepared list. -/
  Prep : ITSRGRC.Prepared (Inst gp) gp.params.B
  /-- The transcript. -/
  Q : ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp)
  /-- The digest of an entry. -/
  dig : Ent gp core → Option (Dig gp)
  /-- Whether the entry with this digest has been recorded. -/
  recd : Ent gp core → Dig gp → Bool

variable {core}

namespace Table

/-- The entry's digest `y` is not recorded. -/
def Fresh (T : Table gp core) (e : Ent gp core) (y : Dig gp) : Prop := T.recd e y = false

instance (T : Table gp core) (e : Ent gp core) (y : Dig gp) : Decidable (T.Fresh e y) := by
  unfold Fresh; infer_instance

/-- Add a fresh entry. -/
def add (T : Table gp core) (e : Ent gp core) (y : Dig gp) : Table gp core :=
  { T with dig := Function.update T.dig e (some y) }

/-- Record the target `t` on entry `e₀` and refill slot `i`. -/
def hit (T : Table gp core) (t : ITSRGRC.Target core.Y (HmsgInput core) (Dig gp)) (i : Fin gp.params.B)
    (I' : Inst gp) (e₀ : Ent gp core) : Table gp core :=
  ⟨T.Prep.set i I', T.Q ++ [t], T.dig, fun e y => T.recd e y || decide (e = e₀ ∧ y = t.2.2)⟩

/-- Replace the prepared list. -/
def setPrep (T : Table gp core) (P : ITSRGRC.Prepared (Inst gp) gp.params.B) : Table gp core :=
  { T with Prep := P }

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem add_Prep (T : Table gp core) (e : Ent gp core) (y : Dig gp) : (T.add e y).Prep = T.Prep := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem add_Q (T : Table gp core) (e : Ent gp core) (y : Dig gp) : (T.add e y).Q = T.Q := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem add_recd (T : Table gp core) (e : Ent gp core) (y : Dig gp) : (T.add e y).recd = T.recd := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem add_dig_self (T : Table gp core) (e : Ent gp core) (y : Dig gp) : (T.add e y).dig e = some y := by
  simp [add]
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem add_dig_ne (T : Table gp core) (e : Ent gp core) (y : Dig gp) {e' : Ent gp core} (h : e' ≠ e) :
    (T.add e y).dig e' = T.dig e' := by
  simp [add, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem fresh_add (T : Table gp core) (e : Ent gp core) (y : Dig gp) (c : Ent gp core)
    (y' : Dig gp) : (T.add e y).Fresh c y' ↔ T.Fresh c y' := Iff.rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem fresh_setPrep (T : Table gp core) (P) (c : Ent gp core) (y' : Dig gp) :
    (T.setPrep P).Fresh c y' ↔ T.Fresh c y' := Iff.rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem hit_Prep (T : Table gp core) (t) (i) (I') (e₀) : (T.hit t i I' e₀).Prep = T.Prep.set i I' := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem hit_Q (T : Table gp core) (t) (i) (I') (e₀) : (T.hit t i I' e₀).Q = T.Q ++ [t] := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem hit_dig (T : Table gp core) (t) (i) (I') (e₀) : (T.hit t i I' e₀).dig = T.dig := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem hit_recd (T : Table gp core) (t) (i) (I') (e₀) (e : Ent gp core) (y : Dig gp) :
    (T.hit t i I' e₀).recd e y = (T.recd e y || decide (e = e₀ ∧ y = t.2.2)) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem setPrep_Prep (T : Table gp core) (P) : (T.setPrep P).Prep = P := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem setPrep_Q (T : Table gp core) (P) : (T.setPrep P).Q = T.Q := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem setPrep_dig (T : Table gp core) (P) : (T.setPrep P).dig = T.dig := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem setPrep_recd (T : Table gp core) (P) : (T.setPrep P).recd = T.recd := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem fresh_hit_ne (T : Table gp core) (t) (i) (I') {e₀ e : Ent gp core} (he : e ≠ e₀) (y : Dig gp) :
    (T.hit t i I' e₀).Fresh e y ↔ T.Fresh e y := by
  unfold Fresh
  rw [hit_recd]
  simp [he]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem not_fresh_hit_self (T : Table gp core) (t) (i) (I') (e₀ : Ent gp core) :
    ¬ (T.hit t i I' e₀).Fresh e₀ t.2.2 := by
  unfold Fresh
  rw [hit_recd]
  simp

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem fresh_hit_iff (T : Table gp core) (t) (i) (I') (e₀ e : Ent gp core) (y : Dig gp) :
    (T.hit t i I' e₀).Fresh e y ↔ T.Fresh e y ∧ ¬ (e = e₀ ∧ y = t.2.2) := by
  unfold Fresh
  rw [hit_recd]
  simp

end Table

/-! ### Entries, candidates, selected leaves -/

/-- The leaves in tree `j` of the digests of the entries in `S`. -/
def leavesOfT (T : Table gp core) (S : Finset (Ent gp core)) (j : Fin gp.params.toParams.k) :
    Finset (LeafIdx gp) :=
  S.biUnion fun e => ((T.dig e).map fun y => leafAt y j).toFinset

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem leavesOfT_empty (T : Table gp core) (j : Fin gp.params.toParams.k) :
    leavesOfT T ∅ j = ∅ := rfl

/-- A candidate on instance `I`: an entry whose digest has instance `I` and is not recorded. -/
def CandT (T : Table gp core) (I : Inst gp) (e : Ent gp core) : Prop :=
  ∃ y, T.dig e = some y ∧ T.Fresh e y ∧ instOf y = I

instance (T : Table gp core) (I : Inst gp) (e : Ent gp core) : Decidable (CandT T I e) := by
  unfold CandT; infer_instance

/-- The indicator that every entry of `S` is a candidate on `I`. -/
noncomputable def cindT (T : Table gp core) (I : Inst gp) (S : Finset (Ent gp core)) : ℝ≥0∞ :=
  if ∀ c ∈ S, CandT T I c then 1 else 0

/-- The leaves of tree `j` on instance `I` that are revealed or selected by the entries in `S`. -/
def selTT (T : Table gp core) (I : Inst gp) (S : Finset (Ent gp core)) (j : Fin gp.params.toParams.k) :
    Finset (LeafIdx gp) :=
  revealed core T.Q I j ∪ leavesOfT T S j

/-- Whether digest `y`'s leaf in tree `j` is revealed on its instance or selected by `S`. -/
noncomputable def σST (T : Table gp core) (S : Finset (Ent gp core)) (y : Dig gp)
    (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  if leafAt y j ∈ selTT T (instOf y) S j then 1 else 0

/-- The fraction of tree `j` on instance `I` revealed or selected by `S`. -/
noncomputable def σIST (T : Table gp core) (I : Inst gp) (S : Finset (Ent gp core))
    (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  ((selTT T I S j).card : ℝ≥0∞) * pLeaf gp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
lemma σST_le_one (T : Table gp core) (S : Finset (Ent gp core)) (y : Dig gp)
    (j : Fin gp.params.toParams.k) : σST T S y j ≤ 1 := by
  unfold σST; split_ifs <;> simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
lemma σIST_le_one (T : Table gp core) (I : Inst gp) (S : Finset (Ent gp core))
    (j : Fin gp.params.toParams.k) : σIST T I S j ≤ 1 :=
  card_mul_pLeaf_le_one _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A covered digest has every leaf revealed. -/
theorem σST_eq_one_of_covered (T : Table gp core) (S : Finset (Ent gp core)) (y : Dig gp)
    (h : ITSRGRC.Covered (hmsgProblem core) T.Q y) (j : Fin gp.params.toParams.k) :
    σST T S y j = 1 := by
  unfold σST selTT
  rw [ite_eq_left]
  refine Finset.mem_union_left _ ?_
  obtain ⟨t, ht, hinst, hl⟩ := h (j, forsIdx gp.params.toParams
      (splitDigest gp.params.toParams y).md.toList j.val)
    (by simp [hmsgProblem_leaves, digestLeaves])
  simp only [hmsgProblem_leaves, digestLeaves, List.mem_map, List.mem_finRange,
    true_and, Prod.mk.injEq] at hl
  obtain ⟨j', rfl, hj'⟩ := hl
  unfold revealed
  rw [List.mem_toFinset, List.mem_map]
  refine ⟨t, List.mem_filter.2 ⟨ht, by simpa [hmsgProblem_inst] using hinst⟩, ?_⟩
  simp only [leafAt, Fin.ext_iff]
  exact hj'

/-! ### The candidate and instance terms -/

/-- The subset weight of candidate `e`. -/
noncomputable def gCT (T : Table gp core) (w : ℝ≥0∞) (n F : ℕ) (e : Ent gp core)
    (S : Finset (Ent gp core)) : ℝ≥0∞ :=
  match T.dig e with
  | some y =>
      if T.Fresh e y then
        cindT T (instOf y) S *
          Fterm (pLeaf gp) (qInst gp) (σST T S y) (uCount T.Prep (instOf y)) n (xw gp w) F
      else 0
  | none => 0

/-- The subset weight of a fresh digest of instance `I`. -/
noncomputable def gIT (T : Table gp core) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (Ent gp core)) : ℝ≥0∞ :=
  cindT T I S * Fterm (pLeaf gp) (qInst gp) (σIST T I S) (uCount T.Prep I) n (xw gp w) F

/-- **The term of a candidate** `e` among the entries `E`. -/
noncomputable def candTT (T : Table gp core) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ)
    (e : Ent gp core) : ℝ≥0∞ :=
  powSum w (E.erase e) (gCT T w n F e)

/-- **The term of a fresh digest of instance `I`.** -/
noncomputable def instAT (T : Table gp core) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ)
    (I : Inst gp) : ℝ≥0∞ :=
  powSum w E (gIT T w n F I)

/-- The price of one fresh digest: the instance term averaged over a uniform instance. -/
noncomputable def avgAT (T : Table gp core) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) : ℝ≥0∞ :=
  qInst gp * ∑ I, instAT T E w n F I

/-! ### Congruence -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem leavesOfT_congr {T T' : Table gp core} (S : Finset (Ent gp core))
    (h : ∀ e ∈ S, T'.dig e = T.dig e) (j : Fin gp.params.toParams.k) :
    leavesOfT T' S j = leavesOfT T S j := by
  unfold leavesOfT
  exact Finset.biUnion_congr rfl fun e he => by rw [h e he]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem leavesOfT_insert (T : Table gp core) {e : Ent gp core} {y : Dig gp} (hc : T.dig e = some y)
    (S : Finset (Ent gp core)) (j : Fin gp.params.toParams.k) :
    leavesOfT T (insert e S) j = insert (leafAt y j) (leavesOfT T S j) := by
  unfold leavesOfT
  rw [Finset.biUnion_insert, hc, Option.map_some, Option.toFinset_some, Finset.insert_eq]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selTT_congr {T T' : Table gp core} (I : Inst gp) (S : Finset (Ent gp core))
    (hQ : T'.Q = T.Q) (hc : ∀ e ∈ S, T'.dig e = T.dig e) (j : Fin gp.params.toParams.k) :
    selTT T' I S j = selTT T I S j := by
  unfold selTT
  rw [hQ, leavesOfT_congr S hc]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem selTT_insert (T : Table gp core) (I : Inst gp) {e : Ent gp core} {y : Dig gp}
    (hc : T.dig e = some y) (S : Finset (Ent gp core)) (j : Fin gp.params.toParams.k) :
    selTT T I (insert e S) j = insert (leafAt y j) (selTT T I S j) := by
  unfold selTT
  rw [leavesOfT_insert T hc, Finset.union_insert]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Recording a target with digest `y₀`: on its instance the selected sets gain its leaves. -/
theorem selTT_hit (T : Table gp core) (t) (i) (I') (e₀) (I : Inst gp) (S : Finset (Ent gp core))
    (j : Fin gp.params.toParams.k) :
    selTT (T.hit t i I' e₀) I S j =
      if instOf t.2.2 = I then insert (leafAt t.2.2 j) (selTT T I S j) else selTT T I S j := by
  unfold selTT leavesOfT
  show revealed core (T.Q ++ [t]) I j ∪ _ = _
  rw [revealed_append]
  split_ifs <;> simp [Finset.insert_union]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Re-recording a recorded target changes nothing in the selected sets. -/
theorem selTT_hit_of_mem (T : Table gp core) {t} (ht : t ∈ T.Q) (i) (I') (e₀) (I : Inst gp)
    (S : Finset (Ent gp core)) (j : Fin gp.params.toParams.k) :
    selTT (T.hit t i I' e₀) I S j = selTT T I S j := by
  rw [selTT_hit]
  split_ifs with hI
  · subst hI
    exact Finset.insert_eq_of_mem (Finset.mem_union_left _
      (leafAt_mem_revealed_of_mem core T.Q t.1 t.2.1 t.2.2 ht j))
  · rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem selTT_setPrep (T : Table gp core) (P) (I : Inst gp) (S : Finset (Ent gp core))
    (j : Fin gp.params.toParams.k) : selTT (T.setPrep P) I S j = selTT T I S j := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem σST_setPrep (T : Table gp core) (P) (S : Finset (Ent gp core)) (y : Dig gp) :
    σST (T.setPrep P) S y = σST T S y := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem σIST_setPrep (T : Table gp core) (P) (I : Inst gp) (S : Finset (Ent gp core)) :
    σIST (T.setPrep P) I S = σIST T I S := rfl

/-! ### Candidates -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_congr {T T' : Table gp core} (I : Inst gp) (e : Ent gp core)
    (hr : ∀ y, T'.Fresh e y ↔ T.Fresh e y) (hc : T'.dig e = T.dig e) :
    CandT T' I e ↔ CandT T I e := by
  unfold CandT
  rw [hc]
  exact exists_congr fun y => and_congr_right fun _ => and_congr_left fun _ => hr y

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem not_candT_of_none (T : Table gp core) (I : Inst gp) (e : Ent gp core) (h : T.dig e = none) :
    ¬ CandT T I e := by
  rintro ⟨y, hy, -⟩
  rw [h] at hy
  cases hy

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_add_ne (T : Table gp core) (e : Ent gp core) (y : Dig gp) (I : Inst gp)
    {e' : Ent gp core} (hne : e' ≠ e) : CandT (T.add e y) I e' ↔ CandT T I e' :=
  candT_congr I e' (fun _ => Iff.rfl) (Table.add_dig_ne T e y hne)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_add_self (T : Table gp core) (e : Ent gp core) (y : Dig gp) (I : Inst gp) :
    CandT (T.add e y) I e ↔ T.Fresh e y ∧ instOf y = I := by
  unfold CandT
  simp [Table.add_dig_self, Table.Fresh]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Recording a target: the other entries' candidacy is unchanged. -/
theorem candT_hit_ne (T : Table gp core) (t) (i) (I') (e₀) (I : Inst gp) {e : Ent gp core}
    (hne : e ≠ e₀) : CandT (T.hit t i I' e₀) I e ↔ CandT T I e :=
  candT_congr I e (fun y => Table.fresh_hit_ne T t i I' hne y) rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Recording a target: the recorded entry with the recorded digest is no candidate. -/
theorem not_candT_hit_self (T : Table gp core) (t) (i) (I') (e₀ : Ent gp core)
    (hc : T.dig e₀ = some t.2.2) (I : Inst gp) : ¬ CandT (T.hit t i I' e₀) I e₀ := by
  rintro ⟨y, hy, hfr, -⟩
  simp only [Table.hit_dig] at hy
  rw [hc] at hy
  obtain rfl := Option.some_injective _ hy
  exact Table.not_fresh_hit_self T t i I' e₀ hfr

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_setPrep (T : Table gp core) (P) (I : Inst gp) (e : Ent gp core) :
    CandT (T.setPrep P) I e ↔ CandT T I e := Iff.rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candT_inst_unique (T : Table gp core) {I I' : Inst gp} {e : Ent gp core}
    (h : CandT T I e) (h' : CandT T I' e) : I = I' := by
  obtain ⟨y, hy, -, rfl⟩ := h
  obtain ⟨y', hy', -, rfl⟩ := h'
  rw [hy] at hy'
  rw [Option.some_injective _ hy']

/-! ### The candidate indicator -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem cindT_setPrep (T : Table gp core) (P) (I : Inst gp) (S : Finset (Ent gp core)) :
    cindT (T.setPrep P) I S = cindT T I S := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cindT_le_one (T : Table gp core) (I : Inst gp) (S : Finset (Ent gp core)) : cindT T I S ≤ 1 := by
  unfold cindT; split_ifs <;> simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem cindT_empty (T : Table gp core) (I : Inst gp) : cindT T I ∅ = 1 := by
  simp [cindT]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cindT_congr {T T' : Table gp core} (I : Inst gp) (S : Finset (Ent gp core))
    (h : ∀ c ∈ S, CandT T' I c ↔ CandT T I c) : cindT T' I S = cindT T I S := by
  unfold cindT
  congr 1
  apply propext
  exact ⟨fun hS c hc => (h c hc).1 (hS c hc), fun hS c hc => (h c hc).2 (hS c hc)⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cindT_insert (T : Table gp core) (I : Inst gp) (a : Ent gp core) (S : Finset (Ent gp core)) :
    cindT T I (insert a S) = (if CandT T I a then 1 else 0) * cindT T I S := by
  unfold cindT
  by_cases ha : CandT T I a
  · simp only [ha, ite_true, one_mul]
    congr 1
    apply propext
    simp [ha]
  · simp [ha]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cindT_eq_zero_of_mem (T : Table gp core) (I : Inst gp) {a : Ent gp core} {S : Finset (Ent gp core)}
    (ha : a ∈ S) (h : ¬ CandT T I a) : cindT T I S = 0 := by
  unfold cindT
  rw [ite_eq_right]
  exact fun hS => h (hS a ha)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cindT_mono {T : Table gp core} {I : Inst gp} {S S' : Finset (Ent gp core)} (h : S ⊆ S') :
    cindT T I S' ≤ cindT T I S := by
  unfold cindT
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun c hc => h1 c (h hc)) h2
  · exact zero_le
  · exact le_rfl

/-! ### The terms under state changes -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gCT_congr {T T' : Table gp core} (hP : T'.Prep = T.Prep) (hQ : T'.Q = T.Q)
    (hc : ∀ e, T'.dig e = T.dig e) (hr : ∀ e y, T'.Fresh e y ↔ T.Fresh e y) (w : ℝ≥0∞) (n F : ℕ)
    (e : Ent gp core) (S : Finset (Ent gp core)) :
    gCT T' w n F e S = gCT T w n F e S := by
  unfold gCT
  rw [hc e, hP]
  split
  · rw [if_congr (hr e _) rfl rfl]
    split_ifs
    · rw [cindT_congr _ S fun c _ => candT_congr _ c (hr c) (hc c)]
      congr 2
      funext j
      unfold σST
      rw [selTT_congr _ S hQ fun c _ => hc c]
    · rfl
  · rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gIT_congr {T T' : Table gp core} (hP : T'.Prep = T.Prep) (hQ : T'.Q = T.Q)
    (hc : ∀ e, T'.dig e = T.dig e) (hr : ∀ e y, T'.Fresh e y ↔ T.Fresh e y) (w : ℝ≥0∞) (n F : ℕ)
    (I : Inst gp) (S : Finset (Ent gp core)) :
    gIT T' w n F I S = gIT T w n F I S := by
  unfold gIT
  rw [hP, cindT_congr _ S fun c _ => candT_congr _ c (hr c) (hc c)]
  congr 2
  funext j
  unfold σIST
  rw [selTT_congr _ S hQ fun c _ => hc c]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candTT_congr {T T' : Table gp core} (hP : T'.Prep = T.Prep) (hQ : T'.Q = T.Q)
    (hc : ∀ e, T'.dig e = T.dig e) (hr : ∀ e y, T'.Fresh e y ↔ T.Fresh e y)
    (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) (e : Ent gp core) :
    candTT T' E w n F e = candTT T E w n F e :=
  powSum_congr fun S _ => gCT_congr hP hQ hc hr w n F e S

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem instAT_congr {T T' : Table gp core} (hP : T'.Prep = T.Prep) (hQ : T'.Q = T.Q)
    (hc : ∀ e, T'.dig e = T.dig e) (hr : ∀ e y, T'.Fresh e y ↔ T.Fresh e y)
    (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp) :
    instAT T' E w n F I = instAT T E w n F I :=
  powSum_congr fun S _ => gIT_congr hP hQ hc hr w n F I S

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem avgAT_congr {T T' : Table gp core} (hP : T'.Prep = T.Prep) (hQ : T'.Q = T.Q)
    (hc : ∀ e, T'.dig e = T.dig e) (hr : ∀ e y, T'.Fresh e y ↔ T.Fresh e y)
    (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ) :
    avgAT T' E w n F = avgAT T E w n F := by
  unfold avgAT
  rw [Finset.sum_congr rfl fun I _ => instAT_congr hP hQ hc hr E w n F I]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gCT_of_none (T : Table gp core) (w : ℝ≥0∞) (n F : ℕ) (e : Ent gp core) (h : T.dig e = none)
    (S : Finset (Ent gp core)) : gCT T w n F e S = 0 := by
  unfold gCT; rw [h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gCT_of_some (T : Table gp core) (w : ℝ≥0∞) (n F : ℕ) (e : Ent gp core) {y : Dig gp}
    (h : T.dig e = some y) (S : Finset (Ent gp core)) :
    gCT T w n F e S =
      if T.Fresh e y then
        cindT T (instOf y) S *
          Fterm (pLeaf gp) (qInst gp) (σST T S y) (uCount T.Prep (instOf y)) n (xw gp w) F
      else 0 := by
  unfold gCT; rw [h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candTT_of_none (T : Table gp core) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ)
    (e : Ent gp core) (h : T.dig e = none) : candTT T E w n F e = 0 := by
  unfold candTT
  rw [powSum_congr fun S _ => gCT_of_none T w n F e h S, powSum_zero_fun]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The weights of the table with a refilled prepared list. -/
theorem gCT_setPrep (T : Table gp core) (P) (w : ℝ≥0∞) (n F : ℕ) (e : Ent gp core)
    (S : Finset (Ent gp core)) :
    gCT (T.setPrep P) w n F e S =
      match T.dig e with
      | some y =>
          if T.Fresh e y then
            cindT T (instOf y) S *
              Fterm (pLeaf gp) (qInst gp) (σST T S y) (uCount P (instOf y)) n (xw gp w) F
          else 0
      | none => 0 := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gIT_setPrep (T : Table gp core) (P) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (Ent gp core)) :
    gIT (T.setPrep P) w n F I S =
      cindT T I S * Fterm (pLeaf gp) (qInst gp) (σIST T I S) (uCount P I) n (xw gp w) F := rfl

/-! ### Monotonicity -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gCT_mono (T : Table gp core) {w w' : ℝ≥0∞} (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ}
    (hF : F ≤ F') (e : Ent gp core) (S : Finset (Ent gp core)) :
    gCT T w n F e S ≤ gCT T w' n' F' e S := by
  unfold gCT
  split
  · split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      exact ((Fterm_mono_n qInst_le_one _ _ hn _ _).trans (Fterm_mono_F _ _ _ _ hF)).trans
        (Fterm_mono_x _ _ _ (mul_le_mul_of_nonneg_left hw zero_le) _)
    · exact le_rfl
  · exact le_rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem gIT_mono (T : Table gp core) {w w' : ℝ≥0∞} (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ}
    (hF : F ≤ F') (I : Inst gp) (S : Finset (Ent gp core)) :
    gIT T w n F I S ≤ gIT T w' n' F' I S := by
  unfold gIT
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact ((Fterm_mono_n qInst_le_one _ _ hn _ _).trans (Fterm_mono_F _ _ _ _ hF)).trans
    (Fterm_mono_x _ _ _ (mul_le_mul_of_nonneg_left hw zero_le) _)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candTT_mono (T : Table gp core) (E : Finset (Ent gp core)) {w w' : ℝ≥0∞} (hw : w ≤ w')
    {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') (e : Ent gp core) :
    candTT T E w n F e ≤ candTT T E w' n' F' e :=
  (powSum_mono_g fun S _ => gCT_mono T hw hn hF e S).trans (powSum_mono_w hw _ _)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem instAT_mono (T : Table gp core) (E : Finset (Ent gp core)) {w w' : ℝ≥0∞} (hw : w ≤ w')
    {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') (I : Inst gp) :
    instAT T E w n F I ≤ instAT T E w' n' F' I :=
  (powSum_mono_g fun S _ => gIT_mono T hw hn hF I S).trans (powSum_mono_w hw _ _)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem avgAT_mono (T : Table gp core) (E : Finset (Ent gp core)) {w w' : ℝ≥0∞} (hw : w ≤ w')
    {n n' : ℕ} (hn : n ≤ n') {F F' : ℕ} (hF : F ≤ F') :
    avgAT T E w n F ≤ avgAT T E w' n' F' := by
  unfold avgAT
  gcongr with I
  exact instAT_mono T E hw hn hF I

/-! ### Winning entries -/

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- A present, fresh, covered candidate has term at least `1`. -/
theorem one_le_candTT (T : Table gp core) (E : Finset (Ent gp core)) (w : ℝ≥0∞) (n F : ℕ)
    (e : Ent gp core) (y : Dig gp) (hc : T.dig e = some y) (hfresh : T.Fresh e y)
    (hcov : ITSRGRC.Covered (hmsgProblem core) T.Q y) :
    1 ≤ candTT T E w n F e := by
  unfold candTT
  refine le_trans ?_ (le_powSum w _ _)
  rw [gCT_of_some T w n F e hc, ite_eq_left hfresh, cindT_empty, one_mul]
  refine le_trans (le_of_eq ?_) (term_le_Fterm _ _ _ _ _)
  exact (term_of_all_one qInst_le_one (σST_eq_one_of_covered T ∅ y hcov) _ _).symm

end SphincsG.ITSR.ITSRGRC.Proof.Union
