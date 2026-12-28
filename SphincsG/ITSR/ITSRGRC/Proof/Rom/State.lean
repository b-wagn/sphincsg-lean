import SphincsG.ITSR.ITSRGRC.Proof.Rom.Game
import SphincsG.ITSR.ITSRGRC.Proof.Rom.Terms
import SphincsG.ITSR.ITSRGRC.Proof.Rom.Subsets

/-!
# Bookkeeping on the flagged state, and the potential

Quantities read off a flagged state `s` (prepared list `Prep`, transcript `Q`, cache `c`):

* `uCount Prep I`: the multiplicity of instance `I` in the prepared list (its *present
  presences*);
* `revealed Q I j`: the leaves of tree `j` revealed by the recorded targets on instance `I`;
* `hmsgSet c`: the cached `H_msg` pairs `(R, M)` (the *entries*); `leavesOf c S j`: the leaves in
  tree `j` of the cached digests of the pairs in `S`;
* `Cand s I c`: the pair `c` is an entry whose cached digest `y` has instance `I` and whose
  triple `(c, y)` is not recorded (a *candidate* on `I`);
* `σS s S y j`: whether the leaf of digest `y` in tree `j` is revealed on its instance *or*
  selected by a pair in `S`; `σIS s I S j`: the fraction of tree `j` on `I` revealed or selected
  by `S`.

## The potential

Fix a *landing weight* `w` (the probability that a given entry is turned into a target by a
grinding attempt whose randomizer lands on it: at most `(remaining attempts) / |Y|`), the number
`n` of future presence draws and the number `F` of future candidates (`H_msg` digests still to be
drawn). The term of a candidate `c` with digest `y` on instance `I` is

  `candT s E w n F c = Σ_{S ⊆ other candidates on I} w^|S| · Fterm (σS s S y) (uCount Prep I) n (q w) F`,

the union-bound-style expectation of its idealized covering probability when every other
candidate on `I` is revealed independently with probability `w` (`powSum`), and every future
candidate lands on `I` and is revealed with probability `q w` (`Fterm`). `instA s E w n F I` is
the same for a fresh digest of instance `I` (`σIS` in place of `σS`), and `avgA` averages it over
a uniform instance. The potential at budget `b` is

  `Σ_{c ∈ E} candT c + F · avgA + bT (seeds + bG + bT) / |𝒲|`

with `E` the entries, `w = L bT / |Y|`, `n = B bR + bT`, `F = bH + L bT`; it is `1` on flagged
states and on states with infinitely many entries. `Φin` is its variant inside a `Target` query
with `fuel` attempts left (`w = (fuel + L bT) / |Y|`, `F = bH + fuel + L bT`, `n + 1` draws).

There is no landing flag: a landing on an entry `c'` is paid by the `S ∋ c'` summands of the
candidates on its instance (`powSum_add_le`), and the Pascal recursion `Fterm_succ` pays for the
coincidences a fresh candidate may later cause.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof



variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-! ### Leaves, instances, probabilities -/

/-- The leaf index space of one FORS tree. -/
abbrev LeafIdx (gp : ValidatedParams) := Fin (2 ^ gp.params.toParams.a)

/-- The leaf selected by digest `y` in tree `j`. -/
def leafAt (y : Dig gp) (j : Fin gp.params.toParams.k) : LeafIdx gp :=
  ⟨forsIdx gp.params.toParams (splitDigest gp.params.toParams y).md.toList j.val,
    forsIdx_lt _ _ _⟩

/-- The leaf vector of a digest. -/
def leafVec (y : Dig gp) : Fin gp.params.toParams.k → LeafIdx gp := fun j => leafAt y j

/-- `2^{-a}`: the probability of one leaf. -/
noncomputable abbrev pLeaf (gp : ValidatedParams) : ℝ≥0∞ :=
  (Fintype.card (LeafIdx gp) : ℝ≥0∞)⁻¹

/-- `2^{-h}`: the probability of one instance. -/
noncomputable abbrev qInst (gp : ValidatedParams) : ℝ≥0∞ :=
  (Fintype.card (Inst gp) : ℝ≥0∞)⁻¹

omit [SampleableType (Bytes gp.params.m)] in
lemma pLeaf_le_one : pLeaf gp ≤ 1 :=
  ENNReal.inv_le_one.2 (by exact_mod_cast Fintype.card_pos)

omit [SampleableType (Bytes gp.params.m)] in
lemma qInst_le_one : qInst gp ≤ 1 :=
  ENNReal.inv_le_one.2 (by exact_mod_cast Fintype.card_pos)

/-- The size of the randomizer space. -/
noncomputable abbrev cardY (core : CorePrimitives gp.params.toParams) [GrindSeed core] : ℝ≥0∞ :=
  (Nat.card core.Y : ℝ≥0∞)

/-- The size of the grind-seed space. -/
noncomputable abbrev cardW (core : CorePrimitives gp.params.toParams) [GrindSeed core] : ℝ≥0∞ :=
  (Nat.card core.W : ℝ≥0∞)

/-! ### Multiplicities -/

/-- The multiplicity of instance `I` in the prepared list. -/
def uCount (Prep : ITSRGRC.Prepared (Inst gp) gp.params.B) (I : Inst gp) : ℕ :=
  ∑ i : Fin gp.params.B, if Prep[i] = I then 1 else 0

omit [SampleableType (Bytes gp.params.m)] in
/-- Refilling slot `i`: the multiplicities move one unit from the old to the new instance. -/
theorem uCount_set (Prep : ITSRGRC.Prepared (Inst gp) gp.params.B) (i : Fin gp.params.B)
    (I' J : Inst gp) :
    uCount (Prep.set i I') J + (if Prep[i] = J then 1 else 0) =
      uCount Prep J + (if I' = J then 1 else 0) := by
  unfold uCount
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun i' => if Prep[i'] = J then 1 else 0) (Finset.mem_univ i)]
  have h : ∀ i' ∈ Finset.univ.erase i,
      (if (Prep.set i I')[i'] = J then 1 else 0) = if Prep[i'] = J then 1 else 0 := by
    intro i' hi'
    have hne : (i : ℕ) ≠ i' := fun h => Finset.ne_of_mem_erase hi' (Fin.ext h.symm)
    simp [Fin.getElem_fin,hne]
  rw [Finset.sum_congr rfl h]
  simp only [Fin.getElem_fin, Vector.getElem_set_self]
  ring

omit [SampleableType (Bytes gp.params.m)] in
/-- Slot `i` holds `J`: there is a presence of `J`. -/
theorem one_le_uCount (Prep : ITSRGRC.Prepared (Inst gp) gp.params.B) (i : Fin gp.params.B) :
    1 ≤ uCount Prep Prep[i] := by
  unfold uCount
  calc (1 : ℕ) = if Prep[i] = Prep[i] then 1 else 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun i' => if Prep[i'] = Prep[i] then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-! ### Revealed leaves -/

/-- The leaves of tree `j` revealed on instance `I` by the recorded targets. -/
def revealed (Q : ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp)) (I : Inst gp)
    (j : Fin gp.params.toParams.k) : Finset (LeafIdx gp) :=
  ((Q.filter fun t => decide (instOf t.2.2 = I)).map fun t => leafAt t.2.2 j).toFinset

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem revealed_append (Q : ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp))
    (t : ITSRGRC.Target core.Y (HmsgInput core) (Dig gp)) (I : Inst gp)
    (j : Fin gp.params.toParams.k) :
    revealed core (Q ++ [t]) I j =
      if instOf t.2.2 = I then insert (leafAt t.2.2 j) (revealed core Q I j)
      else revealed core Q I j := by
  unfold revealed
  rw [List.filter_append, List.map_append, List.toFinset_append]
  by_cases h : instOf t.2.2 = I
  · rw [ite_eq_left h, List.filter_cons_of_pos (by simpa using h)]
    simp only [List.filter_nil, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil]
    rw [Finset.union_comm, Finset.insert_union, Finset.empty_union]
  · rw [ite_eq_right h, List.filter_cons_of_neg (by simpa using h)]
    simp

/-! ### Entries, candidates, selected leaves -/

/-- The cached `H_msg` pairs. -/
def hmsgSet (c : Cache core) : Set (core.Y × HmsgInput core) :=
  {RM | (c (hIdx core RM.1 RM.2)).isSome}

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem mem_hmsgSet (c : Cache core) (RM : core.Y × HmsgInput core) :
    RM ∈ hmsgSet core c ↔ (c (hIdx core RM.1 RM.2)).isSome := Iff.rfl

/-- The leaves in tree `j` of the cached digests of the pairs in `S`. -/
def leavesOf (c : Cache core) (S : Finset (core.Y × HmsgInput core)) (j : Fin gp.params.toParams.k) :
    Finset (LeafIdx gp) :=
  S.biUnion fun RM => ((c (hIdx core RM.1 RM.2)).map fun y => leafAt y j).toFinset

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
@[simp] theorem leavesOf_empty (c : Cache core) (j : Fin gp.params.toParams.k) :
    leavesOf core c ∅ j = ∅ := rfl

/-- The pair `RM` with digest `y` is not recorded. -/
def Fresh3 (Q : ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp)) (RM : core.Y × HmsgInput core)
    (y : Dig gp) : Prop :=
  (RM.1, RM.2, y) ∉ Q

instance (Q : ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp)) (RM : core.Y × HmsgInput core)
    (y : Dig gp) : Decidable (Fresh3 core Q RM y) := by
  unfold Fresh3; infer_instance

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem fresh3_append (Q : ITSRGRC.Transcript core.Y (HmsgInput core) (Dig gp))
    (t : ITSRGRC.Target core.Y (HmsgInput core) (Dig gp)) (RM : core.Y × HmsgInput core) (y : Dig gp) :
    Fresh3 core (Q ++ [t]) RM y ↔ Fresh3 core Q RM y ∧ t ≠ (RM.1, RM.2, y) := by
  unfold Fresh3
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact and_congr_right fun _ => ⟨fun h => fun h' => h h'.symm, fun h => fun h' => h h'.symm⟩

/-- A candidate on instance `I`: an entry whose cached digest has instance `I` and whose triple
is not recorded. -/
def Cand (s : FState core) (I : Inst gp) (RM : core.Y × HmsgInput core) : Prop :=
  ∃ y, s.cache (hIdx core RM.1 RM.2) = some y ∧ Fresh3 core s.Q RM y ∧ instOf y = I

instance (s : FState core) (I : Inst gp) (RM : core.Y × HmsgInput core) :
    Decidable (Cand core s I RM) := by
  unfold Cand; infer_instance

/-- The indicator that every pair of `S` is a candidate on `I`. -/
noncomputable def cind (s : FState core) (I : Inst gp) (S : Finset (core.Y × HmsgInput core)) :
    ℝ≥0∞ :=
  if ∀ c ∈ S, Cand core s I c then 1 else 0

/-- The leaves of tree `j` on instance `I` that are revealed or selected by the pairs in `S`. -/
def selT (s : FState core) (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (j : Fin gp.params.toParams.k) : Finset (LeafIdx gp) :=
  revealed core s.Q I j ∪ leavesOf core s.cache S j

/-- Whether digest `y`'s leaf in tree `j` is revealed on its instance or selected by `S`. -/
noncomputable def σS (s : FState core) (S : Finset (core.Y × HmsgInput core)) (y : Dig gp)
    (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  if leafAt y j ∈ selT core s (instOf y) S j then 1 else 0

/-- The fraction of tree `j` on instance `I` revealed or selected by `S`. -/
noncomputable def σIS (s : FState core) (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (j : Fin gp.params.toParams.k) : ℝ≥0∞ :=
  ((selT core s I S j).card : ℝ≥0∞) * pLeaf gp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
lemma σS_le_one (s : FState core) (S : Finset (core.Y × HmsgInput core)) (y : Dig gp)
    (j : Fin gp.params.toParams.k) : σS core s S y j ≤ 1 := by
  unfold σS; split_ifs <;> simp

omit [SampleableType (Bytes gp.params.m)] in
lemma card_mul_pLeaf_le_one (T : Finset (LeafIdx gp)) : (T.card : ℝ≥0∞) * pLeaf gp ≤ 1 := by
  unfold pLeaf
  calc (T.card : ℝ≥0∞) * (Fintype.card (LeafIdx gp) : ℝ≥0∞)⁻¹
      ≤ (Fintype.card (LeafIdx gp) : ℝ≥0∞) * (Fintype.card (LeafIdx gp) : ℝ≥0∞)⁻¹ := by
        gcongr; exact_mod_cast Finset.card_le_univ _
    _ = 1 := ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (natCast_ne_top _)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
lemma σIS_le_one (s : FState core) (I : Inst gp) (S : Finset (core.Y × HmsgInput core))
    (j : Fin gp.params.toParams.k) : σIS core s I S j ≤ 1 :=
  card_mul_pLeaf_le_one _

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A covered candidate has every leaf revealed. -/
theorem σS_eq_one_of_covered (s : FState core) (S : Finset (core.Y × HmsgInput core)) (y : Dig gp)
    (h : ITSRGRC.Covered (hmsgProblem core) s.Q y) (j : Fin gp.params.toParams.k) :
    σS core s S y j = 1 := by
  unfold σS selT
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

/-- The landing-weighted future-candidate factor `q w`. -/
noncomputable abbrev xw (gp : ValidatedParams) (w : ℝ≥0∞) : ℝ≥0∞ := qInst gp * w

/-- The subset weight of candidate `RM`: its covering term if the pairs of `S` (candidates on its
instance) were revealed. Zero if `RM` is not cached or its triple is recorded. -/
noncomputable def gC (s : FState core) (w : ℝ≥0∞) (n F : ℕ) (RM : core.Y × HmsgInput core)
    (S : Finset (core.Y × HmsgInput core)) : ℝ≥0∞ :=
  match s.cache (hIdx core RM.1 RM.2) with
  | some y =>
      if Fresh3 core s.Q RM y then
        cind core s (instOf y) S *
          Fterm (pLeaf gp) (qInst gp) (σS core s S y) (uCount s.Prep (instOf y)) n (xw gp w) F
      else 0
  | none => 0

/-- The subset weight of a fresh digest of instance `I`. -/
noncomputable def gI (s : FState core) (w : ℝ≥0∞) (n F : ℕ) (I : Inst gp)
    (S : Finset (core.Y × HmsgInput core)) : ℝ≥0∞ :=
  cind core s I S * Fterm (pLeaf gp) (qInst gp) (σIS core s I S) (uCount s.Prep I) n (xw gp w) F

/-- **The term of a candidate** `RM` among the entries `E`, with landing weight `w`, `n` future
presence draws and `F` future candidates. -/
noncomputable def candT (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) (RM : core.Y × HmsgInput core) : ℝ≥0∞ :=
  powSum w (E.erase RM) (gC core s w n F RM)

/-- The sum of the candidate terms over the entries. -/
noncomputable def candSumT (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) : ℝ≥0∞ :=
  ∑ RM ∈ E, candT core s E w n F RM

/-- **The term of a fresh digest of instance `I`.** -/
noncomputable def instA (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) (I : Inst gp) : ℝ≥0∞ :=
  powSum w E (gI core s w n F I)

/-- The price of one fresh `H_msg` digest: the instance term averaged over a uniform instance. -/
noncomputable def avgA (s : FState core) (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞)
    (n F : ℕ) : ℝ≥0∞ :=
  qInst gp * ∑ I, instA core s E w n F I

/-! ### Seeds -/

/-- A grind seed with a cached value at some counter below `L`. -/
def KnownSeed (c : Cache core) (W : core.W) : Prop :=
  ∃ ctr < gp.params.L, (c (gIdx core W ctr)).isSome

instance (c : Cache core) (W : core.W) : Decidable (KnownSeed core c W) := by
  unfold KnownSeed; infer_instance

/-- The number of known seeds. -/
noncomputable def seeds (c : Cache core) : ℝ≥0∞ :=
  ∑' W : core.W, if KnownSeed core c W then 1 else 0

/-- The number of known seeds, with `W₀` counted as known. -/
noncomputable def seedsW (c : Cache core) (W₀ : core.W) : ℝ≥0∞ :=
  ∑' W : core.W, if W = W₀ ∨ KnownSeed core c W then 1 else 0

/-! ### The potential -/

/-- The number of future presence draws within budget `b`. -/
def nDraws (gp : ValidatedParams) (b : Budget) : ℕ := gp.params.B * b.reset + b.target

/-- The number of future candidates within budget `b` (`H_msg` queries and grinding attempts). -/
def Fcnt (gp : ValidatedParams) (b : Budget) : ℕ := b.hmsg + gp.params.L * b.target

/-- The landing weight within budget `b`: `L bT / |Y|`. -/
noncomputable def wgt (core : CorePrimitives gp.params.toParams) [GrindSeed core] (b : Budget) :
    ℝ≥0∞ :=
  ((gp.params.L : ℝ≥0∞) * b.target) / cardY core

/-- The potential with explicit entries `E`, landing weight `w`, `n` draws and `F` future
candidates, at budget `b` (which only enters the seed reserve). -/
noncomputable def ΦE (b : Budget) (s : FState core) (E : Finset (core.Y × HmsgInput core))
    (w : ℝ≥0∞) (n F : ℕ) : ℝ≥0∞ :=
  candSumT core s E w n F + (F : ℝ≥0∞) * avgA core s E w n F +
    (b.target : ℝ≥0∞) * (seeds core s.cache + b.grind + b.target) / cardW core

open Classical in
/-- **The potential.** -/
noncomputable def Φ (b : Budget) (s : FState core) : ℝ≥0∞ :=
  if s.flag then 1 else
    if h : (hmsgSet core s.cache).Finite then
      ΦE core b s h.toFinset (wgt core b) (nDraws gp b) (Fcnt gp b)
    else 1

/-- The inner potential with explicit parameters: seed `W` counted as known, `fuel` attempts
left. -/
noncomputable def ΦinE (W : core.W) (b : Budget) (s : FState core)
    (E : Finset (core.Y × HmsgInput core)) (w : ℝ≥0∞) (F : ℕ) : ℝ≥0∞ :=
  candSumT core s E w (nDraws gp b + 1) F + (F : ℝ≥0∞) * avgA core s E w (nDraws gp b + 1) F +
    (b.target : ℝ≥0∞) * (seedsW core s.cache W + b.grind + b.target) / cardW core

/-- The landing weight inside a `Target` query with `fuel` attempts left. -/
noncomputable def wgtIn (core : CorePrimitives gp.params.toParams) [GrindSeed core] (fuel : ℕ)
    (b : Budget) : ℝ≥0∞ :=
  ((fuel : ℝ≥0∞) + gp.params.L * b.target) / cardY core

open Classical in
/-- **The potential inside a `Target` query** with seed `W`, `fuel` attempts left and the
post-query budget `b`. -/
noncomputable def Φin (W : core.W) (fuel : ℕ) (b : Budget) (s : FState core) : ℝ≥0∞ :=
  if s.flag then 1 else
    if h : (hmsgSet core s.cache).Finite then
      ΦinE core W b s h.toFinset (wgtIn core fuel b) (b.hmsg + fuel + gp.params.L * b.target)
    else 1

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Φ_flag (b : Budget) {s : FState core} (h : s.flag = true) : Φ core b s = 1 := by
  simp [Φ, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Φin_flag (W : core.W) (fuel : ℕ) (b : Budget) {s : FState core} (h : s.flag = true) :
    Φin core W fuel b s = 1 := by
  simp [Φin, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Φ_of_finite (b : Budget) {s : FState core} (hf : s.flag = false)
    (h : (hmsgSet core s.cache).Finite) :
    Φ core b s = ΦE core b s h.toFinset (wgt core b) (nDraws gp b) (Fcnt gp b) := by
  simp [Φ, hf, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Φ_of_infinite (b : Budget) {s : FState core} (h : ¬ (hmsgSet core s.cache).Finite) :
    Φ core b s = 1 := by
  unfold Φ; split_ifs <;> rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Φin_of_finite (W : core.W) (fuel : ℕ) (b : Budget) {s : FState core} (hf : s.flag = false)
    (h : (hmsgSet core s.cache).Finite) :
    Φin core W fuel b s = ΦinE core W b s h.toFinset (wgtIn core fuel b)
      (b.hmsg + fuel + gp.params.L * b.target) := by
  simp [Φin, hf, h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem Φin_of_infinite (W : core.W) (fuel : ℕ) (b : Budget) {s : FState core}
    (h : ¬ (hmsgSet core s.cache).Finite) : Φin core W fuel b s = 1 := by
  unfold Φin; split_ifs <;> rfl

end SphincsG.ITSR.ITSRGRC.Proof
