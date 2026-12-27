import SphincsG.ITSR.ITSRGRC.Proof.Union.Game
import SphincsG.ITSR.ITSRGRC.Proof.Rom.Steps

/-!
# Assigning keys to hidden points

The combinatorics behind the kernel of `Hop.lean`: giving the hidden points of a message the
keys of an injection (`setKeys`), and how the hidden-point lists, the visible digests and the
unused keys change under the updates of the hidden-key game.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### Positions in a list of indices -/

/-- The position of `i` in the list `hs`. -/
def posIn (hs : List ℕ) (i : ℕ) : Option ℕ :=
  (List.range hs.length).find? fun j => decide (hs[j]? = some i)

theorem posIn_eq_some_iff {hs : List ℕ} (hnd : hs.Nodup) (i j : ℕ) :
    posIn hs i = some j ↔ hs[j]? = some i := by
  unfold posIn
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · intro h
    have hj : j < hs.length := by
      rw [List.getElem?_eq_some_iff] at h; exact h.1
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using h, j, by simpa using hj, List.getElem_range _, fun j' hj' => ?_⟩
    rw [List.getElem_range]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    intro h'
    have hj'' : j' < hs.length := by omega
    rw [List.getElem?_eq_some_iff] at h h'
    obtain ⟨_, h⟩ := h
    obtain ⟨_, h'⟩ := h'
    have := (hnd.getElem_inj_iff).1 (h'.trans h.symm)
    omega

theorem posIn_eq_none_iff (hs : List ℕ) (i : ℕ) : posIn hs i = none ↔ i ∉ hs := by
  unfold posIn
  rw [List.find?_eq_none]
  constructor
  · intro h hi
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hi
    have hj' : j < hs.length := by rw [List.getElem?_eq_some_iff] at hj; exact hj.1
    exact h j (List.mem_range.2 hj') (by simpa using hj)
  · intro h j _ hj
    simp only [decide_eq_true_eq] at hj
    exact h (List.mem_iff_getElem?.2 ⟨j, hj⟩)

/-! ### Setting keys -/

/-- Update a point's key where `k` is defined. -/
def updKey (k : Option core.Y) (p : HPt gp core) : HPt gp core :=
  match k with
  | some R => { p with key := some R }
  | none => p

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem updKey_none (p : HPt gp core) : updKey none p = p := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem updKey_some (R : core.Y) (p : HPt gp core) : updKey (some R) p = { p with key := some R } := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem updKey_M (k : Option core.Y) (p : HPt gp core) : (updKey k p).M = p.M := by
  cases k <;> rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem updKey_y (k : Option core.Y) (p : HPt gp core) : (updKey k p).y = p.y := by
  cases k <;> rfl

/-- Give the point at index `i` the key `g i`, where defined. -/
def setKeysF (pts : List (HPt gp core)) (g : ℕ → Option core.Y) : List (HPt gp core) :=
  pts.mapIdx fun i p => updKey (g i) p

/-- Give the points at the indices `hs` the keys `κ` (by position in `hs`), where given. -/
def setKeys (pts : List (HPt gp core)) (hs : List ℕ) (κ : ℕ → Option core.Y) :
    List (HPt gp core) :=
  setKeysF pts fun i => posIn hs i >>= κ

/-- The total extension of an injection by `none`. -/
def extK {n : ℕ} (κ : Fin n → core.Y) : ℕ → Option core.Y :=
  fun j => if h : j < n then some (κ ⟨j, h⟩) else none

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem length_setKeysF (pts : List (HPt gp core)) (g : ℕ → Option core.Y) :
    (setKeysF pts g).length = pts.length := by
  simp [setKeysF]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem length_setKeys (pts : List (HPt gp core)) (hs : List ℕ) (κ : ℕ → Option core.Y) :
    (setKeys pts hs κ).length = pts.length := by
  simp [setKeys]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem getElem?_setKeysF (pts : List (HPt gp core)) (g : ℕ → Option core.Y) (i : ℕ) :
    (setKeysF pts g)[i]? = pts[i]?.map (updKey (g i)) := by
  simp [setKeysF, List.getElem?_mapIdx]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem getElem?_setKeys (pts : List (HPt gp core)) (hs : List ℕ) (κ : ℕ → Option core.Y) (i : ℕ) :
    (setKeys pts hs κ)[i]? = pts[i]?.map (updKey (posIn hs i >>= κ)) :=
  getElem?_setKeysF pts _ i

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem setKeysF_cons (p : HPt gp core) (pts : List (HPt gp core)) (g : ℕ → Option core.Y) :
    setKeysF (p :: pts) g = updKey (g 0) p :: setKeysF pts (fun i => g (i + 1)) := by
  simp [setKeysF, List.mapIdx_cons]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem setKeysF_nil (g : ℕ → Option core.Y) : setKeysF ([] : List (HPt gp core)) g = [] := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem setKeysF_congr (pts : List (HPt gp core)) {g g' : ℕ → Option core.Y}
    (h : ∀ i, i < pts.length → g i = g' i) : setKeysF pts g = setKeysF pts g' := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_setKeysF, getElem?_setKeysF]
  by_cases hi : i < pts.length
  · rw [h i hi]
  · rw [List.getElem?_eq_none_iff.2 (not_lt.1 hi)]; rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem setKeysF_setKeysF (pts : List (HPt gp core)) (g g' : ℕ → Option core.Y) :
    setKeysF (setKeysF pts g) g' = setKeysF pts (fun i => (g' i).or (g i)) := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_setKeysF, getElem?_setKeysF, getElem?_setKeysF, Option.map_map]
  congr 1
  funext p
  rcases g' i with _ | R <;> rcases g i with _ | R' <;> rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem setKeysF_none (pts : List (HPt gp core)) : setKeysF pts (fun _ => none) = pts := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_setKeysF]
  rcases pts[i]? with _ | p <;> rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem getElem?_setKeys_of_notMem (pts : List (HPt gp core)) {hs : List ℕ} (κ : ℕ → Option core.Y)
    {i : ℕ} (hi : i ∉ hs) : (setKeys pts hs κ)[i]? = pts[i]? := by
  rw [getElem?_setKeys, (posIn_eq_none_iff hs i).2 hi]
  rcases pts[i]? with _ | p <;> rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem getElem?_setKeys_of_pos (pts : List (HPt gp core)) {hs : List ℕ} (hnd : hs.Nodup)
    (κ : ℕ → Option core.Y) {i j : ℕ} (hj : hs[j]? = some i) :
    (setKeys pts hs κ)[i]? = pts[i]?.map (updKey (κ j)) := by
  rw [getElem?_setKeys, (posIn_eq_some_iff hnd i j).2 hj]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem setKeys_nil (pts : List (HPt gp core)) (κ : ℕ → Option core.Y) :
    setKeys pts [] κ = pts := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_setKeys_of_notMem pts κ List.not_mem_nil]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Setting keys at `hs` and at `hs'` (disjoint) commute. -/
theorem setKeys_comm (pts : List (HPt gp core)) {hs hs' : List ℕ} (hd : ∀ i, i ∈ hs → i ∉ hs')
    (κ κ' : ℕ → Option core.Y) :
    setKeys (setKeys pts hs κ) hs' κ' = setKeys (setKeys pts hs' κ') hs κ := by
  apply List.ext_getElem?
  intro i
  simp only [getElem?_setKeys, Option.map_map]
  by_cases hi : i ∈ hs
  · have h' : posIn hs' i = none := (posIn_eq_none_iff hs' i).2 (hd i hi)
    rw [h']
    rcases pts[i]? with _ | p <;> rfl
  · have h : posIn hs i = none := (posIn_eq_none_iff hs i).2 hi
    rw [h]
    rcases pts[i]? with _ | p <;> rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Setting keys only at indices below `pts.length` leaves an appended point alone. -/
theorem setKeys_append (pts : List (HPt gp core)) (p : HPt gp core) {hs : List ℕ}
    (hlt : ∀ i ∈ hs, i < pts.length) (κ : ℕ → Option core.Y) :
    setKeys (pts ++ [p]) hs κ = setKeys pts hs κ ++ [p] := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < pts.length
  · rw [getElem?_setKeys, List.getElem?_append_left hi, List.getElem?_append_left (by simpa using hi),
      getElem?_setKeys]
  · have hi' : i ∉ hs := fun h => hi (hlt i h)
    rw [getElem?_setKeys_of_notMem _ κ hi', List.getElem?_append_right (by omega),
      List.getElem?_append_right (by simpa using not_lt.1 hi), length_setKeys]

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ext_of_lt {n : ℕ} (κ : Fin n → core.Y) (j : ℕ) (hj : j < n) : extK κ j = some (κ ⟨j, hj⟩) := by
  simp [extK, hj]

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ext_of_ge {n : ℕ} (κ : Fin n → core.Y) (j : ℕ) (hj : n ≤ j) : extK κ j = none := by
  simp [extK, not_lt.2 hj]

/-! ### Hidden points -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem mem_hiddenIdx (pts : List (HPt gp core)) (M : HmsgInput core) (i : ℕ) :
    i ∈ hiddenIdx pts M ↔ ∃ p, pts[i]? = some p ∧ p.M = M ∧ p.hidden := by
  unfold hiddenIdx
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨-, h⟩
    simpa using h
  · rintro ⟨p, hp, hM, hh⟩
    refine ⟨?_, by simp; exact ⟨p, hp, hM, hh⟩⟩
    rw [List.getElem?_eq_some_iff] at hp
    exact hp.1

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hiddenIdx_nodup (pts : List (HPt gp core)) (M : HmsgInput core) : (hiddenIdx pts M).Nodup :=
  List.nodup_range.filter _

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hiddenIdx_lt (pts : List (HPt gp core)) (M : HmsgInput core) {i : ℕ}
    (hi : i ∈ hiddenIdx pts M) : i < pts.length := by
  obtain ⟨p, hp, -, -⟩ := (mem_hiddenIdx pts M i).1 hi
  rw [List.getElem?_eq_some_iff] at hp
  exact hp.1

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The hidden points of `M` are increasing. -/
theorem hiddenIdx_pairwise (pts : List (HPt gp core)) (M : HmsgInput core) :
    (hiddenIdx pts M).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The point of a hidden index. -/
theorem hiddenIdx_point (pts : List (HPt gp core)) (M : HmsgInput core) {j i : ℕ}
    (hj : (hiddenIdx pts M)[j]? = some i) : ∃ p, pts[i]? = some p ∧ p.M = M ∧ p.hidden :=
  (mem_hiddenIdx pts M i).1 (List.mem_iff_getElem?.2 ⟨j, hj⟩)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Two point lists with the same hidden points of `M` have the same hidden list. -/
theorem hiddenIdx_congr {pts pts' : List (HPt gp core)} (M : HmsgInput core)
    (hlen : pts'.length = pts.length)
    (h : ∀ i : ℕ, (∃ p : HPt gp core, pts'[i]? = some p ∧ p.M = M ∧ p.hidden) ↔
      (∃ p : HPt gp core, pts[i]? = some p ∧ p.M = M ∧ p.hidden)) :
    hiddenIdx pts' M = hiddenIdx pts M := by
  unfold hiddenIdx
  rw [hlen]
  exact List.filter_congr fun i _ => by simp only [h i]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- `setKeysF` with `g` defined only at points of `M` does not change the hidden points of
`M' ≠ M`. -/
theorem hiddenIdx_setKeysF_ne (pts : List (HPt gp core)) {M M' : HmsgInput core} (hne : M' ≠ M)
    {g : ℕ → Option core.Y} (hg : ∀ i R, g i = some R → ∃ p : HPt gp core, pts[i]? = some p ∧ p.M = M) :
    hiddenIdx (setKeysF pts g) M' = hiddenIdx pts M' := by
  refine hiddenIdx_congr M' (length_setKeysF _ _) fun i => ?_
  rw [getElem?_setKeysF]
  rcases hp : pts[i]? with _ | p
  · simp
  · simp only [Option.map_some, Option.some.injEq]
    rcases hgi : g i with _ | R
    · simp
    · obtain ⟨q, hq, hqM⟩ := hg i R hgi
      rw [hp] at hq
      obtain rfl := Option.some_injective _ hq
      constructor
      · rintro ⟨p', hp', hM', -⟩
        exact absurd (hM'.symm.trans (by rw [← hp']; rfl)) (fun h => hne (h.symm ▸ hqM) |> fun h => h)
      · rintro ⟨p', hp', hM', -⟩
        obtain rfl := hp'
        exact absurd hqM (fun h => hne (hM'.symm.trans h |> fun h => h) |> fun h => h)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Assigning every hidden point of `M` a key leaves no hidden point of `M`. -/
theorem hiddenIdx_setKeys_self (pts : List (HPt gp core)) (M : HmsgInput core)
    {n : ℕ} (hn : (hiddenIdx pts M).length ≤ n) (κ : Fin n → core.Y) :
    hiddenIdx (setKeys pts (hiddenIdx pts M) (extK κ)) M = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro i hi
  obtain ⟨p, hp, hM, hh⟩ := (mem_hiddenIdx _ M i).1 hi
  rw [getElem?_setKeys] at hp
  rcases hq : pts[i]? with _ | q
  · rw [hq] at hp; cases hp
  · rw [hq] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    by_cases hi' : i ∈ hiddenIdx pts M
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hi'
      have hjlt : j < (hiddenIdx pts M).length := by
        rw [List.getElem?_eq_some_iff] at hj; exact hj.1
      rw [(posIn_eq_some_iff (hiddenIdx_nodup pts M) i j).2 hj] at hp
      have : (some j >>= extK κ) = some (κ ⟨j, by omega⟩) := by
        show extK κ j = _; exact ext_of_lt κ j (by omega)
      rw [this] at hp
      subst hp
      exact absurd hh (by simp [HPt.hidden])
    · rw [(posIn_eq_none_iff _ _).2 hi'] at hp
      subst hp
      exact hi' ((mem_hiddenIdx pts M i).2 ⟨q, hq, hM, hh⟩)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Setting the key of the `j`-th hidden point removes it from the hidden list. -/
theorem hiddenIdx_setKey (pts : List (HPt gp core)) (M : HmsgInput core) (i : ℕ) (R : core.Y) :
    hiddenIdx (setKey pts i R) M = (hiddenIdx pts M).erase i := by
  rw [(hiddenIdx_nodup pts M).erase_eq_filter]
  unfold hiddenIdx
  rw [List.filter_filter]
  have hl : (setKey pts i R).length = pts.length := by simp [setKey, List.length_modify]
  rw [hl]
  refine List.filter_congr fun k _ => ?_
  by_cases hk : k = i
  · subst hk
    simp only [setKey, List.getElem?_modify, ite_true, bne_self_eq_false, Bool.false_and]
    rw [decide_eq_false_iff_not]
    rintro ⟨p, hp, -, hh⟩
    rcases hq : pts[k]? with _ | q
    · rw [hq] at hp; cases hp
    · rw [hq] at hp
      simp only [Functor.map, Option.map_some, Option.some.injEq] at hp
      subst hp
      exact absurd hh (by simp [HPt.hidden])
  · have hmap : ((fun a : HPt gp core => if i = k then { a with key := some R } else a) <$> pts[k]?) =
        pts[k]? := by
      rcases hq : pts[k]? with _ | q
      · rfl
      · simp [Ne.symm hk]
    simp only [setKey, List.getElem?_modify]
    rw [hmap]
    have : (k != i) = true := by simpa using hk
    rw [this, Bool.true_and]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- A new point at the end is hidden last. -/
theorem hiddenIdx_append (pts : List (HPt gp core)) (p : HPt gp core) (M : HmsgInput core) :
    hiddenIdx (pts ++ [p]) M =
      hiddenIdx pts M ++ (if p.M = M ∧ p.hidden then [pts.length] else []) := by
  unfold hiddenIdx
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  congr 1
  · refine List.filter_congr fun i hi => ?_
    rw [List.getElem?_append_left (List.mem_range.1 hi)]
  · simp only [List.filter_cons, List.filter_nil]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    by_cases h : p.M = M ∧ p.hidden
    · rw [ite_eq_left (by simpa using h), ite_eq_left h]
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]

end SphincsG.ITSR.ITSRGRC.Proof.Union
