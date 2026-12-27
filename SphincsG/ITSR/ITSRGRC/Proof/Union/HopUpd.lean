import SphincsG.ITSR.ITSRGRC.Proof.Union.HopRes

/-!
# The updates of the hidden-key game, as local updates

The state changes of the hidden-key game's `H_msg` query and grinding attempt, written as
functions of the state: caching a fresh digest (`cqH`), exposing the `j`-th hidden point of a
message (`expose`), appending a point (`appendPt`) and recording a target (`recPQ`). Each is
local to its message (`MLocal`), and this file has the facts about the hidden-point lists, the
unused keys and the key assignments after each of them that `Hop.lean` needs, together with
what the support of a fill preserves.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### The updates -/

/-- Record the target `t` and refill slot `i`. -/
def recPQ (t : ITSRGRC.Target core.Y (HmsgInput core) (Dig gp)) (i : Fin gp.params.B) (I' : Inst gp)
    (d : HState core) : HState core :=
  { d with Prep := d.Prep.set i I', Q := d.Q ++ [t] }

/-- The index of the `j`-th hidden point of `M` (out of range if there is none). -/
def hidAt (d : HState core) (M : HmsgInput core) (j : ℕ) : ℕ :=
  ((hiddenIdx d.pts M)[j]?).getD d.pts.length

/-- Expose the `j`-th hidden point of `M` at the key `R`. -/
def expose (M : HmsgInput core) (j : ℕ) (R : core.Y) (d : HState core) : HState core :=
  { d with pts := setKey d.pts (hidAt d M j) R }

/-- Append a point of `M`. -/
def appendPt (M : HmsgInput core) (y : Dig gp) (k : Option core.Y) (d : HState core) : HState core :=
  { d with pts := d.pts ++ [⟨M, y, k⟩] }

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem recPQ_pts (t) (i) (I') (d : HState core) : (recPQ t i I' d).pts = d.pts := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem recPQ_cache (t) (i) (I') (d : HState core) : (recPQ t i I' d).cache = d.cache := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem expose_cache (M) (j) (R) (d : HState core) : (expose M j R d).cache = d.cache := rfl
omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem appendPt_cache (M) (y) (k) (d : HState core) : (appendPt M y k d).cache = d.cache := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem setKey_of_ge (pts : List (HPt gp core)) {i : ℕ} (hi : pts.length ≤ i) (R : core.Y) :
    setKey pts i R = pts := by
  apply List.ext_getElem?
  intro k
  simp only [setKey, List.getElem?_modify]
  by_cases hk : k < pts.length
  · have : ¬ i = k := by omega
    simp [this]
  · rw [List.getElem?_eq_none_iff.2 (not_lt.1 hk)]; rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hidAt_of_some {d : HState core} {M : HmsgInput core} {j i : ℕ}
    (hj : (hiddenIdx d.pts M)[j]? = some i) : hidAt d M j = i := by
  simp [hidAt, hj]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hidAt_of_none {d : HState core} {M : HmsgInput core} {j : ℕ}
    (hj : (hiddenIdx d.pts M)[j]? = none) : hidAt d M j = d.pts.length := by
  simp [hidAt, hj]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The point exposed. -/
theorem expose_point {d : HState core} {M : HmsgInput core} {j i : ℕ}
    (hj : (hiddenIdx d.pts M)[j]? = some i) :
    ∃ p : HPt gp core, d.pts[i]? = some p ∧ p.M = M ∧ p.hidden :=
  hiddenIdx_point d.pts M hj

/-! ### Locality -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_recPQ (t) (i) (I') (d : HState core) (R : core.Y) (M : HmsgInput core) :
    visDig (recPQ t i I' d) R M = visDig d R M := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem mlocal_recPQ (M : HmsgInput core) (t) (i) (I') : MLocal M (recPQ (core := core) t i I') :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem mlocal_cqH (M : HmsgInput core) (R : core.Y) (y : Dig gp) :
    MLocal M (fun d => cqH d R M y) := by
  refine ⟨fun d M' h => ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  unfold unusedKeys usedKeys
  congr 1
  exact Finset.filter_congr fun R' _ => by
    rw [visDig_cqH_ne d R M y (fun h' => h (Prod.mk.inj h').2)]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Setting one key outside `hs` commutes with setting keys at `hs`. -/
theorem setKey_setKeys_comm (pts : List (HPt gp core)) {hs : List ℕ} {i : ℕ} (hi : i ∉ hs) (R : core.Y)
    (κ : ℕ → Option core.Y) :
    setKeys (setKey pts i R) hs κ = setKey (setKeys pts hs κ) i R := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k = i
  · subst hk
    rw [getElem?_setKeys_of_notMem _ κ hi]
    simp only [setKey, List.getElem?_modify, ite_true]
    rw [getElem?_setKeys_of_notMem _ κ hi]
  · rw [getElem?_setKeys]
    simp only [setKey, List.getElem?_modify, ite_eq_right (Ne.symm hk)]
    rw [getElem?_setKeys]
    rcases pts[k]? with _ | p <;> rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hidAt_setKeysM_ne (d : HState core) {M M' : HmsgInput core} (hne : M' ≠ M)
    (κ : ℕ → Option core.Y) (j : ℕ) : hidAt (setKeysM d M' κ) M j = hidAt d M j := by
  unfold hidAt
  rw [hiddenIdx_setKeysM_ne d (Ne.symm hne) κ, setKeysM_pts, length_setKeys]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The exposed index is not a hidden point of another message. -/
theorem hidAt_notMem_hiddenIdx_ne (d : HState core) {M M' : HmsgInput core} (hne : M' ≠ M) (j : ℕ) :
    hidAt d M j ∉ hiddenIdx d.pts M' := by
  rcases hj : (hiddenIdx d.pts M)[j]? with _ | i
  · rw [hidAt_of_none hj]
    intro h
    exact lt_irrefl _ (hiddenIdx_lt d.pts M' h)
  · rw [hidAt_of_some hj]
    intro hi
    obtain ⟨p, hp, hpM, -⟩ := expose_point hj
    obtain ⟨q, hq, hqM, -⟩ := (mem_hiddenIdx d.pts M' i).1 hi
    rw [hp] at hq
    obtain rfl := Option.some_injective _ hq
    exact hne (hqM.symm.trans hpM)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hiddenIdx_expose_ne (d : HState core) {M M' : HmsgInput core} (hne : M' ≠ M) (j : ℕ)
    (R : core.Y) : hiddenIdx (expose M j R d).pts M' = hiddenIdx d.pts M' := by
  unfold expose
  simp only
  rw [hiddenIdx_setKey, List.erase_of_not_mem (hidAt_notMem_hiddenIdx_ne d hne j)]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem mlocal_expose (M : HmsgInput core) (j : ℕ) (R : core.Y) : MLocal M (expose M j R) := by
  refine ⟨fun d M' h => ?_, fun d M' h => hiddenIdx_expose_ne d h j R, fun d M' κ h => ?_⟩
  · rcases hj : (hiddenIdx d.pts M)[j]? with _ | i
    · unfold expose
      rw [hidAt_of_none hj, setKey_of_ge d.pts le_rfl]
    · obtain ⟨p, hp, hpM, hph⟩ := expose_point hj
      unfold unusedKeys usedKeys
      congr 1
      refine Finset.filter_congr fun R' _ => ?_
      unfold expose
      rw [hidAt_of_some hj, visDig_setKey_ne d hp hph R (fun h' => h ((Prod.mk.inj h').2.trans hpM))]
  · have hid : hidAt (setKeysM d M' κ) M j = hidAt d M j := hidAt_setKeysM_ne d h κ j
    have hhs : hiddenIdx (expose M j R d).pts M' = hiddenIdx d.pts M' := hiddenIdx_expose_ne d h j R
    have e1 : setKeysM (expose M j R d) M' κ =
        { d with pts := setKeys (setKey d.pts (hidAt d M j) R) (hiddenIdx d.pts M') κ } := by
      unfold setKeysM; rw [hhs]; rfl
    have e2 : expose M j R (setKeysM d M' κ) =
        { d with pts := setKey (setKeys d.pts (hiddenIdx d.pts M') κ) (hidAt d M j) R } := by
      unfold expose; rw [hid]; rfl
    rw [e1, e2, setKey_setKeys_comm d.pts (hidAt_notMem_hiddenIdx_ne d h j) R κ]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem mlocal_appendPt (M : HmsgInput core) (y : Dig gp) (k : Option core.Y) :
    MLocal M (appendPt M y k) := by
  refine ⟨fun d M' h => ?_, fun d M' h => ?_, fun d M' κ h => ?_⟩
  · unfold unusedKeys usedKeys
    congr 1
    refine Finset.filter_congr fun R' _ => ?_
    unfold appendPt
    rw [visDig_append_ne d M y k (fun R hR h' => h (Prod.mk.inj h').2)]
  · unfold appendPt
    simp only
    rw [hiddenIdx_append, ite_eq_right (fun h' => h h'.1.symm), List.append_nil]
  · have hhs : hiddenIdx (appendPt M y k d).pts M' = hiddenIdx d.pts M' := by
      unfold appendPt
      simp only
      rw [hiddenIdx_append, ite_eq_right (fun h' => h h'.1.symm), List.append_nil]
    unfold setKeysM
    rw [hhs]
    unfold appendPt
    simp only
    rw [setKeys_append d.pts _ (fun i hi => hiddenIdx_lt d.pts M' hi) κ]

/-! ### The structure of message `M` after each update -/

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hiddenIdx_cqH (d : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp)
    (M' : HmsgInput core) : hiddenIdx (cqH d R M y).pts M' = hiddenIdx d.pts M' := rfl

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem unusedKeys_cqH (d : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp) :
    unusedKeys (cqH d R M y) M = (unusedKeys d M).erase R := by
  ext R'
  simp only [unusedKeys, usedKeys, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
    Finset.mem_erase]
  by_cases h : R' = R
  · subst h
    simp [visDig_cqH_self]
  · rw [visDig_cqH_ne d R M y (fun h' => h (Prod.mk.inj h').1)]
    simp [h]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem setKeysM_cqH (d : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp)
    (M' : HmsgInput core) (κ : ℕ → Option core.Y) :
    setKeysM (cqH d R M y) M' κ = cqH (setKeysM d M' κ) R M y := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hiddenIdx_expose (d : HState core) (M : HmsgInput core) {j i : ℕ}
    (hj : (hiddenIdx d.pts M)[j]? = some i) (R : core.Y) :
    hiddenIdx (expose M j R d).pts M = (hiddenIdx d.pts M).eraseIdx j := by
  unfold expose
  simp only
  rw [hidAt_of_some hj, hiddenIdx_setKey]
  have hjlt : j < (hiddenIdx d.pts M).length := by
    rw [List.getElem?_eq_some_iff] at hj; exact hj.1
  rw [← (hiddenIdx_nodup d.pts M).erase_getElem j hjlt]
  congr 1
  exact (List.getElem?_eq_some_iff.1 hj).2.symm

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hlen_expose (d : HState core) (M : HmsgInput core) {j i : ℕ}
    (hj : (hiddenIdx d.pts M)[j]? = some i) (R : core.Y) :
    hlen (expose M j R d) M + 1 = hlen d M := by
  show (hiddenIdx (expose M j R d).pts M).length + 1 = (hiddenIdx d.pts M).length
  rw [hiddenIdx_expose d M hj R, List.length_eraseIdx]
  have hjlt : j < (hiddenIdx d.pts M).length := by
    rw [List.getElem?_eq_some_iff] at hj; exact hj.1
  rw [ite_eq_left hjlt]
  omega

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_expose_self (d : HState core) (M : HmsgInput core) {j i : ℕ}
    (hj : (hiddenIdx d.pts M)[j]? = some i) (R : core.Y) (hvis : visDig d R M = none) :
    visDig (expose M j R d) R M = (d.pts[i]?).map HPt.y := by
  obtain ⟨p, hp, hpM, hph⟩ := expose_point hj
  unfold expose
  rw [hidAt_of_some hj, hp]
  have := visDig_setKey_self d hp hph R (hpM.symm ▸ hvis)
  rw [hpM] at this
  rw [this]
  rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_expose_ne (d : HState core) (M : HmsgInput core) {j i : ℕ}
    (hj : (hiddenIdx d.pts M)[j]? = some i) (R : core.Y) {R' : core.Y} {M' : HmsgInput core}
    (hne : (R', M') ≠ (R, M)) : visDig (expose M j R d) R' M' = visDig d R' M' := by
  obtain ⟨p, hp, hpM, hph⟩ := expose_point hj
  unfold expose
  rw [hidAt_of_some hj]
  exact visDig_setKey_ne d hp hph R (hpM.symm ▸ hne)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem unusedKeys_expose (d : HState core) (M : HmsgInput core) {j i : ℕ}
    (hj : (hiddenIdx d.pts M)[j]? = some i) (R : core.Y) (hvis : visDig d R M = none) :
    unusedKeys (expose M j R d) M = (unusedKeys d M).erase R := by
  obtain ⟨p, hp, -, -⟩ := expose_point hj
  ext R'
  simp only [unusedKeys, usedKeys, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
    Finset.mem_erase]
  by_cases h : R' = R
  · subst h
    rw [visDig_expose_self d M hj R' hvis, hp]
    simp [hvis]
  · rw [visDig_expose_ne d M hj R (fun h' => h (Prod.mk.inj h').1)]
    simp [h]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cacheS_expose (d : HState core) (M : HmsgInput core) {j i : ℕ}
    (hj : (hiddenIdx d.pts M)[j]? = some i) (R : core.Y) (hvis : visDig d R M = none) {p : HPt gp core}
    (hp : d.pts[i]? = some p) :
    cacheS (expose M j R d) = (cacheS d).cacheQuery (hIdx core R M) p.y := by
  obtain ⟨p', hp', hpM, hph⟩ := expose_point hj
  rw [hp] at hp'
  obtain rfl := Option.some_injective _ hp'
  unfold expose
  rw [hidAt_of_some hj]
  have := cacheS_setKey d hp hph R (hpM.symm ▸ hvis)
  rw [hpM] at this
  exact this

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hiddenIdx_appendPt_none (d : HState core) (M : HmsgInput core) (y : Dig gp) :
    hiddenIdx (appendPt M y none d).pts M = hiddenIdx d.pts M ++ [d.pts.length] := by
  unfold appendPt
  simp only
  rw [hiddenIdx_append, ite_eq_left ⟨rfl, rfl⟩]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hiddenIdx_appendPt_some (d : HState core) (M : HmsgInput core) (y : Dig gp) (R : core.Y) :
    hiddenIdx (appendPt M y (some R) d).pts M = hiddenIdx d.pts M := by
  unfold appendPt
  simp only
  rw [hiddenIdx_append, ite_eq_right (fun h => by simp [HPt.hidden] at h), List.append_nil]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem unusedKeys_appendPt_none (d : HState core) (M : HmsgInput core) (y : Dig gp) :
    unusedKeys (appendPt M y none d) M = unusedKeys d M := by
  unfold unusedKeys usedKeys
  congr 1
  refine Finset.filter_congr fun R' _ => ?_
  unfold appendPt
  rw [visDig_append_ne d M y none (fun _ h => by cases h)]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem unusedKeys_appendPt_some (d : HState core) (M : HmsgInput core) (y : Dig gp) (R : core.Y)
    (hvis : visDig d R M = none) :
    unusedKeys (appendPt M y (some R) d) M = (unusedKeys d M).erase R := by
  ext R'
  simp only [unusedKeys, usedKeys, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
    Finset.mem_erase]
  by_cases h : R' = R
  · subst h
    unfold appendPt
    rw [visDig_append_some d M y R' hvis]
    simp
  · unfold appendPt
    rw [visDig_append_ne d M y (some R) (fun R₀ hR₀ h' => h ((Prod.mk.inj h').1.trans
      (Option.some_injective _ hR₀).symm))]
    simp [h]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Setting the keys of `M` after a fresh hidden point was appended: the new point is last. -/
theorem setKeysM_appendPt_none (d : HState core) (M : HmsgInput core) (y : Dig gp) {n : ℕ}
    (hn : hlen d M = n) (κ : Fin (n + 1) → core.Y) :
    setKeysM (appendPt M y none d) M (extK κ) =
      appendPt M y (some (κ (Fin.last n))) (setKeysM d M (extK (Fin.init κ))) := by
  have hnd : (hiddenIdx d.pts M ++ [d.pts.length]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hiddenIdx_nodup d.pts M, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact ne_of_lt (hiddenIdx_lt d.pts M ha)
  have hl : (hiddenIdx d.pts M).length = n := hn
  unfold setKeysM
  rw [hiddenIdx_appendPt_none]
  unfold appendPt
  congr 1
  apply List.ext_getElem?
  intro k
  by_cases hk : k < d.pts.length
  · rw [getElem?_setKeys, List.getElem?_append_left hk,
      List.getElem?_append_left (show k < (setKeys d.pts (hiddenIdx d.pts M) (extK (Fin.init κ))).length by
        rw [length_setKeys]; exact hk), getElem?_setKeys]
    congr 1
    funext p
    congr 1
    rcases hpos : posIn (hiddenIdx d.pts M) k with _ | j
    · have : posIn (hiddenIdx d.pts M ++ [d.pts.length]) k = none := by
        rw [posIn_eq_none_iff] at hpos ⊢
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hpos, by omega⟩
      rw [this]
      rfl
    · have hj := (posIn_eq_some_iff (hiddenIdx_nodup d.pts M) k j).1 hpos
      have hjlt : j < (hiddenIdx d.pts M).length := by
        rw [List.getElem?_eq_some_iff] at hj; exact hj.1
      have : posIn (hiddenIdx d.pts M ++ [d.pts.length]) k = some j := by
        rw [posIn_eq_some_iff hnd, List.getElem?_append_left hjlt]
        exact hj
      rw [this]
      show extK κ j = extK (Fin.init κ) j
      rw [ext_of_lt κ j (by omega), ext_of_lt (Fin.init κ) j (by omega)]
      rfl
  · rw [getElem?_setKeys, List.getElem?_append_right (by omega),
      List.getElem?_append_right (show (setKeys d.pts (hiddenIdx d.pts M) (extK (Fin.init κ))).length ≤ k by
        rw [length_setKeys]; omega), length_setKeys]
    by_cases hk' : k = d.pts.length
    · subst hk'
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.map_some]
      have : posIn (hiddenIdx d.pts M ++ [d.pts.length]) d.pts.length = some n := by
        rw [posIn_eq_some_iff hnd, List.getElem?_append_right (by rw [hl])]
        simp [hl]
      rw [this]
      show some (updKey (extK κ n) _) = _
      rw [ext_of_lt κ n (by omega)]
      rfl
    · have h1 : (k - d.pts.length) ≠ 0 := by omega
      rw [List.getElem?_singleton, ite_eq_right h1, List.getElem?_singleton, ite_eq_right h1]
      rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Setting the keys of `M` with `κ j = R`: the `j`-th point exposed at `R` and the others
assigned by `κ` without `j`. -/
theorem setKeysM_expose (d : HState core) (M : HmsgInput core) {n : ℕ} (hn : hlen d M = n + 1)
    (κ : Fin (n + 1) → core.Y) (j : Fin (n + 1)) {i : ℕ} (hj : (hiddenIdx d.pts M)[j.val]? = some i)
    (R : core.Y) (hκ : κ j = R) :
    setKeysM d M (extK κ) = setKeysM (expose M j.val R d) M (extK (Fin.removeNth j κ)) := by
  have hnd := hiddenIdx_nodup d.pts M
  have hl : (hiddenIdx d.pts M).length = n + 1 := hn
  have hnd' : ((hiddenIdx d.pts M).eraseIdx j.val).Nodup := by
    rw [← hnd.erase_getElem j.val (by omega)]
    exact hnd.erase _
  unfold setKeysM
  rw [hiddenIdx_expose d M hj R]
  unfold expose
  simp only
  rw [hidAt_of_some hj]
  congr 1
  apply List.ext_getElem?
  intro k
  rw [getElem?_setKeys, getElem?_setKeys]
  simp only [setKey, List.getElem?_modify]
  by_cases hk : k = i
  · subst hk
    have hpos : posIn (hiddenIdx d.pts M) k = some j.val := (posIn_eq_some_iff hnd k j.val).2 hj
    have hpos' : posIn ((hiddenIdx d.pts M).eraseIdx j.val) k = none := by
      rw [posIn_eq_none_iff, ← hnd.erase_getElem j.val (by omega)]
      rw [(List.getElem?_eq_some_iff.1 hj).2]
      exact List.Nodup.not_mem_erase hnd
    rw [hpos, hpos']
    rcases d.pts[k]? with _ | p
    · rfl
    · show some (updKey (extK κ j.val) p) = some (updKey none (if k = k then { p with key := some R } else p))
      rw [ext_of_lt κ j.val j.isLt, ite_eq_left rfl]
      simp [hκ]
  · rcases hp : d.pts[k]? with _ | p
    · rfl
    · show Option.map (updKey (posIn (hiddenIdx d.pts M) k >>= extK κ)) (some p) =
        Option.map (updKey (posIn ((hiddenIdx d.pts M).eraseIdx j.val) k >>= extK (Fin.removeNth j κ)))
          (some (if i = k then { p with key := some R } else p))
      rw [ite_eq_right (Ne.symm hk)]
      simp only [Option.map_some, Option.some.injEq]
      congr 1
      rcases hpos : posIn (hiddenIdx d.pts M) k with _ | j'
      · have : posIn ((hiddenIdx d.pts M).eraseIdx j.val) k = none := by
          rw [posIn_eq_none_iff] at hpos ⊢
          intro hmem
          exact hpos (List.mem_of_mem_eraseIdx hmem)
        rw [this]
        rfl
      · have hj' := (posIn_eq_some_iff hnd k j').1 hpos
        have hj'lt : j' < n + 1 := by
          rw [List.getElem?_eq_some_iff] at hj'; have := hj'.1; omega
        have hne : j' ≠ j.val := fun h => hk (by
          rw [h] at hj'; exact Option.some_injective _ (hj'.symm.trans hj))
        -- the position in the erased list
        have key : ∀ j'' : Fin n, j.succAbove j'' = ⟨j', hj'lt⟩ →
            posIn ((hiddenIdx d.pts M).eraseIdx j.val) k = some j''.val ∧
              (extK (Fin.removeNth j κ) j''.val = extK κ j') := by
          intro j'' hj''
          constructor
          · rw [posIn_eq_some_iff hnd', List.getElem?_eraseIdx]
            have hv : (j.succAbove j'').val = j' := by rw [hj'']
            by_cases hlt : j''.val < j.val
            · rw [ite_eq_left hlt]
              rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simpa using hlt))] at hv
              simp only [Fin.val_castSucc] at hv
              rw [hv]; exact hj'
            · rw [ite_eq_right hlt]
              rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simpa using not_lt.1 hlt))] at hv
              simp only [Fin.val_succ] at hv
              rw [hv]; exact hj'
          · rw [ext_of_lt _ j''.val j''.isLt, ext_of_lt κ j' hj'lt]
            simp only [Fin.removeNth_apply]
            congr 2
        obtain ⟨j'', hj''⟩ := Fin.exists_succAbove_eq (show (⟨j', hj'lt⟩ : Fin (n + 1)) ≠ j from
          fun h => hne (by rw [← h]))
        obtain ⟨h1, h2⟩ := key j'' hj''
        rw [h1]
        show extK κ j' = extK (Fin.removeNth j κ) j''.val
        exact h2.symm

end SphincsG.ITSR.ITSRGRC.Proof.Union
