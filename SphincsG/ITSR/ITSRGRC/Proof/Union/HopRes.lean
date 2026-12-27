import SphincsG.ITSR.ITSRGRC.Proof.Union.HopKeys
import SphincsG.ITSR.ITSRGRC.Proof.Union.HopInj
import SphincsG.ITSR.ITSRGRC.Proof.Union.Seedless

/-!
# The kernel from the hidden-key game to the seedless game

`Res : HState → ProbComp BState` resamples what the hidden-key game forgot: for every message
with hidden points, a uniform injection of its hidden points into its unused keys
(`fillMsg`, folded over the messages by `fillAll`), and a uniform injection of the targets'
seeds into the seeds the adversary did not query (`assignF`); the seedless state then has the
visible digests of all points in its cache (`cacheS`, `toB`).

This file has the definitions, the facts about visible digests and unused keys under key
assignment, and the laws of the fills: a fill of one message commutes with every update local
to another message (`fillMsg_local`), hence with the fills of the other messages, so that
`fillHidden` of a state can be decomposed as "fill the other messages, then fill `M`"
(`fillHidden_decomp`), which is what the per-query commutation proofs in `Hop.lean` use.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### A congruence for `find?` -/

/-- `find?` followed by a projection agrees on two lists that agree pointwise on the predicate
and the projection. -/
theorem find?_map_congr {α β : Type} (f : α → β) (p : α → Bool) :
    ∀ (l l' : List α), l'.length = l.length →
      (∀ (i : ℕ) (a a' : α), l[i]? = some a → l'[i]? = some a' → p a' = p a ∧ f a' = f a) →
      (l'.find? p).map f = (l.find? p).map f
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, a' :: l', hlen, h => by
      have h0 := h 0 a a' rfl rfl
      simp only [List.find?_cons]
      rw [h0.1]
      rcases p a with _ | _
      · exact find?_map_congr f p l l' (by simpa using hlen) fun i b b' hb hb' =>
          h (i + 1) b b' (by simpa using hb) (by simpa using hb')
      · simp [h0.2]

/-- The predicate of a visible digest lookup. -/
abbrev keyPred (R : core.Y) (M : HmsgInput core) (p : HPt gp core) : Bool :=
  decide (p.key = some R ∧ p.M = M)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_eq (d : HState core) (R : core.Y) (M : HmsgInput core) :
    visDig d R M = match d.cache (hIdx core R M) with
      | some y => some y
      | none => (d.pts.find? (keyPred R M)).map HPt.y := rfl

/-! ### Key assignment on a state -/

/-- The number of hidden points of `M`. -/
abbrev hlen (d : HState core) (M : HmsgInput core) : ℕ := (hiddenIdx d.pts M).length

/-- Give the hidden points of `M` the keys `κ`. -/
def setKeysM (d : HState core) (M : HmsgInput core) (κ : ℕ → Option core.Y) : HState core :=
  { d with pts := setKeys d.pts (hiddenIdx d.pts M) κ }

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem setKeysM_cache (d : HState core) (M : HmsgInput core) (κ : ℕ → Option core.Y) :
    (setKeysM d M κ).cache = d.cache := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem setKeysM_Prep (d : HState core) (M) (κ) : (setKeysM d M κ).Prep = d.Prep := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem setKeysM_Q (d : HState core) (M) (κ) : (setKeysM d M κ).Q = d.Q := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem setKeysM_gseeds (d : HState core) (M) (κ) : (setKeysM d M κ).gseeds = d.gseeds := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem setKeysM_tcount (d : HState core) (M) (κ) : (setKeysM d M κ).tcount = d.tcount := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem setKeysM_bad (d : HState core) (M) (κ) : (setKeysM d M κ).bad = d.bad := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem setKeysM_pts (d : HState core) (M) (κ) :
    (setKeysM d M κ).pts = setKeys d.pts (hiddenIdx d.pts M) κ := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The key function of `setKeysM` is defined only at hidden points of `M`. -/
theorem posIn_hidden_spec (d : HState core) (M : HmsgInput core) (κ : ℕ → Option core.Y) (i : ℕ)
    (R : core.Y) (h : (posIn (hiddenIdx d.pts M) i >>= κ) = some R) :
    ∃ p : HPt gp core, d.pts[i]? = some p ∧ p.M = M ∧ p.hidden := by
  rcases hp : posIn (hiddenIdx d.pts M) i with _ | j
  · rw [hp] at h; cases h
  · exact hiddenIdx_point d.pts M ((posIn_eq_some_iff (hiddenIdx_nodup _ _) i j).1 hp)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Setting keys of `M`'s hidden points does not change the visible digests of `M' ≠ M`. -/
theorem visDig_setKeysM_ne (d : HState core) {M M' : HmsgInput core} (hne : M' ≠ M)
    (κ : ℕ → Option core.Y) (R : core.Y) : visDig (setKeysM d M κ) R M' = visDig d R M' := by
  rw [visDig_eq, visDig_eq]
  simp only [setKeysM_cache, setKeysM_pts]
  rcases d.cache (hIdx core R M') with _ | y
  · rw [find?_map_congr HPt.y (keyPred R M') d.pts _ (length_setKeys _ _ _)]
    intro i a a' ha ha'
    rw [getElem?_setKeys, ha] at ha'
    simp only [Option.map_some, Option.some.injEq] at ha'
    subst ha'
    refine ⟨?_, updKey_y _ _⟩
    rcases hk : posIn (hiddenIdx d.pts M) i >>= κ with _ | R'
    · rfl
    · obtain ⟨p, hp, hpM, -⟩ := posIn_hidden_spec d M κ i R' hk
      rw [ha] at hp
      obtain rfl := Option.some_injective _ hp
      simp [keyPred, hpM, Ne.symm hne]
  · rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem unusedKeys_setKeysM_ne (d : HState core) {M M' : HmsgInput core} (hne : M' ≠ M)
    (κ : ℕ → Option core.Y) : unusedKeys (setKeysM d M κ) M' = unusedKeys d M' := by
  unfold unusedKeys usedKeys
  congr 1
  exact Finset.filter_congr fun R _ => by rw [visDig_setKeysM_ne d hne κ R]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hiddenIdx_setKeysM_ne (d : HState core) {M M' : HmsgInput core} (hne : M' ≠ M)
    (κ : ℕ → Option core.Y) : hiddenIdx (setKeysM d M κ).pts M' = hiddenIdx d.pts M' := by
  simp only [setKeysM_pts, setKeys]
  exact hiddenIdx_setKeysF_ne d.pts hne fun i R h => by
    obtain ⟨p, hp, hpM, -⟩ := posIn_hidden_spec d M κ i R h
    exact ⟨p, hp, hpM⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Key assignments of different messages commute. -/
theorem setKeysM_comm (d : HState core) {M M' : HmsgInput core} (hne : M' ≠ M)
    (κ κ' : ℕ → Option core.Y) : setKeysM (setKeysM d M κ) M' κ' = setKeysM (setKeysM d M' κ') M κ := by
  have h1 := hiddenIdx_setKeysM_ne d hne κ
  have h2 := hiddenIdx_setKeysM_ne d (Ne.symm hne) κ'
  simp only [setKeysM_pts] at h1 h2
  unfold setKeysM
  simp only
  rw [h1, h2]
  congr 1
  refine setKeys_comm d.pts (fun i hi hi' => ?_) κ κ'
  obtain ⟨p, hp, hpM, -⟩ := (mem_hiddenIdx d.pts M i).1 hi
  obtain ⟨p', hp', hpM', -⟩ := (mem_hiddenIdx d.pts M' i).1 hi'
  rw [hp] at hp'
  obtain rfl := Option.some_injective _ hp'
  exact hne (hpM'.symm.trans hpM)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A visible pair stays visible with the same digest under a key assignment into the unused
keys. -/
theorem visDig_setKeysM_of_some (d : HState core) (M : HmsgInput core) {n : ℕ}
    (κ : Fin n → core.Y) (hκ : ∀ j, κ j ∈ unusedKeys d M) (R : core.Y) {y : Dig gp}
    (hvis : visDig d R M = some y) : visDig (setKeysM d M (extK κ)) R M = some y := by
  have hRu : R ∉ unusedKeys d M := by
    simp [unusedKeys, usedKeys, hvis]
  rw [visDig_eq] at hvis ⊢
  simp only [setKeysM_cache, setKeysM_pts]
  rcases hc : d.cache (hIdx core R M) with _ | y'
  · rw [hc] at hvis
    rw [← hvis]
    rw [find?_map_congr HPt.y (keyPred R M) d.pts _ (length_setKeys _ _ _)]
    intro i a a' ha ha'
    rw [getElem?_setKeys, ha] at ha'
    simp only [Option.map_some, Option.some.injEq] at ha'
    subst ha'
    refine ⟨?_, updKey_y _ _⟩
    rcases hk : posIn (hiddenIdx d.pts M) i >>= extK κ with _ | R'
    · rfl
    · obtain ⟨p, hp, -, hh⟩ := posIn_hidden_spec d M (extK κ) i R' hk
      rw [ha] at hp
      obtain rfl := Option.some_injective _ hp
      -- the new key is unused, hence not `R`; the old key is none
      have hR' : R' ∈ unusedKeys d M := by
        rcases hpos : posIn (hiddenIdx d.pts M) i with _ | j
        · rw [hpos] at hk; cases hk
        · rw [hpos] at hk
          change extK κ j = some R' at hk
          by_cases hj : j < n
          · rw [ext_of_lt κ j hj] at hk
            obtain rfl := Option.some_injective _ hk
            exact hκ _
          · rw [ext_of_ge κ j (not_lt.1 hj)] at hk; cases hk
      have : R' ≠ R := fun h => hRu (h ▸ hR')
      simp only [HPt.hidden] at hh
      simp [keyPred, hh, this]
  · rw [hc] at hvis; exact hvis

omit [GrindSeed core] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The key function of `setKeysM` with `extK κ`: a defined value comes from a position. -/
theorem posIn_ext_spec {hs : List ℕ} (hnd : hs.Nodup) {n : ℕ} (κ : Fin n → core.Y) (i : ℕ)
    (R : core.Y) (h : (posIn hs i >>= extK κ) = some R) :
    ∃ j : Fin n, hs[j.val]? = some i ∧ κ j = R := by
  rcases hpos : posIn hs i with _ | j
  · rw [hpos] at h; cases h
  · rw [hpos] at h
    change extK κ j = some R at h
    by_cases hj : j < n
    · rw [ext_of_lt κ j hj] at h
      exact ⟨⟨j, hj⟩, (posIn_eq_some_iff hnd i j).1 hpos, Option.some_injective _ h⟩
    · rw [ext_of_ge κ j (not_lt.1 hj)] at h; cases h

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- An assigned hidden point is visible at its key. -/
theorem visDig_setKeysM_of_eq (d : HState core) (M : HmsgInput core) {n : ℕ}
    (κ : Fin n → core.Y) (hinj : Function.Injective κ) (R : core.Y)
    (hvis : visDig d R M = none) (j : Fin n) {i : ℕ} (hij : (hiddenIdx d.pts M)[j.val]? = some i)
    (hκ : κ j = R) :
    visDig (setKeysM d M (extK κ)) R M = (d.pts[i]?).map HPt.y := by
  set hs := hiddenIdx d.pts M with hhs
  have hnd : hs.Nodup := hiddenIdx_nodup d.pts M
  obtain ⟨p, hp, hpM, hph⟩ := hiddenIdx_point d.pts M hij
  rw [visDig_eq] at hvis ⊢
  simp only [setKeysM_cache, setKeysM_pts]
  rcases hc : d.cache (hIdx core R M) with _ | y'
  · rw [hc] at hvis
    simp only [Option.map_eq_none_iff] at hvis
    rw [List.find?_eq_none] at hvis
    rw [hp]
    simp only [Option.map_some]
    have hget : (setKeys d.pts hs (extK κ))[i]? = some { p with key := some R } := by
      rw [getElem?_setKeys_of_pos d.pts hnd (extK κ) hij, hp, ext_of_lt κ j.val j.isLt]
      simp [hκ]
    have hilt : i < (setKeys d.pts hs (extK κ)).length := by
      rw [List.getElem?_eq_some_iff] at hget; exact hget.1
    rw [show (setKeys d.pts hs (extK κ)).find? (keyPred R M) = some { p with key := some R } from ?_]
    · rfl
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [keyPred, hpM], i, hilt, ?_, fun i' hi' => ?_⟩
    · rw [List.getElem?_eq_some_iff] at hget
      obtain ⟨_, hget⟩ := hget
      exact hget
    · simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
      have hi'lt : i' < d.pts.length := by rw [length_setKeys] at hilt; omega
      have hel : (setKeys d.pts hs (extK κ))[i']? = some ((setKeys d.pts hs (extK κ))[i']) :=
        List.getElem?_eq_getElem _
      rw [getElem?_setKeys, List.getElem?_eq_getElem hi'lt] at hel
      simp only [Option.map_some, Option.some.injEq] at hel
      rw [← hel]
      have hold : keyPred R M d.pts[i'] = false := by
        simpa using hvis d.pts[i'] (List.getElem_mem hi'lt)
      rcases hk : posIn hs i' >>= extK κ with _ | R'
      · simpa using hold
      · obtain ⟨j', hj', hκ'⟩ := posIn_ext_spec hnd κ i' R' hk
        have hne : R' ≠ R := by
          intro hR
          subst hR
          have := hinj (hκ'.trans hκ.symm)
          subst this
          rw [hj'] at hij
          have := Option.some_injective _ hij
          omega
        simp [keyPred, hne]
  · rw [hc] at hvis; cases hvis

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- A key not used by the assignment stays invisible. -/
theorem visDig_setKeysM_of_notMem (d : HState core) (M : HmsgInput core) {n : ℕ}
    (κ : Fin n → core.Y) (R : core.Y) (hvis : visDig d R M = none) (hR : ∀ j, κ j ≠ R) :
    visDig (setKeysM d M (extK κ)) R M = none := by
  have hnd : (hiddenIdx d.pts M).Nodup := hiddenIdx_nodup d.pts M
  rw [visDig_eq] at hvis ⊢
  simp only [setKeysM_cache, setKeysM_pts]
  rcases hc : d.cache (hIdx core R M) with _ | y'
  · rw [hc] at hvis
    simp only [Option.map_eq_none_iff] at hvis ⊢
    rw [List.find?_eq_none] at hvis ⊢
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    rw [getElem?_setKeys] at hi
    rcases hp : d.pts[i]? with _ | p
    · rw [hp] at hi; cases hi
    · rw [hp] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      subst hi
      have hold := hvis p (List.mem_iff_getElem?.2 ⟨i, hp⟩)
      rcases hk : posIn (hiddenIdx d.pts M) i >>= extK κ with _ | R'
      · simpa using hold
      · obtain ⟨j', -, hκ'⟩ := posIn_ext_spec hnd κ i R' hk
        have hne : R' ≠ R := hκ' ▸ hR j'
        simp [keyPred, hne]
  · rw [hc] at hvis; cases hvis

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- Unused keys after a key assignment into them: the assigned keys are used. -/
theorem unusedKeys_setKeysM_self (d : HState core) (M : HmsgInput core) {n : ℕ}
    (κ : Fin n → core.Y) (hκ : Valid (unusedKeys d M) κ) (hn : hlen d M = n) :
    unusedKeys (setKeysM d M (extK κ)) M = unusedKeys d M \ used κ := by
  ext R
  simp only [unusedKeys, usedKeys, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
    mem_used]
  by_cases hvis : visDig d R M = none
  · by_cases hR : ∃ j, κ j = R
    · obtain ⟨j, hj⟩ := hR
      have hjlt : j.val < hlen d M := hn ▸ j.isLt
      have hij : (hiddenIdx d.pts M)[j.val]? = some ((hiddenIdx d.pts M)[j.val]'hjlt) :=
        List.getElem?_eq_getElem hjlt
      obtain ⟨p, hp, -, -⟩ := hiddenIdx_point d.pts M hij
      rw [visDig_setKeysM_of_eq d M κ hκ.1 R hvis j hij hj, hp]
      simp [hvis]
      exact ⟨j, hj⟩
    · push Not at hR
      rw [visDig_setKeysM_of_notMem d M κ R hvis hR]
      simp [hvis, hR]
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hvis
    rw [visDig_setKeysM_of_some d M κ (fun j => hκ.2 j) R hy]
    simp [hy]

/-! ### Updates local to a message -/

/-- An update local to message `M`: it leaves the unused keys and the hidden points of every
other message alone and commutes with their key assignments. -/
structure MLocal (M : HmsgInput core) (u : HState core → HState core) : Prop where
  unused : ∀ d M', M' ≠ M → unusedKeys (u d) M' = unusedKeys d M'
  hidden : ∀ d M', M' ≠ M → hiddenIdx (u d).pts M' = hiddenIdx d.pts M'
  keys : ∀ d M' κ, M' ≠ M → setKeysM (u d) M' κ = u (setKeysM d M' κ)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem MLocal.id (M : HmsgInput core) : MLocal M (fun d : HState core => d) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem MLocal.comp {M : HmsgInput core} {u v : HState core → HState core} (hu : MLocal M u)
    (hv : MLocal M v) : MLocal M (fun d => u (v d)) :=
  ⟨fun d M' h => (hu.unused _ M' h).trans (hv.unused d M' h),
   fun d M' h => (hu.hidden _ M' h).trans (hv.hidden d M' h),
   fun d M' κ h => (hu.keys _ M' κ h).trans (congrArg u (hv.keys d M' κ h))⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem MLocal.setKeysM (M : HmsgInput core) (κ : ℕ → Option core.Y) :
    MLocal M (fun d => setKeysM d M κ) :=
  ⟨fun d _M' h => unusedKeys_setKeysM_ne d h κ, fun d _M' h => hiddenIdx_setKeysM_ne d h κ,
   fun d _M' κ' h => setKeysM_comm d h κ κ'⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem MLocal.hlen {M : HmsgInput core} {u : HState core → HState core} (hu : MLocal M u)
    (d : HState core) {M' : HmsgInput core} (h : M' ≠ M) : hlen (u d) M' = hlen d M' := by
  show (hiddenIdx (u d).pts M').length = (hiddenIdx d.pts M').length
  rw [hu.hidden d M' h]

/-! ### The seedless state of a hidden-key state -/

/-- The cache with every point's visible digest. -/
def cacheS (d : HState core) : Cache core :=
  QueryCache.ofFn fun t =>
    match t with
    | .inl (.hmsg R pk root m) => visDig d R (pk, root, m)
    | .inl (.thash pk a xs) => d.cache (.inl (.thash pk a xs))
    | .inr p => d.cache (.inr p)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cacheS_hIdx (d : HState core) (R : core.Y) (M : HmsgInput core) :
    cacheS d (hIdx core R M) = visDig d R M := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cacheS_gIdx (d : HState core) (W : core.W) (ctr : ℕ) :
    cacheS d (gIdx core W ctr) = d.cache (gIdx core W ctr) := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cacheS_thash (d : HState core) (pk) (a) (xs) :
    cacheS d (.inl (.thash pk a xs)) = d.cache (.inl (.thash pk a xs)) := rfl

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cacheS_congr {d d' : HState core} (hv : ∀ R M, visDig d' R M = visDig d R M)
    (hc : ∀ t, NotHmsg core t → d'.cache t = d.cache t) : cacheS d' = cacheS d := by
  apply QueryCache.ext
  intro t
  rcases t with (⟨pk, a, xs⟩ | ⟨R, pk, r, m⟩) | ⟨W, ctr⟩
  · exact hc _ fun R M h => by simp [hIdx] at h
  · exact hv R (pk, r, m)
  · exact hc _ (notHmsg_gIdx core W ctr)

/-- The seedless state. -/
def toB (d : HState core) (T : Finset core.W) : BState core :=
  (⟨d.Prep, d.Q, cacheS d, false⟩, ⟨d.gseeds, T, d.bad⟩)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem toB_bad (d : HState core) (T : Finset core.W) : (toB d T).2.bad = d.bad := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem toB_Q (d : HState core) (T : Finset core.W) : (toB d T).1.Q = d.Q := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem toB_Prep (d : HState core) (T : Finset core.W) : (toB d T).1.Prep = d.Prep := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem toB_cache (d : HState core) (T : Finset core.W) : (toB d T).1.cache = cacheS d := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem toB_gseeds (d : HState core) (T : Finset core.W) : (toB d T).2.gseeds = d.gseeds := rfl
omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
@[simp] theorem toB_tseeds (d : HState core) (T : Finset core.W) : (toB d T).2.tseeds = T := rfl

/-- Caching a fresh digest at `(R, M)`. -/
abbrev cqH (d : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp) : HState core :=
  { d with cache := d.cache.cacheQuery (hIdx core R M) y }

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_cqH_self (d : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp) :
    visDig (cqH d R M y) R M = some y := by
  rw [visDig_eq]
  simp [QueryCache.cacheQuery_self]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_cqH_ne (d : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp)
    {R' : core.Y} {M' : HmsgInput core} (h : (R', M') ≠ (R, M)) :
    visDig (cqH d R M y) R' M' = visDig d R' M' := by
  rw [visDig_eq, visDig_eq]
  simp only
  rw [QueryCache.cacheQuery_of_ne _ _ fun h' => h ((hIdx_inj core).1 h')]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cacheS_cqH (d : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp) :
    cacheS (cqH d R M y) = (cacheS d).cacheQuery (hIdx core R M) y := by
  apply QueryCache.ext
  intro t
  rcases t with (⟨pk, a, xs⟩ | ⟨R', pk, r, m⟩) | ⟨W, ctr⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp [hIdx])]
    show (cqH d R M y).cache (.inl (.thash pk a xs)) = d.cache (.inl (.thash pk a xs))
    exact QueryCache.cacheQuery_of_ne _ _ (by simp [hIdx])
  · show visDig (cqH d R M y) R' (pk, r, m) =
      ((cacheS d).cacheQuery (hIdx core R M) y) (hIdx core R' (pk, r, m))
    by_cases h : (R', (pk, r, m)) = (R, M)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [visDig_cqH_self, QueryCache.cacheQuery_self]
    · rw [visDig_cqH_ne d R M y h, QueryCache.cacheQuery_of_ne _ _ fun h' => h ((hIdx_inj core).1 h')]
      rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr R M)]
    show (cqH d R M y).cache (gIdx core W ctr) = d.cache (gIdx core W ctr)
    exact QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr R M)

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The seedless state after caching a fresh digest. -/
theorem toB_cqH (d : HState core) (R : core.Y) (M : HmsgInput core) (y : Dig gp) (T : Finset core.W) :
    toB (cqH d R M y) T =
      ({ (toB d T).1 with cache := (toB d T).1.cache.cacheQuery (hIdx core R M) y }, (toB d T).2) := by
  simp [toB, cacheS_cqH]

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cacheS_cacheQuery_other (d : HState core) {t : (hashSpec core).Domain} (ht : NotHmsg core t)
    (u : (hashSpec core).Range t) :
    cacheS { d with cache := d.cache.cacheQuery t u } = (cacheS d).cacheQuery t u := by
  apply QueryCache.ext
  intro t'
  by_cases h : t' = t
  · subst h
    rcases t' with (⟨pk, a, xs⟩ | ⟨R', pk, r, m⟩) | ⟨W, ctr⟩
    · rw [QueryCache.cacheQuery_self]
      exact QueryCache.cacheQuery_self _ _ _
    · exact absurd rfl (ht R' (pk, r, m))
    · rw [QueryCache.cacheQuery_self]
      exact QueryCache.cacheQuery_self _ _ _
  · rw [QueryCache.cacheQuery_of_ne _ _ h]
    rcases t' with (⟨pk, a, xs⟩ | ⟨R', pk, r, m⟩) | ⟨W, ctr⟩
    · exact QueryCache.cacheQuery_of_ne _ _ h
    · show visDig _ R' (pk, r, m) = visDig d R' (pk, r, m)
      rw [visDig_eq, visDig_eq]
      simp only
      rw [QueryCache.cacheQuery_of_ne _ _ (ht R' (pk, r, m)).symm]
    · exact QueryCache.cacheQuery_of_ne _ _ h

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The seedless state after a non-`H_msg` cache update. -/
theorem toB_cacheQuery_other (d : HState core) {t : (hashSpec core).Domain} (ht : NotHmsg core t)
    (u : (hashSpec core).Range t) (T : Finset core.W) :
    toB { d with cache := d.cache.cacheQuery t u } T =
      ({ (toB d T).1 with cache := (toB d T).1.cache.cacheQuery t u }, (toB d T).2) := by
  simp [toB, cacheS_cacheQuery_other d ht u]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Exposing a hidden point at an unused key. -/
theorem visDig_setKey_self (d : HState core) {i : ℕ} {p : HPt gp core} (hp : d.pts[i]? = some p)
    (_hh : p.hidden) (R : core.Y) (hvis : visDig d R p.M = none) :
    visDig { d with pts := setKey d.pts i R } R p.M = some p.y := by
  rw [visDig_eq] at hvis ⊢
  simp only
  rcases hc : d.cache (hIdx core R p.M) with _ | y'
  · rw [hc] at hvis
    simp only [Option.map_eq_none_iff, List.find?_eq_none] at hvis
    have hilt : i < d.pts.length := by rw [List.getElem?_eq_some_iff] at hp; exact hp.1
    have hget : (setKey d.pts i R)[i]? = some { p with key := some R } := by
      simp [setKey,hp]
    rw [show (setKey d.pts i R).find? (keyPred R p.M) = some { p with key := some R } from ?_]
    · rfl
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [keyPred], i, by simpa [setKey, List.length_modify] using hilt, ?_, fun i' hi' => ?_⟩
    · rw [List.getElem?_eq_some_iff] at hget
      obtain ⟨_, hget⟩ := hget
      exact hget
    · simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
      have hi'lt : i' < d.pts.length := by omega
      have hel : (setKey d.pts i R)[i']'(by simp [setKey, List.length_modify]; omega) =
          d.pts[i']'hi'lt := by
        simp only [setKey, List.getElem_modify, ite_eq_right (Ne.symm (ne_of_lt hi'))]
      rw [hel]
      simpa using hvis d.pts[i'] (List.getElem_mem hi'lt)
  · rw [hc] at hvis; cases hvis

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_setKey_ne (d : HState core) {i : ℕ} {p : HPt gp core} (hp : d.pts[i]? = some p)
    (hh : p.hidden) (R : core.Y) {R' : core.Y} {M' : HmsgInput core} (hne : (R', M') ≠ (R, p.M)) :
    visDig { d with pts := setKey d.pts i R } R' M' = visDig d R' M' := by
  rw [visDig_eq, visDig_eq]
  simp only
  rcases d.cache (hIdx core R' M') with _ | y'
  · rw [find?_map_congr HPt.y (keyPred R' M') d.pts _ (by simp [setKey, List.length_modify])]
    intro k a a' ha ha'
    simp only [setKey, List.getElem?_modify, ha] at ha'
    by_cases hk : i = k
    · subst hk
      rw [hp] at ha
      obtain rfl := Option.some_injective _ ha
      simp only [ite_true, Functor.map, Option.map_some, Option.some.injEq] at ha'
      subst ha'
      refine ⟨?_, rfl⟩
      simp only [HPt.hidden] at hh
      simp only [keyPred, hh]
      by_cases hRR : R = R'
      · subst hRR
        have : ¬ p.M = M' := fun h => hne (by simp [h])
        simp [this]
      · simp [hRR]
    · simp only [ite_eq_right hk, Functor.map, Option.map_some, Option.some.injEq] at ha'
      subst ha'
      exact ⟨rfl, rfl⟩
  · rfl

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cacheS_setKey (d : HState core) {i : ℕ} {p : HPt gp core} (hp : d.pts[i]? = some p)
    (hh : p.hidden) (R : core.Y) (hvis : visDig d R p.M = none) :
    cacheS { d with pts := setKey d.pts i R } = (cacheS d).cacheQuery (hIdx core R p.M) p.y := by
  apply QueryCache.ext
  intro t
  rcases t with (⟨pk, a, xs⟩ | ⟨R', pk, r, m⟩) | ⟨W, ctr⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp [hIdx])]; rfl
  · show visDig _ R' (pk, r, m) = ((cacheS d).cacheQuery (hIdx core R p.M) p.y) (hIdx core R' (pk, r, m))
    by_cases h : (R', (pk, r, m)) = (R, p.M)
    · obtain ⟨rfl, hM⟩ := Prod.mk.inj h
      rw [hM, visDig_setKey_self d hp hh R' hvis, QueryCache.cacheQuery_self]
    · rw [visDig_setKey_ne d hp hh R h, QueryCache.cacheQuery_of_ne _ _ fun h' => h ((hIdx_inj core).1 h')]
      rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr R _)]; rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- A new point with a known unused key. -/
theorem visDig_append_some (d : HState core) (M : HmsgInput core) (y : Dig gp) (R : core.Y)
    (hvis : visDig d R M = none) :
    visDig { d with pts := d.pts ++ [⟨M, y, some R⟩] } R M = some y := by
  rw [visDig_eq] at hvis ⊢
  simp only
  rcases hc : d.cache (hIdx core R M) with _ | y'
  · rw [hc] at hvis
    simp only [Option.map_eq_none_iff] at hvis
    rw [List.find?_append, hvis, Option.none_or, List.find?_cons_of_pos (by simp [keyPred])]
    rfl
  · rw [hc] at hvis; cases hvis

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem visDig_append_ne (d : HState core) (M : HmsgInput core) (y : Dig gp) (k : Option core.Y)
    {R' : core.Y} {M' : HmsgInput core} (hne : ∀ R, k = some R → (R', M') ≠ (R, M)) :
    visDig { d with pts := d.pts ++ [⟨M, y, k⟩] } R' M' = visDig d R' M' := by
  rw [visDig_eq, visDig_eq]
  simp only
  rcases d.cache (hIdx core R' M') with _ | y'
  · rw [List.find?_append, List.find?_cons_of_neg, List.find?_nil, Option.or_none]
    simp only [keyPred, decide_eq_true_eq, not_and]
    intro hk hM
    exact hne R' hk (by simp [hM])
  · rfl

omit [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cacheS_append_some (d : HState core) (M : HmsgInput core) (y : Dig gp) (R : core.Y)
    (hvis : visDig d R M = none) :
    cacheS { d with pts := d.pts ++ [⟨M, y, some R⟩] } = (cacheS d).cacheQuery (hIdx core R M) y := by
  apply QueryCache.ext
  intro t
  rcases t with (⟨pk, a, xs⟩ | ⟨R', pk, r, m⟩) | ⟨W, ctr⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp [hIdx])]; rfl
  · show visDig _ R' (pk, r, m) = ((cacheS d).cacheQuery (hIdx core R M) y) (hIdx core R' (pk, r, m))
    by_cases h : (R', (pk, r, m)) = (R, M)
    · obtain ⟨rfl, hM⟩ := Prod.mk.inj h
      rw [hM, visDig_append_some d M y R' hvis, QueryCache.cacheQuery_self]
    · rw [visDig_append_ne d M y (some R) (fun R₀ hR₀ => by
          rw [← Option.some_injective _ hR₀]; exact h),
        QueryCache.cacheQuery_of_ne _ _ fun h' => h ((hIdx_inj core).1 h')]
      rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ (gIdx_ne_hIdx core W ctr R M)]; rfl

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem cacheS_append_none (d : HState core) (M : HmsgInput core) (y : Dig gp) :
    cacheS { d with pts := d.pts ++ [⟨M, y, none⟩] } = cacheS d :=
  cacheS_congr (fun R' M' => visDig_append_ne d M y none (fun _ h => by cases h)) (fun _ _ => rfl)

/-! ### The fills -/

/-- Assign the keys of an injection into `A` of `h` items to the hidden points of `M`. -/
noncomputable def fillWith (A : Finset core.Y) (h : ℕ) (d : HState core) (M : HmsgInput core) :
    ProbComp (HState core) := do
  let κ ← assignF A h
  pure (setKeysM d M (extK κ))

/-- Assign the hidden points of `M` a uniform injection into its unused keys. -/
noncomputable def fillMsg (M : HmsgInput core) (d : HState core) : ProbComp (HState core) :=
  fillWith (unusedKeys d M) (hlen d M) d M

/-- Fill the messages of a list in turn. -/
noncomputable def fillAll : List (HmsgInput core) → HState core → ProbComp (HState core)
  | [], d => pure d
  | M :: L, d => fillMsg M d >>= fillAll L

/-- The messages with hidden points. -/
def hmsgs (d : HState core) : List (HmsgInput core) :=
  ((d.pts.filter fun p => decide p.hidden).map HPt.M).dedup

/-- Assign all hidden keys. -/
noncomputable def fillHidden (d : HState core) : ProbComp (HState core) := fillAll (hmsgs d) d

/-- The kernel with the target seeds fixed. -/
noncomputable def ResT (T : Finset core.W) (d : HState core) : ProbComp (BState core) :=
  (fun d₁ => toB d₁ T) <$> fillHidden d

/-- **The kernel.** -/
noncomputable def Res (d : HState core) : ProbComp (BState core) := do
  let κs ← assignF (Finset.univ \ d.gseeds) d.tcount
  ResT (used κs) d

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem fillWith_local {M : HmsgInput core} {u : HState core → HState core} (hu : MLocal M u)
    (A : Finset core.Y) (h : ℕ) (d : HState core) {M' : HmsgInput core} (hne : M' ≠ M) :
    fillWith A h (u d) M' = u <$> fillWith A h d M' := by
  unfold fillWith
  rw [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun κ => ?_
  simp only [pure_bind, Function.comp_apply]
  rw [hu.keys d M' (extK κ) hne]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- **A fill of `M'` commutes with an `M`-local update.** -/
theorem fillMsg_local {M : HmsgInput core} {u : HState core → HState core} (hu : MLocal M u)
    (d : HState core) {M' : HmsgInput core} (hne : M' ≠ M) :
    fillMsg M' (u d) = u <$> fillMsg M' d := by
  unfold fillMsg
  rw [hu.unused d M' hne, hu.hlen d hne]
  exact fillWith_local hu _ _ d hne

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem fillAll_local {M : HmsgInput core} {u : HState core → HState core} (hu : MLocal M u) :
    ∀ (L : List (HmsgInput core)), M ∉ L → ∀ d, fillAll L (u d) = u <$> fillAll L d
  | [], _, d => by simp [fillAll]
  | M'' :: L, hM, d => by
      have hne : M'' ≠ M := fun h => hM (h ▸ List.mem_cons_self)
      have hL : M ∉ L := fun h => hM (List.mem_cons_of_mem _ h)
      simp only [fillAll]
      rw [fillMsg_local hu d hne, bind_map_left, map_bind]
      exact bind_congr fun d₁ => fillAll_local hu L hL d₁

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- The support of a fill: the other messages' parts are unchanged. -/
theorem support_fillMsg_unused (M M' : HmsgInput core) (hne : M' ≠ M) (d d₁ : HState core)
    (h : d₁ ∈ support (fillMsg M d)) :
    unusedKeys d₁ M' = unusedKeys d M' ∧ hiddenIdx d₁.pts M' = hiddenIdx d.pts M' := by
  unfold fillMsg fillWith at h
  obtain ⟨κ, -, h⟩ := (mem_support_bind_iff _ _ _).1 h
  rw [mem_support_pure_iff] at h
  subst h
  exact ⟨unusedKeys_setKeysM_ne d hne _, hiddenIdx_setKeysM_ne d hne _⟩

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem support_fillAll_unused {M : HmsgInput core} {u : HState core → HState core} (hu : MLocal M u) :
    ∀ (L : List (HmsgInput core)), M ∉ L → ∀ (d d₀ : HState core), d₀ ∈ support (fillAll L d) →
      unusedKeys (u d₀) M = unusedKeys (u d) M ∧ hiddenIdx (u d₀).pts M = hiddenIdx (u d).pts M
  | [], _, d, d₀, h => by
      simp only [fillAll, support_pure, Set.mem_singleton_iff] at h
      subst h; exact ⟨rfl, rfl⟩
  | M'' :: L, hM, d, d₀, h => by
      have hne : M'' ≠ M := fun h => hM (h ▸ List.mem_cons_self)
      have hL : M ∉ L := fun h => hM (List.mem_cons_of_mem _ h)
      simp only [fillAll] at h
      obtain ⟨d₁, hd₁, h⟩ := (mem_support_bind_iff _ _ _).1 h
      obtain ⟨h1, h2⟩ := support_fillAll_unused hu L hL d₁ d₀ h
      -- `d₁` is `d` with `M''`'s keys set
      unfold fillMsg fillWith at hd₁
      obtain ⟨κ, -, hd₁⟩ := (mem_support_bind_iff _ _ _).1 hd₁
      rw [mem_support_pure_iff] at hd₁
      subst hd₁
      rw [h1, h2, ← hu.keys d M'' (extK κ) hne, unusedKeys_setKeysM_ne (u d) (Ne.symm hne),
        hiddenIdx_setKeysM_ne (u d) (Ne.symm hne)]
      exact ⟨rfl, rfl⟩

/-- Two independent samples commute. -/
theorem probOutput_bind_comm {α β γ : Type} (a : ProbComp α) (b : ProbComp β) (f : α → β → ProbComp γ)
    (z : γ) :
    Pr{let w ← a >>= fun x => b >>= fun y => f x y}[w = z] = Pr{let w ← b >>= fun y => a >>= fun x => f x y}[w = z] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => by ring

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A fill of a message without hidden points does nothing. -/
theorem fillMsg_pure (M : HmsgInput core) (d : HState core) (h : hlen d M = 0) :
    fillMsg M d = pure d := by
  have h' : hiddenIdx d.pts M = [] := List.length_eq_zero_iff.1 h
  unfold fillMsg
  rw [h]
  unfold fillWith
  simp only [assignF, pure_bind, setKeysM, h', setKeys_nil]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
theorem support_fillMsg_local {M : HmsgInput core} {u : HState core → HState core} (hu : MLocal M u)
    {M'' : HmsgInput core} (hne : M'' ≠ M) (d d₂ : HState core) (h : d₂ ∈ support (fillMsg M'' d)) :
    unusedKeys (u d₂) M = unusedKeys (u d) M ∧ hlen (u d₂) M = hlen (u d) M := by
  unfold fillMsg fillWith at h
  obtain ⟨κ, -, h⟩ := (mem_support_bind_iff _ _ _).1 h
  rw [mem_support_pure_iff] at h
  subst h
  rw [← hu.keys d M'' (extK κ) hne]
  refine ⟨unusedKeys_setKeysM_ne (u d) (Ne.symm hne) _, ?_⟩
  show (hiddenIdx (setKeysM (u d) M'' (extK κ)).pts M).length = (hiddenIdx (u d).pts M).length
  rw [hiddenIdx_setKeysM_ne (u d) (Ne.symm hne)]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- Two fills of different messages commute (in law). -/
theorem probOutput_fillMsg_fillMsg_comm {γ : Type} {x y : HmsgInput core} (hne : x ≠ y)
    (d : HState core) (g : HState core → ProbComp γ) (z : γ) :
    Pr{let w ← fillMsg y d >>= fun d₁ => fillMsg x d₁ >>= g}[w = z] =
      Pr{let w ← fillMsg x d >>= fun d₁ => fillMsg y d₁ >>= g}[w = z] := by
  have key : ∀ (a b : HmsgInput core), a ≠ b →
      (fillMsg b d >>= fun d₁ => fillMsg a d₁ >>= g) =
        (assignF (unusedKeys d b) (hlen d b) >>= fun κ => assignF (unusedKeys d a) (hlen d a) >>=
          fun κ' => g (setKeysM (setKeysM d a (extK κ')) b (extK κ))) := by
    intro a b hab
    conv_lhs => rw [fillMsg]; unfold fillWith
    rw [bind_assoc]
    refine bind_congr fun κ => ?_
    rw [pure_bind, fillMsg_local (MLocal.setKeysM b (extK κ)) d hab, bind_map_left]
    unfold fillMsg fillWith
    rw [bind_assoc]
    refine bind_congr fun κ' => ?_
    rw [pure_bind]
  rw [key x y hne, key y x (Ne.symm hne), probOutput_bind_comm]
  simp only [OracleComp.prEvent_bind_eq_tsum]
  refine tsum_congr fun κ' => ?_
  congr 1
  refine tsum_congr fun κ => ?_
  rw [setKeysM_comm d (Ne.symm hne)]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A fill of `M` (after an `M`-local update) commutes past the fills of other messages. -/
theorem probOutput_fillMsg_swap {M : HmsgInput core} {u : HState core → HState core} (hu : MLocal M u) :
    ∀ (L : List (HmsgInput core)), M ∉ L → ∀ (d : HState core) (z : HState core),
      Pr{let x ← fillMsg M (u d) >>= fillAll L}[x = z] = Pr{let x ← fillAll L d >>= fun d₀ => fillMsg M (u d₀)}[x = z]
  | [], _, d, z => by simp [fillAll]
  | M'' :: L, hM, d, z => by
      have hne : M'' ≠ M := fun h => hM (h ▸ List.mem_cons_self)
      have hL : M ∉ L := fun h => hM (List.mem_cons_of_mem _ h)
      simp only [fillAll]
      -- unfold the first fill and commute it with the fill of `M''`
      have hL1 : (fillMsg M (u d) >>= fun d₁ => fillMsg M'' d₁ >>= fillAll L) =
          (assignF (unusedKeys (u d) M) (hlen (u d) M) >>= fun κ => fillMsg M'' d >>= fun d₂ =>
            fillAll L (setKeysM (u d₂) M (extK κ))) := by
        conv_lhs => rw [fillMsg]; unfold fillWith
        rw [bind_assoc]
        refine bind_congr fun κ => ?_
        rw [pure_bind, fillMsg_local ((MLocal.setKeysM M (extK κ)).comp hu) d hne, bind_map_left]
      rw [bind_assoc, hL1, probOutput_bind_comm]
      simp only [OracleComp.prEvent_bind_eq_tsum]
      refine tsum_congr fun d₂ => ?_
      by_cases hd₂ : d₂ ∈ support (fillMsg M'' d)
      · congr 1
        obtain ⟨h1, h2⟩ := support_fillMsg_local hu hne d d₂ hd₂
        have : (assignF (unusedKeys (u d) M) (hlen (u d) M) >>= fun κ =>
            fillAll L (setKeysM (u d₂) M (extK κ))) = fillMsg M (u d₂) >>= fillAll L := by
          unfold fillMsg fillWith
          rw [h1, h2, bind_assoc]
          exact bind_congr fun κ => by rw [pure_bind]
        rw [← OracleComp.prEvent_bind_eq_tsum, this, probOutput_fillMsg_swap hu L hL d₂ z,
          OracleComp.prEvent_bind_eq_tsum]
      · rw [prEvent_eq_zero_of_not_mem_support _ hd₂, zero_mul, zero_mul]

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- The law of `fillAll` only depends on the list up to permutation. -/
theorem probOutput_fillAll_perm {L L' : List (HmsgInput core)} (hp : L.Perm L') :
    ∀ (d z : HState core), Pr{let x ← fillAll L d}[x = z] = Pr{let x ← fillAll L' d}[x = z] := by
  induction hp with
  | nil => intro d z; rfl
  | cons x _ ih =>
      intro d z
      simp only [fillAll, OracleComp.prEvent_bind_eq_tsum]
      exact tsum_congr fun d₁ => by rw [ih d₁ z]
  | swap x y l =>
      intro d z
      by_cases hxy : x = y
      · subst hxy; rfl
      · simp only [fillAll]
        rw [← bind_assoc, ← bind_assoc, bind_assoc, bind_assoc]
        exact probOutput_fillMsg_fillMsg_comm hxy d (fillAll l) z
  | «trans» _ _ ih1 ih2 => intro d z; rw [ih1 d z, ih2 d z]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem mem_hmsgs (d : HState core) (M : HmsgInput core) : M ∈ hmsgs d ↔ hlen d M ≠ 0 := by
  unfold hmsgs
  rw [List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [List.mem_filter] at hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp.1
    intro h0
    have := List.length_eq_zero_iff.1 h0
    have hmem : i ∈ hiddenIdx d.pts p.M :=
      (mem_hiddenIdx d.pts p.M i).2 ⟨p, hi, rfl, by simpa using hp.2⟩
    rw [this] at hmem
    exact List.not_mem_nil hmem
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, i ∈ hiddenIdx d.pts M := by
      rcases hl : hiddenIdx d.pts M with _ | ⟨i, l⟩
      · exact absurd (show (hiddenIdx d.pts M).length = 0 by rw [hl]; rfl) h
      · exact ⟨i, List.mem_cons_self⟩
    obtain ⟨p, hp, hM, hh⟩ := (mem_hiddenIdx d.pts M i).1 hi
    exact ⟨p, List.mem_filter.2 ⟨List.mem_iff_getElem?.2 ⟨i, hp⟩, by simpa using hh⟩, hM⟩

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hmsgs_nodup (d : HState core) : (hmsgs d).Nodup := List.nodup_dedup _

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- **Decomposing the hidden-key kernel at a message.** After an `M`-local update `u`, filling
all hidden points has the law: fill the other messages (of the original state), then fill `M`
after `u`. -/
theorem probOutput_fillHidden_decomp {M : HmsgInput core} {u : HState core → HState core}
    (hu : MLocal M u) (d z : HState core) :
    Pr{let x ← fillHidden (u d)}[x = z] =
      ∑' d₀, Pr{let x ← fillAll ((hmsgs d).erase M) d}[x = d₀] * Pr{let x ← fillMsg M (u d₀)}[x = z] := by
  set L₀ := (hmsgs d).erase M with hL₀
  have hL₀nd : L₀.Nodup := (hmsgs_nodup d).erase M
  have hML₀ : M ∉ L₀ := fun h => (List.Nodup.not_mem_erase (hmsgs_nodup d)) h
  have hmemL₀ : ∀ M', M' ≠ M → (M' ∈ L₀ ↔ hlen d M' ≠ 0) := fun M' hM' => by
    rw [hL₀, List.mem_erase_of_ne hM', mem_hmsgs]
  have hmem' : ∀ M', M' ≠ M → (M' ∈ (hmsgs (u d)).erase M ↔ M' ∈ L₀) := fun M' hM' => by
    rw [hmemL₀ M' hM', List.mem_erase_of_ne hM', mem_hmsgs, hu.hlen d hM']
  have hperm : ((hmsgs (u d)).erase M).Perm L₀ := by
    rw [List.perm_ext_iff_of_nodup ((hmsgs_nodup _).erase M) hL₀nd]
    intro M'
    by_cases hM' : M' = M
    · subst hM'
      simp [List.Nodup.not_mem_erase (hmsgs_nodup _), hML₀]
    · exact hmem' M' hM'
  unfold fillHidden
  by_cases hM : M ∈ hmsgs (u d)
  · have h1 : (hmsgs (u d)).Perm (M :: L₀) :=
      (List.perm_cons_erase hM).trans (List.Perm.cons M hperm)
    rw [probOutput_fillAll_perm h1]
    simp only [fillAll]
    rw [probOutput_fillMsg_swap hu L₀ hML₀ d z, OracleComp.prEvent_bind_eq_tsum]
  · have h1 : (hmsgs (u d)).Perm L₀ := by
      rw [List.erase_of_not_mem hM] at hperm
      exact hperm
    rw [probOutput_fillAll_perm h1, fillAll_local hu L₀ hML₀ d, map_eq_pure_bind u (fillAll L₀ d),
      OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun d₀ => ?_
    by_cases hd₀ : d₀ ∈ support (fillAll L₀ d)
    · congr 1
      have h0 : hlen (u d₀) M = 0 := by
        have := (support_fillAll_unused hu L₀ hML₀ d d₀ hd₀).2
        show (hiddenIdx (u d₀).pts M).length = 0
        rw [this]
        have := (mem_hmsgs (u d) M).not.1 hM
        simpa [hlen] using this
      rw [fillMsg_pure M (u d₀) h0]
    · rw [prEvent_eq_zero_of_not_mem_support _ hd₀, zero_mul, zero_mul]

/-! ### The initial state -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hmsgs_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    hmsgs (initH core Prep₀) = [] := rfl

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem cacheS_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    cacheS (initH core Prep₀) = ∅ := by
  apply QueryCache.ext
  intro t
  rcases t with (⟨pk, a, xs⟩ | ⟨R', pk, r, m⟩) | ⟨W, ctr⟩
  · rfl
  · show visDig (initH core Prep₀) R' (pk, r, m) = none
    rfl
  · rfl

omit [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- The kernel on the initial state is deterministic. -/
theorem Res_initH (Prep₀ : ITSRGRC.Prepared (Inst gp) gp.params.B) :
    Res (initH core Prep₀) = pure (initB core Prep₀) := by
  unfold Res ResT fillHidden
  rw [hmsgs_initH]
  have h0 : (initH core Prep₀).tcount = 0 := rfl
  rw [h0]
  simp only [assignF, fillAll, pure_bind, map_pure]
  congr 1
  simp only [toB, initB, init]
  rw [cacheS_initH]
  simp [initH, used]

end SphincsG.ITSR.ITSRGRC.Proof.Union
