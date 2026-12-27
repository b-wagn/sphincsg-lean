import SphincsG.ITSR.ITSRGRC.Proof.Union.PotSteps

/-!
# The step inequalities of the hidden-key potential, II: the grinding loop

The `Target` query of the hidden-key game: the seed coin (bad or not), then `L` attempts. One
attempt draws a uniform randomizer `R`; the pair `(R, M)` is visible (landing on a visible entry),
a hidden point of `M` (landing on a hidden entry, with probability `1/n` each by the lookup law),
or fresh. A hit records the entry (`TableHit`'s landing lemmas, or the martingale step for a
fresh digest); a fresh miss creates a hidden point of weight `ewIn`, paid by the hidden reserve.
Averaging over `R`, every entry of the message is landed on with probability `1/|Y|`, and the
binomial inequality absorbs the landing increases into the next attempt's landing weight.
-/

open OracleComp OracleSpec SLHDSA ENNReal Finset

namespace SphincsG.ITSR.ITSRGRC.Proof.Union

open SphincsG.ITSR.ITSRGRC.Proof

variable {gp : ValidatedParams} {core : CorePrimitives gp.params.toParams} [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] [Fintype core.Y]
  [Fintype core.W]

/-! ### The inner potentials -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ΦinH_seeds (f : ℕ) (b : Budget) (d : HState core) (G : Finset core.W) (n : ℕ) :
    ΦinH f b { d with gseeds := G, tcount := n } = ΦinH f b d := rfl

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The outer potential is below the inner potential with any number of attempts left. -/
theorem ΦH_le_ΦinH (f : ℕ) (b : Budget) (d : HState core) : ΦH b d ≤ ΦinH f b d := by
  unfold ΦH ΦinH
  split_ifs with hb hfin
  · exact le_rfl
  · unfold ΦEH ΦinEH
    have hw : wgt core b ≤ wgtIn core f b := by
      rw [← wgtIn_zero]; exact wgtIn_mono core (Nat.zero_le f) b
    have hF : Fcnt gp b ≤ Fat gp f b := by unfold Fcnt Fat; omega
    have hew := ew_le_ewIn b d hfin
    refine pieces_mono (wt_mono hew d) _ _ hw (Nat.le_succ _) hF ?_
    unfold resv resvIn
    refine add_le_add le_rfl (mul_le_mul' (le_add_left le_rfl) hew)
  · exact le_rfl

/-- The bound on one attempt: the pieces at `F + 1` future entries and the reserve enlarged by
one hidden weight. -/
noncomputable def ΨH (f : ℕ) (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) :
    ℝ≥0∞ :=
  pieces (wt (ewIn b d hfin) d) (tbl d) (ents d hfin) (wgtIn core f b) (nDraws gp b + 1)
    (Fat gp f b + 1) (resvIn gp f b (ewIn b d hfin) + ewIn b d hfin)

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem ΦinEH_le_ΨH (f : ℕ) (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) :
    ΦinEH f b d hfin ≤ ΨH f b d hfin :=
  pieces_mono (fun _ => le_rfl) _ _ le_rfl le_rfl (Nat.le_succ _) le_self_add

/-- The landing increase of an entry inside the loop. -/
noncomputable def DH (f : ℕ) (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite)
    (c' : Ent gp core) : ℝ≥0∞ :=
  DW (wt (ewIn b d hfin) d) (tbl d) (ents d hfin) (wgtIn core f b) (nDraws gp b + 1) (Fat gp f b + 1) c' +
    (resvIn gp f b (ewIn b d hfin) + ewIn b d hfin) *
      DI (tbl d) (ents d hfin) (wgtIn core f b) (nDraws gp b + 1) (Fat gp f b + 1) c'

omit [SampleableType (Bytes gp.params.m)] in
theorem resvIn_succ (f : ℕ) (b : Budget) (e : ℝ≥0∞) : resvIn gp (f + 1) b e = resvIn gp f b e + e := by
  unfold resvIn; push_cast; ring

omit [SampleableType (Bytes gp.params.m)] in
theorem Fat_succ (f : ℕ) (b : Budget) : Fat gp (f + 1) b = Fat gp f b + 1 := by unfold Fat; omega

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- **The binomial inequality at the level of the inner potential.** -/
theorem ΨH_add_le (f : ℕ) (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite) :
    ΨH f b d hfin + (cardY core)⁻¹ * ∑ c' ∈ ents d hfin, DH f b d hfin c' ≤ ΦinEH (f + 1) b d hfin := by
  unfold ΨH ΦinEH DH pieces
  rw [Fat_succ, resvIn_succ, wgtIn_succ]
  set ω := wt (ewIn b d hfin) d
  set T := tbl d
  set E := ents d hfin
  set w := wgtIn core f b
  set n := nDraws gp b + 1
  set F := Fat gp f b + 1
  set G := resvIn gp f b (ewIn b d hfin) + ewIn b d hfin
  set ε := (cardY core)⁻¹
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  calc wsum ω T E w n F + G * avgAT T E w n F + (ε * ∑ c' ∈ E, DW ω T E w n F c' +
        ε * (G * ∑ c' ∈ E, DI T E w n F c'))
      = (wsum ω T E w n F + ε * ∑ c' ∈ E, DW ω T E w n F c') +
        G * (avgAT T E w n F + ε * ∑ c' ∈ E, DI T E w n F c') := by ring
    _ ≤ wsum ω T E (w + ε) n F + G * avgAT T E (w + ε) n F :=
        add_le_add (wsum_add_DW_le ω T E w ε n F)
          (mul_le_mul_of_nonneg_left (avgAT_add_DI_le T E w ε n F) zero_le)

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The inner potential at `L` attempts is below the potential before the query. -/
theorem ΦinH_L_le (b : Budget) (d : HState core) : ΦinH gp.params.L b d ≤ ΦH (b + (0, 0, 0, 1)) d := by
  unfold ΦinH ΦH
  split_ifs with hb hfin
  · exact le_rfl
  · unfold ΦinEH ΦEH
    rw [wgt_add_target, nDraws_add_target, Fcnt_add_target]
    have hew : ewIn b d hfin = ew (b + (0, 0, 0, 1)) d hfin := by
      unfold ewIn ew
      obtain ⟨b1, b2, b3, b4⟩ := b
      simp [Budget.hmsg]
    have hres : resvIn gp gp.params.L b (ewIn b d hfin) = resv gp (b + (0, 0, 0, 1)) (ewIn b d hfin) := by
      unfold resvIn resv
      obtain ⟨b1, b2, b3, b4⟩ := b
      simp only [Budget.hmsg, Budget.target, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
      ring
    rw [hres, hew]
  · exact le_rfl

/-! ### The visible entries -/

open Classical in
/-- The entry visible at `(R, M)`, if any. -/
noncomputable def landedEnt (d : HState core) (M : HmsgInput core) (R : core.Y) : Option (Ent gp core) :=
  match d.cache (hIdx core R M) with
  | some _ => some (.inl (R, M))
  | none =>
      if h : ∃ j, ∃ p : HPt gp core, d.pts[j]? = some p ∧ p.key = some R ∧ p.M = M then
        some (.inr (Classical.choose h))
      else none

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem landedEnt_eq_none_iff (d : HState core) (M : HmsgInput core) (R : core.Y) :
    landedEnt d M R = none ↔ visDig d R M = none := by
  unfold landedEnt
  rw [visDig_eq_none_iff]
  rcases hc : d.cache (hIdx core R M) with _ | y
  · simp only [true_and]
    split_ifs with h
    · simp only [false_iff, not_forall, not_not]
      obtain ⟨j, p, hp, hk, hM⟩ := h
      exact ⟨p, List.mem_of_getElem? hp, hk, hM⟩
    · simp only [true_iff]
      intro p hp ⟨hk, hM⟩
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
      exact h ⟨j, p, hj, hk, hM⟩
  · simp

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- A visible pair's entry: its digest, membership, and the table after a hit on it. -/
theorem landedEnt_spec (d : HState core) (hI : PInv d) (hfin : (hmsgSet core d.cache).Finite)
    (M : HmsgInput core) (R : core.Y) {y : Dig gp} (hv : visDig d R M = some y) :
    ∃ c' ∈ ents d hfin, landedEnt d M R = some c' ∧ (tbl d).dig c' = some y ∧
      ¬ isHid d c' ∧
      (∀ (i : Fin gp.params.B) (I' : Inst gp),
        tbl { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, y)] } =
          (tbl d).hit (R, M, y) i I' c') ∧
      ((tbl d).Fresh c' y ↔ (R, M, y) ∉ d.Q) := by
  rcases hc : d.cache (hIdx core R M) with _ | y'
  · obtain ⟨-, hex⟩ := ((visDig_eq_some_iff hI.keyInj R M y).1 hv).resolve_left (by simp [hc])
    obtain ⟨p, hp, hk, hM, hy⟩ := hex
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
    have h : ∃ j, ∃ p : HPt gp core, d.pts[j]? = some p ∧ p.key = some R ∧ p.M = M := ⟨j, p, hj, hk, hM⟩
    obtain ⟨q, hq, hqk, hqM⟩ := Classical.choose_spec h
    have hjq : Classical.choose h = j := hI.key_inj _ _ q p R hq hj hqk hk (hqM.trans hM.symm)
    rw [hjq] at hq
    have hpq : p = q := Option.some_injective _ (hj.symm.trans hq)
    subst hpq
    subst hy
    refine ⟨.inr j, (inr_mem_ents d hfin j).2 (List.getElem?_eq_some_iff.1 hj).1, ?_, ?_, ?_, ?_, ?_⟩
    · unfold landedEnt; rw [hc]; simp only; rw [dite_eq_left h, hjq]
    · simp [tbl_dig, digOf, hj]
    · rintro ⟨q', hq', hk'⟩
      rw [hj] at hq'
      obtain rfl := Option.some_injective _ hq'
      rw [hk] at hk'; cases hk'
    · intro i I'
      exact tbl_hit_exposed d hI hc hj hk hM i I'
    · show recOf d (.inr j) p.y = false ↔ _
      rw [← Bool.not_eq_true, recOf_inr_iff]
      simp only [hj, Option.some.injEq, exists_eq_left', true_and, hk,hM]
  · have hy : y' = y := by
      have := visDig_of_cache hc
      rw [hv] at this
      exact (Option.some_injective _ this).symm
    subst hy
    refine ⟨.inl (R, M), (inl_mem_ents d hfin (R, M)).2 (by simp [hc]), ?_, ?_, isHid_inl d _, ?_, ?_⟩
    · unfold landedEnt; rw [hc]
    · simp [tbl_dig, digOf, hc]
    · intro i I'
      exact tbl_hit_pair d hI hc i I'
    · show recOf d (.inl (R, M)) y' = false ↔ _
      rw [← Bool.not_eq_true, recOf_inl_iff]
      simp [hc]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The visible entry determines the key. -/
theorem landedEnt_inj (d : HState core) (M : HmsgInput core) {R R' : core.Y}
    {c' : Ent gp core} (h : landedEnt d M R = some c') (h' : landedEnt d M R' = some c') : R = R' := by
  unfold landedEnt at h h'
  rcases hc : d.cache (hIdx core R M) with _ | y <;> rw [hc] at h <;>
    rcases hc' : d.cache (hIdx core R' M) with _ | y' <;> rw [hc'] at h'
  · dsimp only at h h'
    split_ifs at h h' with hex hex'
    simp only [Option.some.injEq] at h h'
    subst h
    simp only [Sum.inr.injEq] at h'
    obtain ⟨p, hp, hk, hM⟩ := Classical.choose_spec hex
    obtain ⟨p', hp', hk', hM'⟩ := Classical.choose_spec hex'
    rw [h', hp] at hp'
    obtain rfl := Option.some_injective _ hp'
    rw [hk] at hk'
    exact Option.some_injective _ hk'
  · dsimp only at h
    split_ifs at h with hex
    simp only [Option.some.injEq] at h h'
    subst h
    cases h'
  · dsimp only at h'
    split_ifs at h' with hex
    simp only [Option.some.injEq] at h h'
    subst h
    cases h'
  · simp only [Option.some.injEq] at h h'
    subst h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
    exact h'.1.symm

/-! ### One attempt with a fixed randomizer -/

/-- The attempt after the randomizer `R` is drawn. -/
noncomputable def afterA (M : HmsgInput core) (R : core.Y)
    (cont : StateT (HState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)))
    (r : Lookup gp core) :
    StateT (HState core) ProbComp (Option (ITSRGRC.Hit core.Y (Dig gp) (Inst gp) gp.params.B)) := do
  let d ← get
  match ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf r.dig) with
  | some i => recordH core M R r i
  | none => do
      match r with
      | .fresh y => set { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] }
      | _ => pure ()
      cont

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem attemptH_run (M : HmsgInput core) (cont) (d : HState core) :
    (attemptH core M cont).run d = ($ᵗ core.Y : ProbComp _) >>= fun R =>
      (lookupH core R M).run d >>= fun z => (afterA M R cont z.1).run z.2 := by
  unfold attemptH afterA
  simp only [StateT.run_bind, StateT.run_get, liftM_run_StateT', bind_assoc, pure_bind, liftM_self]
  refine bind_congr fun R => bind_congr fun z => ?_
  rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B z.2.Prep (instOf (Lookup.dig core z.1)) with _ | i
  · simp only
    rcases z with ⟨r, d'⟩
    rcases r <;> rfl
  · simp only

/-- The point list after a hit. -/
def hitPts (M : HmsgInput core) (R : core.Y) (r : Lookup gp core) (pts : List (HPt gp core)) :
    List (HPt gp core) :=
  match r with
  | .visible _ => pts
  | .hidden j _ => setKey pts j R
  | .fresh _ => pts ++ [(⟨M, r.dig, some R⟩ : HPt gp core)]

/-- The state after a hit on slot `i` refilled with `I'`. -/
def hitState (M : HmsgInput core) (R : core.Y) (r : Lookup gp core) (i : Fin gp.params.B) (I' : Inst gp)
    (d : HState core) : HState core :=
  { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, r.dig)], pts := hitPts M R r d.pts }

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The slot refill after a hit, as a map. -/
theorem recordH_run (M : HmsgInput core) (R : core.Y) (r : Lookup gp core) (i : Fin gp.params.B)
    (d : HState core) :
    (recordH core M R r i).run d = ($ᵗ Inst gp : ProbComp _) >>= fun I' =>
      pure (some (R, r.dig, i, I'), hitState M R r i I' d) := by
  unfold recordH hitState hitPts
  simp only [StateT.run_bind, liftM_run_StateT', StateT.run_modify, StateT.run_pure, bind_assoc,
    pure_bind, liftM_self]
  rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The exposure weight after a hit equals the inner exposure weight. -/
theorem ew_hit_eq (b : Budget) {d d' : HState core} (hfin : (hmsgSet core d.cache).Finite)
    (hfin' : (hmsgSet core d'.cache).Finite) (h : visCnt d' hfin' = visCnt d hfin + 1) :
    ew b d' hfin' = ewIn b d hfin := by
  unfold ew ewIn cY cap
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [Budget.hmsg, Budget.target, Prod.mk_add_mk, add_zero]
  rw [h]
  congr 3
  push_cast
  ring

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
theorem candTT_hlT_self (T : Table gp core) (c' : Ent gp core) (t) (i) (I') (E : Finset (Ent gp core))
    (hc' : T.dig c' = some t.2.2) (w : ℝ≥0∞) (n F : ℕ) :
    candTT (hlT T c' t i I') E w n F c' = 0 := by
  unfold candTT
  rw [powSum_congr fun S _ => gCT_hlT_self T c' t i I' hc' w n F S, powSum_zero_fun]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- A hidden entry is never recorded. -/
theorem fresh_of_hidden (d : HState core) {i : ℕ} {p : HPt gp core} (hp : d.pts[i]? = some p)
    (hk : p.key = none) (y : Dig gp) : (tbl d).Fresh (.inr i) y := by
  show recOf d (.inr i) y = false
  rw [← Bool.not_eq_true, recOf_inr_iff]
  rintro ⟨q, hq, -, R, hR, -⟩
  rw [hp] at hq
  obtain rfl := Option.some_injective _ hq
  rw [hk] at hR; cases hR

omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The weights after a hit on a recorded entry agree with the pre-hit weights except on the
entry, whose term vanishes. -/
theorem pieces_hit_le (ω : Ent gp core → ℝ≥0∞) (T : Table gp core) (E : Finset (Ent gp core)) (c' : Ent gp core)
    (t) (i) (I') (hc' : T.dig c' = some t.2.2) {ω' : Ent gp core → ℝ≥0∞}
    (hω : ∀ e ∈ E, e ≠ c' → ω' e = ω e) {w w' : ℝ≥0∞} (hw : w ≤ w') {n n' : ℕ} (hn : n ≤ n')
    {F F' : ℕ} (hF : F ≤ F') {G G' : ℝ≥0∞} (hG : G ≤ G') :
    pieces ω' (hlT T c' t i I') E w n F G ≤ pieces ω (hlT T c' t i I') E w' n' F' G' := by
  unfold pieces
  refine add_le_add ?_ (mul_le_mul' hG (avgAT_mono _ E hw hn hF))
  calc wsum ω' (hlT T c' t i I') E w n F ≤ wsum ω' (hlT T c' t i I') E w' n' F' :=
        wsum_mono ω' _ E hw hn hF
    _ = wsum ω (hlT T c' t i I') E w' n' F' := by
        unfold wsum
        refine Finset.sum_congr rfl fun e he => ?_
        by_cases hec : e = c'
        · subst hec; rw [candTT_hlT_self T e t i I' E hc', mul_zero, mul_zero]
        · rw [hω e he hec]

/-! ### Weights after a point is appended -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- Appending a point changes the weights only at the new entry. -/
theorem wt_append (ew : ℝ≥0∞) (d : HState core) (p : HPt gp core) :
    wt ew { d with pts := d.pts ++ [p] } =
      Function.update (wt ew d) (.inr d.pts.length) (if p.key = none then ew else 1) := by
  funext e
  rcases e with RM | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases hj : j = d.pts.length
    · subst hj
      rw [Function.update_self]
      unfold wt
      rw [if_congr (isHid_append_self d p) rfl rfl]
    · rw [Function.update_of_ne (by simpa using hj)]
      unfold wt
      by_cases hlt : j < d.pts.length
      · rw [if_congr (isHid_append_lt d p fun j' hj' => by cases hj'; exact hlt) rfl rfl]
      · have h1 : ¬ isHid { d with pts := d.pts ++ [p] } (.inr j) := by
          rintro ⟨q, hq, -⟩
          have : j < (d.pts ++ [p]).length := (List.getElem?_eq_some_iff.1 hq).1
          simp only [List.length_append, List.length_singleton] at this
          omega
        have h2 : ¬ isHid d (.inr j) := by
          rintro ⟨q, hq, -⟩
          exact hlt (List.getElem?_eq_some_iff.1 hq).1
        rw [ite_eq_right h1, ite_eq_right h2]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The weights depend on the points only. -/
theorem isHid_congr (d d' : HState core) (h : d'.pts = d.pts) (e : Ent gp core) :
    isHid d' e ↔ isHid d e := by
  rcases e with RM | j
  · exact Iff.rfl
  · show (∃ p, d'.pts[j]? = some p ∧ p.key = none) ↔ (∃ p, d.pts[j]? = some p ∧ p.key = none)
    rw [h]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem wt_congr (ew : ℝ≥0∞) (d d' : HState core) (h : d'.pts = d.pts) : wt ew d' = wt ew d := by
  funext e
  unfold wt
  rw [if_congr (isHid_congr d d' h e) rfl rfl]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem wsum_congr_ω {ω ω' : Ent gp core → ℝ≥0∞} (T : Table gp core) {E : Finset (Ent gp core)}
    (h : ∀ e ∈ E, ω e = ω' e) (w : ℝ≥0∞) (n F : ℕ) : wsum ω T E w n F = wsum ω' T E w n F := by
  unfold wsum
  exact Finset.sum_congr rfl fun e he => by rw [h e he]

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem hitValW_congr {ω ω' : Ent gp core → ℝ≥0∞} (T : Table gp core) (i : Fin gp.params.B)
    {E : Finset (Ent gp core)} (h : ∀ e ∈ E, ω e = ω' e) (G w : ℝ≥0∞) (n F : ℕ) (I' I₀ : Inst gp) (ℓ) :
    hitValW ω T i E G w n F I' I₀ ℓ = hitValW ω' T i E G w n F I' I₀ ℓ := by
  unfold hitValW
  congr 1
  exact Finset.sum_congr rfl fun e he => by rw [h e he]

/-! ### The hits, pointwise in the refill -/

section attempt

variable (f : ℕ) (b : Budget) (d : HState core) (hI : PInv d) (hb : d.bad = false)
  (hfin : (hmsgSet core d.cache).Finite) (M : HmsgInput core) (R : core.Y)

omit [SampleableType (Bytes gp.params.m)] in
/-- The reserve factor at budget `b` is below the inner reserve factor. -/
theorem resv_le_resvIn (e : ℝ≥0∞) : resv gp b e ≤ resvIn gp f b e := by
  unfold resv resvIn
  exact add_le_add le_rfl (mul_le_mul' (le_add_left le_rfl) le_rfl)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem wgt_le_wgtIn : wgt core b ≤ wgtIn core f b := by
  rw [← wgtIn_zero]; exact wgtIn_mono core (Nat.zero_le f) b

omit [SampleableType (Bytes gp.params.m)] in
theorem Fcnt_le_Fat : Fcnt gp b ≤ Fat gp f b := by unfold Fcnt Fat; omega

include hb hfin in
omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A hit on a visible entry `c'` (a cached pair or an exposed point): the pieces at the landed
table, with the hidden status unchanged. -/
theorem ΦH_hit_visible {y : Dig gp} {c' : Ent gp core}
    (htbl : ∀ (i : Fin gp.params.B) (I' : Inst gp),
      tbl { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, y)] } = (tbl d).hit (R, M, y) i I' c')
    (i : Fin gp.params.B) (I' : Inst gp) :
    ΦH b (hitState M R (.visible y) i I' d) ≤
      pieces (wt (ewIn b d hfin) d) (hlT (tbl d) c' (R, M, y) i I') (ents d hfin) (wgtIn core f b)
        (nDraws gp b) (Fat gp f b + 1) (resvIn gp f b (ewIn b d hfin) + ewIn b d hfin) := by
  have hst : hitState M R (.visible y) i I' d =
      { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, y)] } := rfl
  rw [hst]
  have hfin' : (hmsgSet core ({ d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, y)] } : HState core).cache).Finite :=
    hfin
  rw [ΦH_of_finite b (d := { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, y)] }) hb hfin']
  unfold ΦEH
  rw [htbl i I', ents_congr hfin hfin' rfl rfl]
  have hew : ew b { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, y)] } hfin' = ew b d hfin := rfl
  rw [hew]
  have hwt : wt (ew b d hfin) { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, y)] } =
      wt (ew b d hfin) d := rfl
  rw [hwt]
  refine pieces_mono (wt_mono (ew_le_ewIn b d hfin) d) _ _ (wgt_le_wgtIn f b) le_rfl
    ((Fcnt_le_Fat f b).trans (Nat.le_succ _)) ?_
  exact ((resv_mono le_rfl (ew_le_ewIn b d hfin)).trans (resv_le_resvIn f b _)).trans le_self_add

include hI hb hfin in
omit [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A hit on a hidden point: the pieces at the landed table; the exposed point's weight no
longer matters since its term vanishes. -/
theorem ΦH_hit_hidden (hv : visDig d R M = none) {j : ℕ} {p : HPt gp core} (hp : d.pts[j]? = some p)
    (hk : p.key = none) (hM : p.M = M) (i : Fin gp.params.B) (I' : Inst gp) :
    ΦH b (hitState M R (.hidden j p.y) i I' d) ≤
      pieces (wt (ewIn b d hfin) d) (hlT (tbl d) (.inr j) (R, M, p.y) i I') (ents d hfin) (wgtIn core f b)
        (nDraws gp b) (Fat gp f b + 1) (resvIn gp f b (ewIn b d hfin) + ewIn b d hfin) := by
  set d' : HState core := { d with Prep := d.Prep.set i I', Q := d.Q ++ [(R, M, p.y)], pts := setKey d.pts j R }
    with hd'
  have hst : hitState M R (.hidden j p.y) i I' d = d' := rfl
  rw [hst]
  have hfin' : (hmsgSet core d'.cache).Finite := hfin
  rw [ΦH_of_finite b (d := d') hb hfin']
  unfold ΦEH
  have htbl : tbl d' = (tbl d).hit (R, M, p.y) i I' (.inr j) := tbl_hit_hidden d hI hv hp hk hM i I'
  have hents : ents d' hfin' = ents d hfin := ents_congr hfin hfin' rfl (by simp [hd', setKey])
  have hvis : visCnt d' hfin' = visCnt d hfin + 1 := visCnt_setKey d hfin hp hk R
  have hew : ew b d' hfin' = ewIn b d hfin := ew_hit_eq b hfin hfin' hvis
  rw [htbl, hents, hew]
  have hdig : (tbl d).dig (.inr j) = some (R, M, p.y).2.2 := by simp [tbl_dig, digOf, hp]
  refine pieces_hit_le (wt (ewIn b d hfin) d) (tbl d) (ents d hfin) (.inr j) (R, M, p.y) i I' hdig
    (fun e _ he => ?_) (wgt_le_wgtIn f b) le_rfl ((Fcnt_le_Fat f b).trans (Nat.le_succ _))
    ((resv_le_resvIn f b _).trans le_self_add)
  unfold wt
  have h := isHid_setKey_ne d j R he
  rw [if_congr (show isHid d' e ↔ isHid d e from h) rfl rfl]

include hI hb hfin in
omit [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A fresh hit: a new visible point; the pieces are `hitValW`. -/
theorem ΦH_hit_fresh (hv : visDig d R M = none) (y : Dig gp) (i : Fin gp.params.B) (I' : Inst gp) :
    ΦH b (hitState M R (.fresh y) i I' d) ≤
      hitValW (wt (ewIn b d hfin) d) (tbl d) i (ents d hfin) (resvIn gp f b (ewIn b d hfin))
        (wgtIn core f b) (nDraws gp b) (Fat gp f b) I' (instOf y) (leafVec y) := by
  set d' : HState core := hitState M R (.fresh y) i I' d with hd'
  have hfin' : (hmsgSet core d'.cache).Finite := hfin
  rw [ΦH_of_finite b (d := d') hb hfin']
  unfold ΦEH
  have htbl : tbl d' = hsT (tbl d) (.inr d.pts.length) (R, M, y) i I' := tbl_hit_fresh d hI hv y i I'
  have hents : ents d' hfin' = insert (.inr d.pts.length) (ents d hfin) := by
    rw [← ents_new_pt d hfin (⟨M, y, some R⟩ : HPt gp core)]
    exact ents_congr (d := { d with pts := d.pts ++ [(⟨M, y, some R⟩ : HPt gp core)] }) (d' := d')
      hfin hfin' rfl rfl
  have hvis : visCnt d' hfin' = visCnt d hfin + 1 := by
    have h := visCnt_append d hfin (⟨M, y, some R⟩ : HPt gp core)
    simp only [Option.isSome_some, ite_true] at h
    exact h
  have hew : ew b d' hfin' = ewIn b d hfin := ew_hit_eq b hfin hfin' hvis
  rw [htbl, hents, hew]
  have hwt : wt (ewIn b d hfin) d' =
      Function.update (wt (ewIn b d hfin) d) (.inr d.pts.length) 1 := by
    rw [wt_congr (ewIn b d hfin) { d with pts := d.pts ++ [(⟨M, y, some R⟩ : HPt gp core)] } d' rfl,
      wt_append]
    simp
  rw [hwt]
  have hE : (.inr d.pts.length : Ent gp core) ∉ ents d hfin := inr_length_notMem_ents d hfin
  refine (pieces_mono (fun _ => le_rfl) _ _ (wgt_le_wgtIn f b) le_rfl (Fcnt_le_Fat f b)
    (resv_le_resvIn f b _)).trans ?_
  unfold pieces
  rw [hit_piecesW _ (tbl d) (.inr d.pts.length) (R, M, y) i hE]
  refine le_of_eq (hitValW_congr (tbl d) i (fun e he => ?_) _ _ _ _ I' _ _)
  have hne : e ≠ .inr d.pts.length := fun h => hE (h ▸ he)
  exact Function.update_of_ne hne _ _

include hb hfin in
omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.m)] in
/-- A fresh miss: a new hidden point of weight `ewIn`; the inner potential is below `newBoundW`. -/
theorem ΦinH_miss_fresh (y : Dig gp) :
    ΦinH f b { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] } ≤
      newBoundW (Function.update (wt (ewIn b d hfin) d) (.inr d.pts.length) (ewIn b d hfin)) (tbl d)
        (.inr d.pts.length) (resvIn gp f b (ewIn b d hfin)) (ents d hfin) (wgtIn core f b)
        (nDraws gp b + 1) (Fat gp f b) (instOf y) (leafVec y) := by
  set d' : HState core := { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] } with hd'
  have hfin' : (hmsgSet core d'.cache).Finite := hfin
  rw [ΦinH_of_finite f b (d := d') hb hfin']
  unfold ΦinEH
  have htbl : tbl d' = (tbl d).add (.inr d.pts.length) y := tbl_miss_fresh d M y
  have hents : ents d' hfin' = insert (.inr d.pts.length) (ents d hfin) := ents_new_pt d hfin _
  have hvis : visCnt d' hfin' = visCnt d hfin := by
    have := visCnt_append d hfin (⟨M, y, none⟩ : HPt gp core)
    simpa using this
  have hew : ewIn b d' hfin' = ewIn b d hfin := by unfold ewIn cY cap; rw [hvis]
  rw [htbl, hents, hew]
  have hwt : wt (ewIn b d hfin) d' =
      Function.update (wt (ewIn b d hfin) d) (.inr d.pts.length) (ewIn b d hfin) := by
    have := wt_append (ewIn b d hfin) d (⟨M, y, none⟩ : HPt gp core)
    simpa using this
  rw [hwt]
  exact wsum_add_le _ (tbl d) (.inr d.pts.length) y (inr_length_notMem_ents d hfin) _ _ _ _

/-! ### The runs of `afterA` -/

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem afterA_run_hit (cont) (r : Lookup gp core) {i : Fin gp.params.B}
    (hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf r.dig) = some i) :
    (afterA M R cont r).run d = ($ᵗ Inst gp : ProbComp _) >>= fun I' =>
      pure (some (R, r.dig, i, I'), hitState M R r i I' d) := by
  unfold afterA
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hslot]
  exact recordH_run M R r i d

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem afterA_run_miss_visible (cont) (y : Dig gp)
    (hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf y) = none) :
    (afterA M R cont (.visible y)).run d = cont.run d := by
  unfold afterA
  simp only [StateT.run_bind, StateT.run_get, pure_bind, Lookup.dig, hslot]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem afterA_run_miss_hidden (cont) (j : ℕ) (y : Dig gp)
    (hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf y) = none) :
    (afterA M R cont (.hidden j y)).run d = cont.run d := by
  unfold afterA
  simp only [StateT.run_bind, StateT.run_get, pure_bind, Lookup.dig, hslot]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem afterA_run_miss_fresh (cont) (y : Dig gp)
    (hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf y) = none) :
    (afterA M R cont (.fresh y)).run d = cont.run { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] } := by
  unfold afterA
  simp only [StateT.run_bind, StateT.run_get, pure_bind, Lookup.dig, hslot, StateT.run_set]

/-! ### Averaging a landing over the refill -/

include hfin in
omit [Fintype core.Y] [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A landing on an entry `c'` of digest `y`, averaged over the refill: the pieces at one more
draw plus the landing increase (zero if the target was recorded before). -/
theorem sum_hit_landed {c' : Ent gp core} {y : Dig gp} (hdig : (tbl d).dig c' = some y)
    (hc'E : c' ∈ ents d hfin) (hfr : (tbl d).Fresh c' y ∨ (R, M, y) ∈ d.Q) (i : Fin gp.params.B) :
    ∑ I' : Inst gp, qInst gp * pieces (wt (ewIn b d hfin) d) (hlT (tbl d) c' (R, M, y) i I') (ents d hfin)
        (wgtIn core f b) (nDraws gp b) (Fat gp f b + 1) (resvIn gp f b (ewIn b d hfin) + ewIn b d hfin) ≤
      ΨH f b d hfin + DH f b d hfin c' := by
  unfold pieces ΨH DH
  simp only [pieces]
  set G' := resvIn gp f b (ewIn b d hfin) + ewIn b d hfin
  have hsplit : ∑ I' : Inst gp, qInst gp * (wsum (wt (ewIn b d hfin) d) (hlT (tbl d) c' (R, M, y) i I')
        (ents d hfin) (wgtIn core f b) (nDraws gp b) (Fat gp f b + 1) +
        G' * avgAT (hlT (tbl d) c' (R, M, y) i I') (ents d hfin) (wgtIn core f b) (nDraws gp b) (Fat gp f b + 1)) =
      ∑ I' : Inst gp, qInst gp * wsum (wt (ewIn b d hfin) d) (hlT (tbl d) c' (R, M, y) i I')
        (ents d hfin) (wgtIn core f b) (nDraws gp b) (Fat gp f b + 1) +
      G' * ∑ I' : Inst gp, qInst gp * avgAT (hlT (tbl d) c' (R, M, y) i I') (ents d hfin) (wgtIn core f b)
        (nDraws gp b) (Fat gp f b + 1) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm (qInst gp) G']
  rw [hsplit]
  rcases hfr with hfr | hQ
  · have h1 := sum_qInst_wsum_hlT_le (wt (ewIn b d hfin) d) (tbl d) c' (R, M, y) i hdig hfr hc'E
      (wgtIn core f b) (nDraws gp b) (Fat gp f b + 1)
    have h2 := sum_qInst_avgAT_hlT_le (tbl d) c' (R, M, y) i hdig hfr hc'E
      (wgtIn core f b) (nDraws gp b) (Fat gp f b + 1)
    refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 zero_le)).trans (le_of_eq ?_)
    ring
  · by_cases hfr : (tbl d).Fresh c' y
    · have h1 := sum_qInst_wsum_hlT_le (wt (ewIn b d hfin) d) (tbl d) c' (R, M, y) i hdig hfr hc'E
        (wgtIn core f b) (nDraws gp b) (Fat gp f b + 1)
      have h2 := sum_qInst_avgAT_hlT_le (tbl d) c' (R, M, y) i hdig hfr hc'E
        (wgtIn core f b) (nDraws gp b) (Fat gp f b + 1)
      refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 zero_le)).trans (le_of_eq ?_)
      ring
    · have h1 := sum_qInst_wsum_hlT_rerecord_le (wt (ewIn b d hfin) d) (tbl d) c' (R, M, y) i hdig hfr hQ
        (ents d hfin) (wgtIn core f b) (nDraws gp b) (Fat gp f b + 1)
      have h2 := sum_qInst_avgAT_hlT_rerecord_le (tbl d) c' (R, M, y) i hdig hfr hQ
        (ents d hfin) (wgtIn core f b) (nDraws gp b) (Fat gp f b + 1)
      refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 zero_le)).trans ?_
      exact le_self_add

/-! ### The attempt after the lookup -/

include hI hb hfin in
omit [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A visible pair: the attempt costs at most the landing increase of its entry. -/
theorem expect_afterA_visible (cont) {y : Dig gp} (hv : visDig d R M = some y) {c' : Ent gp core}
    (hc' : landedEnt d M R = some c')
    (hcont0 : expect (cont.run d) (fun z => ΦH b z.2) ≤ ΦinH f b d) :
    expect ((afterA M R cont (.visible y)).run d) (fun z => ΦH b z.2) ≤
      ΨH f b d hfin + DH f b d hfin c' := by
  obtain ⟨c'', hc''E, hc'', hdig, -, htbl, hQ⟩ := landedEnt_spec d hI hfin M R hv
  rw [hc'] at hc''
  obtain rfl := Option.some_injective _ hc''
  rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf y) with _ | i
  · rw [afterA_run_miss_visible d M R cont y hslot]
    refine hcont0.trans ?_
    rw [ΦinH_of_finite f b hb hfin]
    exact (ΦinEH_le_ΨH f b d hfin).trans le_self_add
  · rw [afterA_run_hit d M R cont (.visible y) hslot, expect_bind]
    simp only [expect_pure, expect_uniform]
    refine (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
      (ΦH_hit_visible f b d hb hfin M R htbl i I') zero_le).trans ?_
    refine sum_hit_landed f b d hfin M R hdig hc''E ?_ i
    by_cases hfr : (tbl d).Fresh c' y
    · exact Or.inl hfr
    · exact Or.inr (by rw [hQ] at hfr; simpa using hfr)

include hI hb hfin in
omit [Fintype core.W] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- A hidden point: the attempt costs at most the landing increase of the point. -/
theorem expect_afterA_hidden (cont) (hv : visDig d R M = none) {j : ℕ} {p : HPt gp core}
    (hp : d.pts[j]? = some p) (hk : p.key = none) (hM : p.M = M)
    (hcont0 : expect (cont.run d) (fun z => ΦH b z.2) ≤ ΦinH f b d) :
    expect ((afterA M R cont (.hidden j p.y)).run d) (fun z => ΦH b z.2) ≤
      ΨH f b d hfin + DH f b d hfin (.inr j) := by
  rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf p.y) with _ | i
  · rw [afterA_run_miss_hidden d M R cont j p.y hslot]
    refine hcont0.trans ?_
    rw [ΦinH_of_finite f b hb hfin]
    exact (ΦinEH_le_ΨH f b d hfin).trans le_self_add
  · rw [afterA_run_hit d M R cont (.hidden j p.y) hslot, expect_bind]
    simp only [expect_pure, expect_uniform]
    refine (Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
      (ΦH_hit_hidden f b d hI hb hfin M R hv hp hk hM i I') zero_le).trans ?_
    have hdig : (tbl d).dig (.inr j) = some p.y := by simp [tbl_dig, digOf, hp]
    exact sum_hit_landed f b d hfin M R hdig ((inr_mem_ents d hfin j).2 (List.getElem?_eq_some_iff.1 hp).1)
      (Or.inl (fresh_of_hidden d hp hk p.y)) i

include hI hb hfin in
omit [Fintype core.W] [DecidableEq core.AdrsKey] in
/-- A fresh digest: a hit is a martingale step, a miss creates a hidden point paid by the
reserve; averaged over the digest, the attempt is below `ΨH`. -/
theorem expect_afterA_fresh (cont) (hv : visDig d R M = none)
    (hcontF : ∀ y, expect (cont.run { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] })
      (fun z => ΦH b z.2) ≤ ΦinH f b { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] }) :
    expect ($ᵗ Dig gp) (fun y => expect ((afterA M R cont (.fresh y)).run d) (fun z => ΦH b z.2)) ≤
      ΨH f b d hfin := by
  set ω := wt (ewIn b d hfin) d with hω
  set T := tbl d with hT
  set E := ents d hfin with hE'
  set e : Ent gp core := .inr d.pts.length with he
  set G := resvIn gp f b (ewIn b d hfin) with hG'
  set w := wgtIn core f b with hw
  set n := nDraws gp b with hn
  set F := Fat gp f b with hF
  set ωm := Function.update ω e (ewIn b d hfin) with hωm
  have hE : e ∉ E := inr_length_notMem_ents d hfin
  have hωE : ∀ c ∈ E, ωm c = ω c := by
    intro c hc
    have hne : c ≠ e := fun h => hE (h ▸ hc)
    exact Function.update_of_ne hne _ _
  let G' : Inst gp → (Fin gp.params.toParams.k → LeafIdx gp) → ℝ≥0∞ := fun I₀ ℓ =>
    (ITSRGRC.Prepared.findSlot gp.params.B d.Prep I₀).elim
      (newBoundW ωm T e G E w (n + 1) F I₀ ℓ)
      (fun i => ∑ I' : Inst gp, qInst gp * hitValW ω T i E G w n F I' I₀ ℓ)
  have hG : ∀ y : Dig gp, expect ((afterA M R cont (.fresh y)).run d) (fun z => ΦH b z.2) ≤
      G' (instOf y) (leafVec y) := by
    intro y
    simp only [G']
    rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf y) with _ | i
    · simp only [Option.elim_none]
      rw [afterA_run_miss_fresh d M R cont y hslot]
      exact (hcontF y).trans (ΦinH_miss_fresh f b d hb hfin M y)
    · simp only [Option.elim_some]
      rw [afterA_run_hit d M R cont (.fresh y) hslot, expect_bind]
      simp only [expect_pure, expect_uniform]
      exact Finset.sum_le_sum fun I' _ => mul_le_mul_of_nonneg_left
        (ΦH_hit_fresh f b d hI hb hfin M R hv y i I') zero_le
  refine (expect_mono fun y _ => hG y).trans ?_
  rw [expect_uniform, sum_uniform_digest]
  have hper : ∀ I₀ : Inst gp, ∑ ℓ : Fin gp.params.toParams.k → LeafIdx gp,
      qInst gp * (∏ _j : Fin gp.params.toParams.k, pLeaf gp) * G' I₀ ℓ ≤
      qInst gp * innerW ωm T e G E w (n + 1) F I₀ := by
    intro I₀
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [G']
    rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep I₀ with _ | i
    · simp only [Option.elim_none]
      exact (sum_newBoundW_eq_innerW ωm T e G w (n + 1) F I₀).le
    · simp only [Option.elim_some]
      rw [sum_hitValW ω T i E I₀ (findSlot_some hslot) G w n F,
        wsum_congr_ω T (fun c hc => (hωE c hc).symm) w (n + 1) F]
      exact pieces_le_innerW ωm T e G w (n + 1) F I₀
  refine (Finset.sum_le_sum fun I₀ _ => hper I₀).trans ?_
  refine (sum_qInst_innerW ωm T e G w (n + 1) F).trans ?_
  rw [wsum_congr_ω T hωE w (n + 1) (F + 1), hωm, Function.update_self]
  unfold ΨH pieces
  have hav : avgAT T E w (n + 1) F ≤ avgAT T E w (n + 1) (F + 1) :=
    avgAT_mono T E le_rfl le_rfl (Nat.le_succ F)
  calc wsum ω T E w (n + 1) (F + 1) + ewIn b d hfin * avgAT T E w (n + 1) F + G * avgAT T E w (n + 1) (F + 1)
      ≤ wsum ω T E w (n + 1) (F + 1) + ewIn b d hfin * avgAT T E w (n + 1) (F + 1) +
        G * avgAT T E w (n + 1) (F + 1) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hav zero_le)) le_rfl
    _ = _ := by ring

end attempt

/-! ### One attempt with a fixed randomizer -/

/-- The landing increase of an attempt with randomizer `R`: that of the visible entry at
`(R, M)`, or the average over the hidden points of `M` if the pair is uncached. -/
noncomputable def landing (f : ℕ) (b : Budget) (d : HState core) (hfin : (hmsgSet core d.cache).Finite)
    (M : HmsgInput core) (R : core.Y) : ℝ≥0∞ :=
  match landedEnt d M R with
  | some c' => DH f b d hfin c'
  | none => ((unusedKeys d M).card : ℝ≥0∞)⁻¹ *
      ∑ j : Fin (hiddenIdx d.pts M).length, DH f b d hfin (.inr ((hiddenIdx d.pts M).get j))

omit [Fintype core.W] [DecidableEq core.AdrsKey] in
/-- **The attempt bound.** With the continuation below the inner potential, one attempt with
randomizer `R` is below `ΨH` plus the landing increase of `R`. -/
theorem attemptR_le (f : ℕ) (b : Budget) (d : HState core) (hI : PInv d) (hb : d.bad = false)
    (hfin : (hmsgSet core d.cache).Finite) (M : HmsgInput core) (R : core.Y) (cont)
    (hcont0 : expect (cont.run d) (fun z => ΦH b z.2) ≤ ΦinH f b d)
    (hcontF : visDig d R M = none → (hiddenIdx d.pts M).length < (unusedKeys d M).card → ∀ y,
      expect (cont.run { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] }) (fun z => ΦH b z.2) ≤
        ΦinH f b { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] }) :
    expect ((lookupH core R M).run d >>= fun z => (afterA M R cont z.1).run z.2) (fun z => ΦH b z.2) ≤
      ΨH f b d hfin + landing f b d hfin M R := by
  rcases hv : visDig d R M with _ | y
  · -- an uncached pair
    have hnone : landedEnt d M R = none := (landedEnt_eq_none_iff d M R).2 hv
    have hland : landing f b d hfin M R = ((unusedKeys d M).card : ℝ≥0∞)⁻¹ *
        ∑ j : Fin (hiddenIdx d.pts M).length, DH f b d hfin (.inr ((hiddenIdx d.pts M).get j)) := by
      unfold landing; rw [hnone]
    rw [hland, expect_bind, expect_lookupH d R M hv (hI.hid_le M)]
    have hhid : ∀ j : Fin (hiddenIdx d.pts M).length,
        expect ((afterA M R cont (.hidden ((hiddenIdx d.pts M).get j)
          (Option.elim (d.pts[(hiddenIdx d.pts M).get j]?) default HPt.y))).run d) (fun z => ΦH b z.2) ≤
        ΨH f b d hfin + DH f b d hfin (.inr ((hiddenIdx d.pts M).get j)) := by
      intro j
      obtain ⟨p, hp, hM, hhid⟩ := hiddenIdx_spec d.pts M j
      have hpy : Option.elim (d.pts[(hiddenIdx d.pts M).get j]?) default HPt.y = p.y := by rw [hp]; rfl
      rw [hpy]
      exact expect_afterA_hidden f b d hI hb hfin M R cont hv hp hhid hM hcont0
    have hpos : (0 : ℝ≥0∞) < ((unusedKeys d M).card : ℝ≥0∞) := by
      have : 0 < (unusedKeys d M).card := Finset.card_pos.2 ⟨R, by simp [unusedKeys, usedKeys, hv]⟩
      exact_mod_cast this
    have hle : ((hiddenIdx d.pts M).length : ℝ≥0∞) ≤ ((unusedKeys d M).card : ℝ≥0∞) := by
      exact_mod_cast hI.hid_le M
    have hN1 : ((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹ ≤ 1 := by
      calc ((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹
          ≤ ((unusedKeys d M).card : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹ :=
            mul_le_mul_of_nonneg_right hle zero_le
        _ = 1 := ENNReal.mul_inv_cancel hpos.ne' (natCast_ne_top _)
    have hfr : (1 - ((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹) *
        expect ($ᵗ Dig gp) (fun y => expect ((afterA M R cont (.fresh y)).run d) (fun z => ΦH b z.2)) ≤
        (1 - ((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹) * ΨH f b d hfin := by
      rcases lt_or_eq_of_le (hI.hid_le M) with hlt | heq
      · exact mul_le_mul_of_nonneg_left
          (expect_afterA_fresh f b d hI hb hfin M R cont hv (hcontF hv hlt)) zero_le
      · have h1 : ((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹ = 1 := by
          rw [heq]; exact ENNReal.mul_inv_cancel hpos.ne' (natCast_ne_top _)
        rw [h1, tsub_self, zero_mul, zero_mul]
    calc ∑ j : Fin (hiddenIdx d.pts M).length, ((unusedKeys d M).card : ℝ≥0∞)⁻¹ *
          expect ((afterA M R cont (.hidden ((hiddenIdx d.pts M).get j)
            (Option.elim (d.pts[(hiddenIdx d.pts M).get j]?) default HPt.y))).run d) (fun z => ΦH b z.2) +
        (1 - ((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹) *
          expect ($ᵗ Dig gp) (fun y => expect ((afterA M R cont (.fresh y)).run d) (fun z => ΦH b z.2))
        ≤ ∑ j : Fin (hiddenIdx d.pts M).length, ((unusedKeys d M).card : ℝ≥0∞)⁻¹ *
            (ΨH f b d hfin + DH f b d hfin (.inr ((hiddenIdx d.pts M).get j))) +
          (1 - ((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹) * ΨH f b d hfin :=
          add_le_add (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hhid j) zero_le) hfr
      _ = (((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹ +
            (1 - ((hiddenIdx d.pts M).length : ℝ≥0∞) * ((unusedKeys d M).card : ℝ≥0∞)⁻¹)) * ΨH f b d hfin +
          ((unusedKeys d M).card : ℝ≥0∞)⁻¹ *
            ∑ j : Fin (hiddenIdx d.pts M).length, DH f b d hfin (.inr ((hiddenIdx d.pts M).get j)) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
          ring
      _ = _ := by rw [add_tsub_cancel_of_le hN1, one_mul]
  · -- a visible pair
    rw [lookupH_run_visible d hv, pure_bind]
    obtain ⟨c', -, hc', -, -, -, -⟩ := landedEnt_spec d hI hfin M R hv
    have hland : landing f b d hfin M R = DH f b d hfin c' := by unfold landing; rw [hc']
    rw [hland]
    exact expect_afterA_visible f b d hI hb hfin M R cont hv hc' hcont0

/-! ### The loop -/

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.W] in
/-- The landing increases, summed over the randomizer, are at most their sum over the entries:
the visible entries are landed on by at most one randomizer each, and the uncached randomizers
share the hidden points' increases. -/
theorem sum_landing_le (f : ℕ) (b : Budget) (d : HState core) (hI : PInv d)
    (hfin : (hmsgSet core d.cache).Finite) (M : HmsgInput core) :
    ∑ R : core.Y, landing f b d hfin M R ≤ ∑ c' ∈ ents d hfin, DH f b d hfin c' := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun R : core.Y => (landedEnt d M R).isSome = true),
    ← Finset.sum_filter_add_sum_filter_not (ents d hfin) (isHid d),
    add_comm (∑ c ∈ (ents d hfin).filter (isHid d), _)]
  refine add_le_add ?_ ?_
  · -- the visible landings
    let g : core.Y → Ent gp core := fun R => (landedEnt d M R).elim (.inr 0) id
    have hspec : ∀ R ∈ Finset.univ.filter (fun R : core.Y => (landedEnt d M R).isSome = true),
        landedEnt d M R = some (g R) ∧ g R ∈ ents d hfin ∧ ¬ isHid d (g R) := by
      intro R hR
      rw [Finset.mem_filter, Option.isSome_iff_exists] at hR
      obtain ⟨c', hc'⟩ := hR.2
      have hv : visDig d R M ≠ none := fun h => by
        rw [(landedEnt_eq_none_iff d M R).2 h] at hc'; cases hc'
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hv
      obtain ⟨c'', hc''E, hc'', -, hhid, -, -⟩ := landedEnt_spec d hI hfin M R hy
      rw [hc'] at hc''
      obtain rfl := Option.some_injective _ hc''
      have hg : g R = c' := by simp [g, hc']
      rw [hg]
      exact ⟨hc', hc''E, hhid⟩
    rw [Finset.sum_congr rfl fun R hR => show landing f b d hfin M R = DH f b d hfin (g R) by
      unfold landing; rw [(hspec R hR).1]]
    rw [← Finset.sum_image (f := DH f b d hfin) fun R hR R' hR' h =>
      landedEnt_inj d M (hspec R hR).1 (by rw [(hspec R' hR').1, h])]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => zero_le
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨R, hR, rfl⟩ := hc
    rw [Finset.mem_filter]
    exact ⟨(hspec R hR).2.1, (hspec R hR).2.2⟩
  · -- the uncached randomizers
    have hg : ∀ R ∈ Finset.univ.filter (fun R : core.Y => ¬ (landedEnt d M R).isSome = true),
        landing f b d hfin M R = ((unusedKeys d M).card : ℝ≥0∞)⁻¹ *
          ∑ j : Fin (hiddenIdx d.pts M).length, DH f b d hfin (.inr ((hiddenIdx d.pts M).get j)) := by
      intro R hR
      rw [Finset.mem_filter] at hR
      have hn : landedEnt d M R = none := Option.not_isSome_iff_eq_none.1 hR.2
      unfold landing; rw [hn]
    rw [Finset.sum_congr rfl hg, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun R : core.Y => ¬ (landedEnt d M R).isSome = true)).card =
        (unusedKeys d M).card := by
      congr 1
      ext R
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, unusedKeys, usedKeys, Finset.mem_sdiff,landedEnt_eq_none_iff, Option.isSome_iff_ne_none, ne_eq, not_not]
    rw [hcard, ← mul_assoc]
    refine le_trans ?_ (sum_hiddenIdx_le d hfin M (DH f b d hfin))
    by_cases hN : ((unusedKeys d M).card : ℝ≥0∞) = 0
    · rw [hN, zero_mul, zero_mul]; exact zero_le
    · rw [ENNReal.mul_inv_cancel hN (natCast_ne_top _), one_mul]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
/-- The loop never touches the cache. -/
theorem afterA_cache (M : HmsgInput core) (R : core.Y) (cont)
    (hcont : ∀ d' : HState core, ∀ z ∈ support (cont.run d'), z.2.cache = d'.cache)
    (r : Lookup gp core) (d : HState core) :
    ∀ z ∈ support ((afterA M R cont r).run d), z.2.cache = d.cache := by
  intro z hz
  rcases hslot : ITSRGRC.Prepared.findSlot gp.params.B d.Prep (instOf r.dig) with _ | i
  · rcases r with y | ⟨j, y⟩ | y
    · rw [afterA_run_miss_visible d M R cont y hslot] at hz; exact hcont d z hz
    · rw [afterA_run_miss_hidden d M R cont j y hslot] at hz; exact hcont d z hz
    · rw [afterA_run_miss_fresh d M R cont y hslot] at hz
      exact hcont { d with pts := d.pts ++ [(⟨M, y, none⟩ : HPt gp core)] } z hz
  · rw [afterA_run_hit d M R cont r hslot, mem_support_bind_iff] at hz
    obtain ⟨I', -, hz⟩ := hz
    rw [mem_support_pure_iff] at hz
    subst hz
    rfl

omit [DecidableEq core.AdrsKey] [Fintype core.W] in
theorem loopH_cache (M : HmsgInput core) :
    ∀ (fuel : ℕ) (d : HState core), ∀ z ∈ support ((loopH core M fuel).run d), z.2.cache = d.cache
  | 0, d, z, hz => by
      simp only [loopH, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz; rfl
  | fuel + 1, d, z, hz => by
      simp only [loopH] at hz
      rw [attemptH_run, mem_support_bind_iff] at hz
      obtain ⟨R, -, hz⟩ := hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨z₁, hz₁, hz⟩ := hz
      rw [lookupH_state d R M z₁ hz₁] at hz
      exact afterA_cache M R _ (fun d' z hz => loopH_cache M fuel d' z hz) z₁.1 d z hz

omit [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] [Fintype core.Y] [Fintype core.W] in
theorem ΦH_le_one_of_infinite (b : Budget) {d : HState core} (h : ¬ (hmsgSet core d.cache).Finite) :
    ΦH b d ≤ 1 := by
  by_cases hb : d.bad = true
  · exact ΦH_le_one_of_bad b hb
  · rw [ΦH_of_infinite b (by simpa using hb) h]

omit [Fintype core.W] [DecidableEq core.AdrsKey] in
/-- **The loop bound.** With `fuel` attempts left on a good state satisfying the invariant, the
expected potential after the loop is below the inner potential at `fuel`. -/
theorem loopH_bound (M : HmsgInput core) (b : Budget) :
    ∀ (fuel : ℕ) (d : HState core), PInv d → d.bad = false →
      expect ((loopH core M fuel).run d) (fun z => ΦH b z.2) ≤ ΦinH fuel b d
  | 0, d, _, _ => by
      simp only [loopH, StateT.run_pure, expect_pure]
      exact ΦH_le_ΦinH 0 b d
  | fuel + 1, d, hI, hb => by
      by_cases hfin : (hmsgSet core d.cache).Finite
      · simp only [loopH]
        rw [attemptH_run, expect_bind, expect_uniform]
        have hR : ∀ R : core.Y,
            expect ((lookupH core R M).run d >>= fun z => (afterA M R (loopH core M fuel) z.1).run z.2)
              (fun z => ΦH b z.2) ≤ ΨH fuel b d hfin + landing fuel b d hfin M R :=
          fun R => attemptR_le fuel b d hI hb hfin M R _ (loopH_bound M b fuel d hI hb)
            (fun hv hlt y => loopH_bound M b fuel _ (pinv_miss_fresh hI hv hlt y) hb)
        refine (Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hR R) zero_le).trans ?_
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, sum_cardY_inv, one_mul, ← Finset.mul_sum]
        have hcard : (Fintype.card core.Y : ℝ≥0∞)⁻¹ = (cardY core)⁻¹ := by
          rw [cardY, Nat.card_eq_fintype_card]
        rw [hcard, ΦinH_of_finite (fuel + 1) b hb hfin]
        refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sum_landing_le fuel b d hI hfin M) zero_le)).trans ?_
        exact ΨH_add_le fuel b d hfin
      · rw [ΦinH_of_infinite _ b hb hfin]
        refine expect_le_of_le fun z hz => ?_
        have hc := loopH_cache M (fuel + 1) d z hz
        exact ΦH_le_one_of_infinite b (by rw [hc]; exact hfin)

/-- **`Target` queries.** -/
theorem step_target (M : HmsgInput core) (b : Budget) (d : HState core) (hI : PInv d) :
    expect ((KH core (.inr (.inr M))).run d) (fun z => ΦH b z.2) ≤
      ΦH (b + cost core (.inr (.inr M))) d := by
  rw [cost_target]
  by_cases hb : d.bad = true
  · rw [expect_KH_bad _ b hb]; exact zero_le
  · have hb' : d.bad = false := by simpa using hb
    rw [KH_run_good core _ hb']
    simp only [KH₀, targetH, StateT.run_bind, StateT.run_get, pure_bind, liftM_run_StateT', bind_assoc,
      liftM_self, expect_bind]
    refine expect_le_of_le fun κ _ => ?_
    refine expect_le_of_le fun W _ => ?_
    split_ifs with hW
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, expect_pure]
      rw [ΦH_bad b rfl]; exact zero_le
    · simp only [StateT.run_bind, StateT.run_set, pure_bind]
      refine (loopH_bound M b gp.params.L { d with tcount := d.tcount + 1 }
        (pinv_seeds hI d.gseeds (d.tcount + 1) d.bad) hb').trans ?_
      exact (ΦinH_seeds _ _ d _ _).le.trans (ΦinH_L_le b d)

end SphincsG.ITSR.ITSRGRC.Proof.Union
