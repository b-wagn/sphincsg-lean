import SphincsG.ITSR.ITSRGRC.Proof.Rom.State

/-!
# Balance of the FIPS 205 digest split

An `H_msg` digest is `m = digestBytes + treeIdxBytes + leafIdxBytes` bytes. FIPS 205 reads the
FORS message (whose first `k·a` bits give the `k` leaf indices), the tree index (`h - h'` bits)
and the leaf index (`h'` bits) off the three byte ranges, each reduced modulo the required power
of two. Every value of (instance, leaf vector) therefore has exactly
`2^{8·digestBytes - k a} · 2^{8·treeIdxBytes - (h - h')} · 2^{8·leafIdxBytes - h'}` preimages:
`digest_balanced`.

The proof identifies a digest with the triple of integers encoded by its three byte blocks
(`blocks`, a bijection onto a box of integers), reads the instance and the leaves as bit slices
of those integers (`splitDigest_idxTree_val`, `base2b_bigEndian`), and counts the integers in a
box with prescribed bit slices (`card_filter_mod_pow`, `card_filter_div_pow`,
`card_filter_digits`).
-/

open SLHDSA Finset

namespace SphincsG.ITSR.ITSRGRC.Proof



/-! ### Counting integers with prescribed bit slices -/

/-- The integers below `2^N` with prescribed low `c` bits. -/
theorem card_filter_mod_pow (N c r : ℕ) (hc : c ≤ N) (hr : r < 2 ^ c) :
    ((Finset.range (2 ^ N)).filter fun v => v % 2 ^ c = r).card = 2 ^ (N - c) := by
  have hpow : 2 ^ (N - c) * 2 ^ c = 2 ^ N := by rw [← pow_add, Nat.sub_add_cancel hc]
  have himg : (Finset.range (2 ^ N)).filter (fun v => v % 2 ^ c = r) =
      (Finset.range (2 ^ (N - c))).image (fun q => q * 2 ^ c + r) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hv, hmod⟩
      refine ⟨v / 2 ^ c, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by positivity), hpow]; exact hv
      · rw [← hmod]; exact Nat.div_add_mod' v (2 ^ c)
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, ?_⟩
      · calc q * 2 ^ c + r < q * 2 ^ c + 2 ^ c := by omega
          _ = (q + 1) * 2 ^ c := by ring
          _ ≤ 2 ^ (N - c) * 2 ^ c := Nat.mul_le_mul_right _ hq
          _ = 2 ^ N := hpow
      · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [himg, Finset.card_image_of_injective _ (fun q q' h => ?_), Finset.card_range]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_right_cancel h)

/-- The integers below `2^N` with prescribed high `c` bits. -/
theorem card_filter_div_pow (N c T : ℕ) (hc : c ≤ N) (hT : T < 2 ^ c) :
    ((Finset.range (2 ^ N)).filter fun u => u / 2 ^ (N - c) = T).card = 2 ^ (N - c) := by
  have hpow : 2 ^ c * 2 ^ (N - c) = 2 ^ N := by rw [← pow_add, Nat.add_sub_cancel' hc]
  have himg : (Finset.range (2 ^ N)).filter (fun u => u / 2 ^ (N - c) = T) =
      (Finset.range (2 ^ (N - c))).image (fun low => T * 2 ^ (N - c) + low) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, hdiv⟩
      refine ⟨u % 2 ^ (N - c), Nat.mod_lt _ (by positivity), ?_⟩
      rw [← hdiv]; exact Nat.div_add_mod' u (2 ^ (N - c))
    · rintro ⟨low, hlow, rfl⟩
      refine ⟨?_, ?_⟩
      · calc T * 2 ^ (N - c) + low < T * 2 ^ (N - c) + 2 ^ (N - c) := by omega
          _ = (T + 1) * 2 ^ (N - c) := by ring
          _ ≤ 2 ^ c * 2 ^ (N - c) := Nat.mul_le_mul_right _ hT
          _ = 2 ^ N := hpow
      · rw [Nat.mul_comm T, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlow, add_zero]
  rw [himg, Finset.card_image_of_injective _ (fun l l' h => ?_), Finset.card_range]
  exact Nat.add_left_cancel h

/-- A number below `(2^a)^k` is determined by its `k` big-endian base-`2^a` digits. -/
theorem digits_eq_iff (a k : ℕ) (ℓ : Fin k → Fin (2 ^ a)) (x : ℕ) (hx : x < 2 ^ (k * a)) :
    (∀ j : Fin k, x / 2 ^ (a * (k - 1 - j)) % 2 ^ a = ℓ j) ↔
      x = (finFunctionFinEquiv (fun i => ℓ (Fin.rev i)) : ℕ) := by
  have hx' : x < (2 ^ a) ^ k := by rw [← pow_mul, mul_comm]; exact hx
  set X : Fin ((2 ^ a) ^ k) := ⟨x, hx'⟩ with hX
  have hsymm : ∀ i : Fin k, ((finFunctionFinEquiv.symm X i : Fin (2 ^ a)) : ℕ) =
      x / 2 ^ (a * (i : ℕ)) % 2 ^ a := by
    intro i
    show x / (2 ^ a) ^ (i : ℕ) % 2 ^ a = _
    rw [← pow_mul]
  have h1 : (∀ j : Fin k, x / 2 ^ (a * (k - 1 - j)) % 2 ^ a = ℓ j) ↔
      ∀ i : Fin k, finFunctionFinEquiv.symm X i = ℓ (Fin.rev i) := by
    constructor
    · intro h i
      rw [Fin.ext_iff, hsymm]
      have := h (Fin.rev i)
      rwa [Fin.val_rev, show k - 1 - (k - (i + 1)) = i by have := i.isLt; omega] at this
    · intro h j
      have := h (Fin.rev j)
      rw [Fin.ext_iff, hsymm, Fin.val_rev, Fin.rev_rev] at this
      rwa [show a * (k - 1 - j) = a * (k - (j + 1)) by congr 1; omega]
  rw [h1]
  constructor
  · intro h
    have : finFunctionFinEquiv.symm X = fun i => ℓ (Fin.rev i) := funext h
    have := congrArg finFunctionFinEquiv this
    rw [Equiv.apply_symm_apply] at this
    exact congrArg Fin.val this
  · intro h i
    have : X = finFunctionFinEquiv (fun i => ℓ (Fin.rev i)) := Fin.ext h
    rw [this, Equiv.symm_apply_apply]

/-- The integers below `2^(8D)` whose top `k a` bits have prescribed base-`2^a` digits. -/
theorem card_filter_digits (a k D : ℕ) (hka : k * a ≤ 8 * D) (ℓ : Fin k → Fin (2 ^ a)) :
    ((Finset.range (2 ^ (8 * D))).filter fun u : ℕ =>
      ∀ j : Fin k, u / 2 ^ (8 * D - a * (j + 1)) % 2 ^ a = (ℓ j : ℕ)).card = 2 ^ (8 * D - k * a) := by
  have hT : (finFunctionFinEquiv (fun i => ℓ (Fin.rev i)) : ℕ) < 2 ^ (k * a) := by
    rw [mul_comm, pow_mul]; exact (finFunctionFinEquiv _).isLt
  rw [← card_filter_div_pow (8 * D) (k * a) _ hka hT]
  congr 1
  refine Finset.filter_congr fun u hu => ?_
  rw [Finset.mem_range] at hu
  have hx : u / 2 ^ (8 * D - k * a) < 2 ^ (k * a) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hka]; exact hu
  rw [← digits_eq_iff a k ℓ _ hx]
  refine forall_congr' fun j => ?_
  have hPQ : a * (j + 1) + a * (k - 1 - j) = k * a := by
    rw [← Nat.mul_add, mul_comm]; congr 1; have := j.isLt; omega
  have hexp : 8 * D - a * (j + 1) = (8 * D - k * a) + a * (k - 1 - j) := by omega
  rw [hexp, pow_add, ← Nat.div_div_eq_div_mul]

/-! ### Parameter inequalities -/

variable {gp : ValidatedParams}

theorem ka_le_digestBytes : gp.params.toParams.k * gp.params.toParams.a ≤ 8 * gp.params.toParams.digestBytes := by
  unfold SLHDSA.Params.digestBytes; omega

theorem hhp_le_treeIdxBytes :
    gp.params.toParams.h - gp.params.toParams.hp ≤ 8 * gp.params.toParams.treeIdxBytes := by
  unfold SLHDSA.Params.treeIdxBytes; omega

theorem hp_le_leafIdxBytes : gp.params.toParams.hp ≤ 8 * gp.params.toParams.leafIdxBytes := by
  unfold SLHDSA.Params.leafIdxBytes
  have hd := gp.valid.d_pos
  have hh := gp.valid.h_eq_layers
  set L := (gp.params.toParams.h + 8 * gp.params.toParams.d - 1) / (8 * gp.params.toParams.d)
    with hL
  have h1 : gp.params.toParams.h + 8 * gp.params.toParams.d - 1 <
      L * (8 * gp.params.toParams.d) + 8 * gp.params.toParams.d :=
    Nat.lt_div_mul_add (by positivity)
  have h2 : gp.params.toParams.h ≤ L * (8 * gp.params.toParams.d) := by omega
  rw [hh] at h2
  have h3 : gp.params.toParams.d * gp.params.toParams.hp ≤ gp.params.toParams.d * (8 * L) := by
    calc gp.params.toParams.d * gp.params.toParams.hp ≤ L * (8 * gp.params.toParams.d) := h2
      _ = gp.params.toParams.d * (8 * L) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hd

/-! ### The integer blocks of a digest -/

/-- The three integers encoded by the byte blocks of a digest. -/
def blocks (y : Dig gp) : ℕ × ℕ × ℕ :=
  (toInt (y.toList.take gp.params.toParams.digestBytes),
    toInt ((y.toList.drop gp.params.toParams.digestBytes).take gp.params.toParams.treeIdxBytes),
    toInt (y.toList.drop (gp.params.toParams.digestBytes + gp.params.toParams.treeIdxBytes)))

/-- The box of integer triples. -/
def box (gp : ValidatedParams) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (256 ^ gp.params.toParams.digestBytes) ×ˢ
    (Finset.range (256 ^ gp.params.toParams.treeIdxBytes) ×ˢ
      Finset.range (256 ^ gp.params.toParams.leafIdxBytes))

theorem length_toList (y : Dig gp) : y.toList.length = gp.params.toParams.digestBytes +
    gp.params.toParams.treeIdxBytes + gp.params.toParams.leafIdxBytes :=
  Vector.length_toList

theorem blocks_injective : Function.Injective (blocks (gp := gp)) := by
  intro y y' h
  simp only [blocks, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hl := length_toList y
  have hl' := length_toList y'
  have e1 := eq_of_length_eq_of_toInt_eq (by simp [List.length_take, hl, hl']) h1
  have e2 := eq_of_length_eq_of_toInt_eq (by simp [List.length_take, List.length_drop, hl, hl']) h2
  have e3 := eq_of_length_eq_of_toInt_eq (by simp [List.length_drop, hl, hl']) h3
  rw [← Vector.toList_inj, ← List.take_append_drop gp.params.toParams.digestBytes y.toList,
    ← List.take_append_drop gp.params.toParams.treeIdxBytes
      (y.toList.drop gp.params.toParams.digestBytes),
    ← List.take_append_drop gp.params.toParams.digestBytes y'.toList,
    ← List.take_append_drop gp.params.toParams.treeIdxBytes
      (y'.toList.drop gp.params.toParams.digestBytes), e1, e2, List.drop_drop, List.drop_drop, e3]

theorem blocks_mem_box (y : Dig gp) : blocks y ∈ box gp := by
  have hl := length_toList y
  simp only [box, blocks, Finset.mem_product, Finset.mem_range]
  refine ⟨?_, ?_, ?_⟩
  · refine (toInt_lt_pow _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [List.length_take, hl]; omega
  · refine (toInt_lt_pow _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [List.length_take, List.length_drop, hl]; omega
  · refine (toInt_lt_pow _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [List.length_drop, hl]; omega

theorem box_subset_image : box gp ⊆ Finset.univ.image (blocks (gp := gp)) := by
  rintro ⟨u, v, w⟩ h
  simp only [box, Finset.mem_product, Finset.mem_range] at h
  obtain ⟨hu, hv, hw⟩ := h
  rw [Finset.mem_image]
  set A := toByte u gp.params.toParams.digestBytes with hA
  set B := toByte v gp.params.toParams.treeIdxBytes with hB
  set C := toByte w gp.params.toParams.leafIdxBytes with hC
  have hlen : (A ++ B ++ C).length = gp.params.toParams.m := by
    rw [List.length_append, List.length_append, hA, hB, hC, toByte_length, toByte_length,
      toByte_length]
    rfl
  refine ⟨⟨(A ++ B ++ C).toArray, by simpa using hlen⟩, Finset.mem_univ _, ?_⟩
  have htl : Vector.toList (⟨(A ++ B ++ C).toArray, by simpa using hlen⟩ : Dig gp) = A ++ B ++ C := by
    simp
  simp only [blocks, htl]
  have hAl : A.length = gp.params.toParams.digestBytes := toByte_length _ _
  have hBl : B.length = gp.params.toParams.treeIdxBytes := toByte_length _ _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show toInt ((A ++ B ++ C).take gp.params.toParams.digestBytes) = u
    rw [List.append_assoc, ← hAl, List.take_left, hA, toInt_toByte _ _ hu]
  · show toInt (((A ++ B ++ C).drop gp.params.toParams.digestBytes).take
      gp.params.toParams.treeIdxBytes) = v
    rw [List.append_assoc, ← hAl, List.drop_left, ← hBl, List.take_left, hB, toInt_toByte _ _ hv]
  · show toInt ((A ++ B ++ C).drop (gp.params.toParams.digestBytes + gp.params.toParams.treeIdxBytes)) = w
    rw [← hAl, ← hBl, ← List.length_append, List.drop_left, hC, toInt_toByte _ _ hw]

theorem image_blocks : Finset.univ.image (blocks (gp := gp)) = box gp :=
  Finset.Subset.antisymm (fun _ h => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h
    exact blocks_mem_box y) box_subset_image

/-! ### The instance and the leaves as bit slices -/

theorem instOf_eq_iff (y : Dig gp) (I : Inst gp) :
    instOf y = I ↔ (blocks y).2.1 % 2 ^ (gp.params.toParams.h - gp.params.toParams.hp) = I.1 ∧
      (blocks y).2.2 % 2 ^ gp.params.toParams.hp = I.2 := by
  have hl := length_toList y
  rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  simp only [instOf, DigestParts.forsInstance, splitDigest_idxTree_val, splitDigest_idxLeaf_val,
    blocks]
  have htake : (y.toList.drop (gp.params.toParams.digestBytes + gp.params.toParams.treeIdxBytes)).take
      gp.params.toParams.leafIdxBytes =
      y.toList.drop (gp.params.toParams.digestBytes + gp.params.toParams.treeIdxBytes) :=
    List.take_of_length_le (by simp [List.length_drop, hl])
  rw [htake]

theorem leafVec_eq_iff (y : Dig gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) :
    leafVec y = ℓ ↔ ∀ j : Fin gp.params.toParams.k,
      (blocks y).1 / 2 ^ (8 * gp.params.toParams.digestBytes - gp.params.toParams.a * (j + 1)) %
        2 ^ gp.params.toParams.a = ℓ j := by
  have hl := length_toList y
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [Fin.ext_iff]
  simp only [leafVec, leafAt, blocks, splitDigest_md_toList, forsIdx]
  have hlen : (y.toList.take gp.params.toParams.digestBytes).length = gp.params.toParams.digestBytes := by
    rw [List.length_take, hl]; omega
  rw [base2b_bigEndian _ _ _ (by rw [hlen]; exact ka_le_digestBytes), hlen,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
  rfl

/-! ### Balance -/

theorem card_fiber (I : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) :
    (Finset.univ.filter fun y : Dig gp => instOf y = I ∧ leafVec y = ℓ).card =
      2 ^ (8 * gp.params.toParams.digestBytes - gp.params.toParams.k * gp.params.toParams.a) *
        (2 ^ (8 * gp.params.toParams.treeIdxBytes - (gp.params.toParams.h - gp.params.toParams.hp)) *
          2 ^ (8 * gp.params.toParams.leafIdxBytes - gp.params.toParams.hp)) := by
  classical
  set A : ℕ → Prop := fun u => ∀ j : Fin gp.params.toParams.k,
    u / 2 ^ (8 * gp.params.toParams.digestBytes - gp.params.toParams.a * (j + 1)) %
      2 ^ gp.params.toParams.a = (ℓ j : ℕ) with hA
  set B : ℕ → Prop := fun v => v % 2 ^ (gp.params.toParams.h - gp.params.toParams.hp) = (I.1 : ℕ)
    with hB
  set C : ℕ → Prop := fun w => w % 2 ^ gp.params.toParams.hp = (I.2 : ℕ) with hC
  have hPQ : ∀ y : Dig gp, (instOf y = I ∧ leafVec y = ℓ) ↔
      A (blocks y).1 ∧ (B (blocks y).2.1 ∧ C (blocks y).2.2) := by
    intro y
    rw [instOf_eq_iff, leafVec_eq_iff, hA, hB, hC]
    simp only
    tauto
  rw [Finset.filter_congr fun y _ => hPQ y,
    ← Finset.card_image_of_injective _ blocks_injective,
    ← Finset.filter_image (f := blocks) (p := fun uvw => A uvw.1 ∧ (B uvw.2.1 ∧ C uvw.2.2)),
    image_blocks]
  unfold box
  rw [Finset.filter_product A (fun vw : ℕ × ℕ => B vw.1 ∧ C vw.2), Finset.filter_product B C,
    Finset.card_product, Finset.card_product]
  have h256 : ∀ n : ℕ, (256 : ℕ) ^ n = 2 ^ (8 * n) := fun n => by
    rw [pow_mul]; norm_num
  simp only [h256]
  show ((Finset.range (2 ^ (8 * gp.params.toParams.digestBytes))).filter fun u : ℕ =>
      ∀ j : Fin gp.params.toParams.k,
        u / 2 ^ (8 * gp.params.toParams.digestBytes - gp.params.toParams.a * (j + 1)) %
          2 ^ gp.params.toParams.a = (ℓ j : ℕ)).card *
    (((Finset.range (2 ^ (8 * gp.params.toParams.treeIdxBytes))).filter fun v : ℕ =>
        v % 2 ^ (gp.params.toParams.h - gp.params.toParams.hp) = (I.1 : ℕ)).card *
      ((Finset.range (2 ^ (8 * gp.params.toParams.leafIdxBytes))).filter fun w : ℕ =>
        w % 2 ^ gp.params.toParams.hp = (I.2 : ℕ)).card) = _
  rw [card_filter_digits _ _ _ ka_le_digestBytes, card_filter_mod_pow _ _ _ hhp_le_treeIdxBytes I.1.isLt,
    card_filter_mod_pow _ _ _ hp_le_leafIdxBytes I.2.isLt]

theorem card_Dig : Fintype.card (Dig gp) = 2 ^ (8 * gp.params.toParams.m) := by
  rw [Fintype.card_congr (arrayVectorEquivFin _ _), Fintype.card_fun, Fintype.card_fin,
    ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, ← pow_mul]

/-- **Balance of the digest split**: every pair (instance, leaf vector) has the same number of
digests. -/
theorem digest_balanced' (I : Inst gp) (ℓ : Fin gp.params.toParams.k → LeafIdx gp) :
    (Finset.univ.filter fun y : Dig gp => instOf y = I ∧ leafVec y = ℓ).card *
        (Fintype.card (Inst gp) * Fintype.card (LeafIdx gp) ^ gp.params.toParams.k) =
      Fintype.card (Dig gp) := by
  rw [card_fiber, card_Dig, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul]
  have h1 := ka_le_digestBytes (gp := gp)
  have h2 := hhp_le_treeIdxBytes (gp := gp)
  have h3 := hp_le_leafIdxBytes (gp := gp)
  simp only [← pow_add]
  congr 1
  unfold SLHDSA.Params.m
  have : gp.params.toParams.a * gp.params.toParams.k = gp.params.toParams.k * gp.params.toParams.a :=
    mul_comm _ _
  omega

end SphincsG.ITSR.ITSRGRC.Proof
