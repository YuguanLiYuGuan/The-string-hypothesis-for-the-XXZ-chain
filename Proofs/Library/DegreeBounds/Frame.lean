import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Pairs

/-! Step 37. Ranks, degrees and polynomials attached to the labels of a word; frames.

* `rank_orderEmbOfFin`, `rank_lt_card`, `sum_rank`: the rank of an element of a finite set of a
  linear order, that is the number of smaller elements of the set.
* `rowDeg_single`, `rowDeg_fst`, `rowDeg_snd`, `rowPoly_single`, `rowPoly_fst`, `rowPoly_snd`:
  the degree and the polynomial attached to a single and to the two labels of a double pair.
* `natDegree_rowPoly_le`, `rowDeg_lt`: the polynomial of a label has degree at most the degree of
  the label, and the degree of a label of the word is less than `2n`.
* `Rpoly_eval_single`, `Rpoly_eval_ne`: the polynomial of the singles vanishes exactly at the
  nodes of the singles.
* `exists_frame`: the `n` labels of a word listed as singles, first labels of the doubles and
  second labels of the doubles, each family in increasing order.

Auxiliary declarations carry the prefix `frm_`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### Ranks in a finite set of a linear order -/

/-- The elements of `F` below its `i`-th element are the elements of `F` with index below
`i`. -/
theorem frm_filter_lt_orderEmbOfFin {κ : Type*} [LinearOrder κ] (F : Finset κ) {m : ℕ}
    (h : F.card = m) (i : Fin m) :
    F.filter (· < F.orderEmbOfFin h i) = (Finset.Iio i).map (F.orderEmbOfFin h).toEmbedding := by
  ext x
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨hx, hlt⟩
    have hx' : x ∈ Set.range (F.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨j, rfl⟩ := hx'
    exact ⟨j, Finset.mem_Iio.mpr ((F.orderEmbOfFin h).lt_iff_lt.mp hlt), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Finset.orderEmbOfFin_mem F h j,
      (F.orderEmbOfFin h).lt_iff_lt.mpr (Finset.mem_Iio.mp hj)⟩

theorem rank_orderEmbOfFin {κ : Type*} [LinearOrder κ] (F : Finset κ) {m : ℕ} (h : F.card = m)
    (i : Fin m) : (F.filter (· < F.orderEmbOfFin h i)).card = i := by
  rw [frm_filter_lt_orderEmbOfFin, Finset.card_map, Fin.card_Iio]

theorem rank_lt_card {κ : Type*} [LinearOrder κ] (F : Finset κ) {j : κ} (hj : j ∈ F) :
    (F.filter (· < j)).card < F.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hj, lt_irrefl j⟩)

/-- The rank is monotone. -/
theorem frm_rank_mono {κ : Type*} [LinearOrder κ] (F : Finset κ) {i j : κ} (hij : i ≤ j) :
    (F.filter (· < i)).card ≤ (F.filter (· < j)).card :=
  Finset.card_le_card fun _ hx =>
    Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hij⟩

/-- The rank is strictly monotone on the set. -/
theorem frm_rank_strictMono {κ : Type*} [LinearOrder κ] (F : Finset κ) {i j : κ} (hi : i ∈ F)
    (hij : i < j) : (F.filter (· < i)).card < (F.filter (· < j)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset fun _ hx =>
    Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hij⟩]
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, hij⟩, fun h => lt_irrefl i (Finset.mem_filter.mp h).2⟩

/-- A product over a finite set of a linear order, taken in increasing order. -/
@[to_additive /-- A sum over a finite set of a linear order, taken in increasing order. -/]
theorem frm_prod_orderEmbOfFin {κ : Type*} [LinearOrder κ] {M : Type*} [CommMonoid M]
    (F : Finset κ) {m : ℕ} (h : F.card = m) (g : κ → M) :
    ∏ i : Fin m, g (F.orderEmbOfFin h i) = ∏ j ∈ F, g j := by
  have e := Finset.prod_map Finset.univ (F.orderEmbOfFin h).toEmbedding g
  rw [Finset.map_orderEmbOfFin_univ] at e
  exact e.symm

theorem sum_rank {κ : Type*} [LinearOrder κ] (F : Finset κ) :
    2 * ∑ j ∈ F, (F.filter (· < j)).card = F.card * (F.card - 1) := by
  have h1 : ∑ i : Fin F.card, (F.filter (· < F.orderEmbOfFin rfl i)).card =
      ∑ j ∈ F, (F.filter (· < j)).card :=
    frm_sum_orderEmbOfFin F rfl fun j => (F.filter (· < j)).card
  have h2 : ∑ i : Fin F.card, (F.filter (· < F.orderEmbOfFin rfl i)).card =
      ∑ i : Fin F.card, (i : ℕ) :=
    Finset.sum_congr rfl fun i _ => rank_orderEmbOfFin F rfl i
  have h3 : ∑ i : Fin F.card, (i : ℕ) = ∑ i ∈ Finset.range F.card, i :=
    Fin.sum_univ_eq_sum_range (fun i => i) F.card
  rw [← h1, h2, h3, mul_comm, Finset.sum_range_id_mul_two]

/-- A product over the labels of a word, taken in increasing order. -/
@[to_additive /-- A sum over the labels of a word, taken in increasing order. -/]
theorem frm_prod_ord {M : Type*} [CommMonoid M] (w : Word n) (g : Fin (2*n) → M) :
    ∏ l, g (ord w l) = ∏ a ∈ w.val, g a :=
  frm_prod_orderEmbOfFin w.val w.property g

/-! ### Ranks of singles, doubles and free pairs -/

theorem frm_sglRank_lt (p : Pairing n) (w : Word n) {a : Fin (2*n)} (ha : a ∈ singles p w) :
    sglRank p w a < (singles p w).card :=
  rank_lt_card (singles p w) ha

theorem frm_dblRank_lt (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ doubles p w) :
    dblRank p w i < (doubles p w).card :=
  rank_lt_card (doubles p w) hi

theorem frm_freeRank_lt (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ freePairs p w) :
    freeRank p w i < (freePairs p w).card :=
  rank_lt_card (freePairs p w) hi

/-- The rank of the `s`-th single is `s`. -/
theorem frm_sglRank_orderEmbOfFin (p : Pairing n) (w : Word n) {k : ℕ}
    (hk : (singles p w).card = k) (s : Fin k) :
    sglRank p w ((singles p w).orderEmbOfFin hk s) = s :=
  rank_orderEmbOfFin (singles p w) hk s

/-- The rank of the `j`-th double pair among the doubles is `j`. -/
theorem frm_dblRank_orderEmbOfFin (p : Pairing n) (w : Word n) {b : ℕ}
    (hb : (doubles p w).card = b) (j : Fin b) :
    dblRank p w ((doubles p w).orderEmbOfFin hb j) = j :=
  rank_orderEmbOfFin (doubles p w) hb j

/-- The rank of the `j`-th free pair is `j`. -/
theorem frm_freeRank_orderEmbOfFin (p : Pairing n) (w : Word n) {m : ℕ}
    (hm : (freePairs p w).card = m) (j : Fin m) :
    freeRank p w ((freePairs p w).orderEmbOfFin hm j) = j :=
  rank_orderEmbOfFin (freePairs p w) hm j

theorem frm_sum_sglRank (p : Pairing n) (w : Word n) :
    2 * ∑ a ∈ singles p w, sglRank p w a = (singles p w).card * ((singles p w).card - 1) :=
  sum_rank (singles p w)

theorem frm_sum_dblRank (p : Pairing n) (w : Word n) :
    2 * ∑ i ∈ doubles p w, dblRank p w i = (doubles p w).card * ((doubles p w).card - 1) :=
  sum_rank (doubles p w)

theorem frm_sum_freeRank (p : Pairing n) (w : Word n) :
    2 * ∑ i ∈ freePairs p w, freeRank p w i =
      (freePairs p w).card * ((freePairs p w).card - 1) :=
  sum_rank (freePairs p w)

/-- The rank among the doubles is at most the rank among the free pairs. -/
theorem frm_dblRank_le_freeRank (p : Pairing n) (w : Word n) (i : Fin n) :
    dblRank p w i ≤ freeRank p w i :=
  Finset.card_le_card (Finset.filter_subset_filter _ (doubles_subset_freePairs p w))

/-- The rank among the free pairs increases strictly along the free pairs. -/
theorem frm_freeRank_strictMono (p : Pairing n) (w : Word n) {i j : Fin n}
    (hi : i ∈ freePairs p w) (hij : i < j) : freeRank p w i < freeRank p w j :=
  frm_rank_strictMono (freePairs p w) hi hij

/-- The rank among the doubles increases strictly along the doubles. -/
theorem frm_dblRank_strictMono (p : Pairing n) (w : Word n) {i j : Fin n}
    (hi : i ∈ doubles p w) (hij : i < j) : dblRank p w i < dblRank p w j :=
  frm_rank_strictMono (doubles p w) hi hij

/-- The rank among the singles increases strictly along the singles. -/
theorem frm_sglRank_strictMono (p : Pairing n) (w : Word n) {a c : Fin (2*n)}
    (ha : a ∈ singles p w) (hac : a < c) : sglRank p w a < sglRank p w c :=
  frm_rank_strictMono (singles p w) ha hac

/-- The rank among the free pairs depends only on the singles. -/
theorem frm_freeRank_congr (p : Pairing n) {w w' : Word n} (h : singles p w = singles p w') :
    freeRank p w = freeRank p w' := by
  funext i
  unfold freeRank
  rw [(group_data p h).1]

/-- The rank among the singles depends only on the singles. -/
theorem frm_sglRank_congr (p : Pairing n) {w w' : Word n} (h : singles p w = singles p w') :
    sglRank p w = sglRank p w' := by
  funext a
  unfold sglRank
  rw [h]

/-! ### The degrees and the polynomials of the labels -/

theorem rowDeg_single (p : Pairing n) (w : Word n) {a : Fin (2*n)} (ha : a ∈ singles p w) :
    rowDeg p w a = sglRank p w a :=
  pair_rowDeg_single p w ha

theorem rowDeg_fst (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ doubles p w) :
    rowDeg p w (p (i, true)) = (singles p w).card + 2 * freeRank p w i :=
  pair_rowDeg_true p w hi

theorem rowDeg_snd (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ doubles p w) :
    rowDeg p w (p (i, false)) = (singles p w).card + (2 * dblRank p w i + 1) :=
  pair_rowDeg_false p w hi

theorem rowPoly_single (p : Pairing n) (w : Word n) {a : Fin (2*n)} (ha : a ∈ singles p w) :
    rowPoly p w a = X ^ sglRank p w a :=
  pair_rowPoly_single p w ha

theorem rowPoly_fst (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ doubles p w) :
    rowPoly p w (p (i, true)) = Rpoly p w * X ^ (2 * freeRank p w i) :=
  pair_rowPoly_true p w hi

theorem rowPoly_snd (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ doubles p w) :
    rowPoly p w (p (i, false)) = Rpoly p w * X ^ (2 * dblRank p w i + 1) :=
  pair_rowPoly_false p w hi

/-- The polynomial of the singles is monic. -/
theorem frm_Rpoly_monic (p : Pairing n) (w : Word n) : (Rpoly p w).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (node p a)

theorem frm_Rpoly_ne_zero (p : Pairing n) (w : Word n) : Rpoly p w ≠ 0 :=
  (frm_Rpoly_monic p w).ne_zero

/-- The polynomial of the singles has as degree the number of singles. -/
theorem frm_natDegree_Rpoly (p : Pairing n) (w : Word n) :
    (Rpoly p w).natDegree = (singles p w).card := by
  unfold Rpoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (node p a)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

/-- The degree of a label whose partner is in the word is at least the number of singles. -/
theorem frm_card_singles_le_rowDeg (p : Pairing n) (w : Word n) {a : Fin (2*n)}
    (h : partner p a ∈ w.val) : (singles p w).card ≤ rowDeg p w a := by
  unfold rowDeg
  rw [ite_eq_left h]
  exact Nat.le_add_right _ _

/-- The polynomial of a label is monic. -/
theorem frm_rowPoly_monic (p : Pairing n) (w : Word n) (a : Fin (2*n)) :
    (rowPoly p w a).Monic := by
  unfold rowPoly
  by_cases h : partner p a ∈ w.val
  · rw [ite_eq_left h]
    exact (frm_Rpoly_monic p w).mul (Polynomial.monic_X_pow _)
  · rw [ite_eq_right h]
    exact Polynomial.monic_X_pow _

/-- The polynomial of a label has exactly the degree of the label. -/
theorem frm_natDegree_rowPoly (p : Pairing n) (w : Word n) (a : Fin (2*n)) :
    (rowPoly p w a).natDegree = rowDeg p w a := by
  by_cases h : partner p a ∈ w.val
  · have hk := frm_card_singles_le_rowDeg p w h
    unfold rowPoly
    rw [ite_eq_left h, (frm_Rpoly_monic p w).natDegree_mul (Polynomial.monic_X_pow _),
      frm_natDegree_Rpoly, Polynomial.natDegree_X_pow]
    exact Nat.add_sub_cancel' hk
  · unfold rowPoly
    rw [ite_eq_right h, Polynomial.natDegree_X_pow]

theorem natDegree_rowPoly_le (p : Pairing n) (w : Word n) (a : Fin (2*n)) :
    (rowPoly p w a).natDegree ≤ rowDeg p w a :=
  (frm_natDegree_rowPoly p w a).le

theorem rowDeg_lt (p : Pairing n) (w : Word n) {a : Fin (2*n)} (ha : a ∈ w.val) :
    rowDeg p w a < 2*n := by
  have hc := card_decomp p w
  have hf := card_freePairs p w
  rcases (pair_mem_word_iff p w a).mp ha with hs | hd
  · have h := frm_sglRank_lt p w hs
    rw [rowDeg_single p w hs]
    omega
  · have ha' := pair_apply_pairOf p a
    cases hc2 : (p.symm a).2
    · rw [hc2] at ha'
      have h := frm_dblRank_lt p w hd
      rw [← ha', rowDeg_snd p w hd]
      omega
    · rw [hc2] at ha'
      have h := frm_freeRank_lt p w (doubles_subset_freePairs p w hd)
      rw [← ha', rowDeg_fst p w hd]
      omega

theorem Rpoly_eval_single (p : Pairing n) (w : Word n) {a : Fin (2*n)} (ha : a ∈ singles p w) :
    (Rpoly p w).eval (node p a) = 0 := by
  unfold Rpoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero ha ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

theorem Rpoly_eval_ne (p : Pairing n) (w : Word n) {a : Fin (2*n)} (ha : a ∉ singles p w) :
    (Rpoly p w).eval (node p a) ≠ 0 := by
  unfold Rpoly
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro c hc
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  intro h
  have hac : a = c := node_injective p (sub_eq_zero.mp h)
  exact ha (hac ▸ hc)

/-- The degree of the `s`-th single is `s`. -/
theorem frm_rowDeg_orderEmb_single (p : Pairing n) (w : Word n) {k : ℕ}
    (hk : (singles p w).card = k) (s : Fin k) :
    rowDeg p w ((singles p w).orderEmbOfFin hk s) = s := by
  rw [rowDeg_single p w (Finset.orderEmbOfFin_mem _ hk s), frm_sglRank_orderEmbOfFin]

/-- The degree of the first label of the `j`-th double pair. -/
theorem frm_rowDeg_orderEmb_fst (p : Pairing n) (w : Word n) {b : ℕ}
    (hb : (doubles p w).card = b) (j : Fin b) :
    rowDeg p w (p ((doubles p w).orderEmbOfFin hb j, true)) =
      (singles p w).card + 2 * freeRank p w ((doubles p w).orderEmbOfFin hb j) :=
  rowDeg_fst p w (Finset.orderEmbOfFin_mem _ hb j)

/-- The degree of the second label of the `j`-th double pair is `k + 2 j + 1`. -/
theorem frm_rowDeg_orderEmb_snd (p : Pairing n) (w : Word n) {b : ℕ}
    (hb : (doubles p w).card = b) (j : Fin b) :
    rowDeg p w (p ((doubles p w).orderEmbOfFin hb j, false)) =
      (singles p w).card + (2 * (j : ℕ) + 1) := by
  rw [rowDeg_snd p w (Finset.orderEmbOfFin_mem _ hb j), frm_dblRank_orderEmbOfFin]

/-- The polynomial of the `s`-th single is `X ^ s`. -/
theorem frm_rowPoly_orderEmb_single (p : Pairing n) (w : Word n) {k : ℕ}
    (hk : (singles p w).card = k) (s : Fin k) :
    rowPoly p w ((singles p w).orderEmbOfFin hk s) = X ^ (s : ℕ) := by
  rw [rowPoly_single p w (Finset.orderEmbOfFin_mem _ hk s), frm_sglRank_orderEmbOfFin]

/-- The polynomial of the first label of the `j`-th double pair. -/
theorem frm_rowPoly_orderEmb_fst (p : Pairing n) (w : Word n) {b : ℕ}
    (hb : (doubles p w).card = b) (j : Fin b) :
    rowPoly p w (p ((doubles p w).orderEmbOfFin hb j, true)) =
      Rpoly p w * X ^ (2 * freeRank p w ((doubles p w).orderEmbOfFin hb j)) :=
  rowPoly_fst p w (Finset.orderEmbOfFin_mem _ hb j)

/-- The polynomial of the second label of the `j`-th double pair is `R X ^ (2 j + 1)`. -/
theorem frm_rowPoly_orderEmb_snd (p : Pairing n) (w : Word n) {b : ℕ}
    (hb : (doubles p w).card = b) (j : Fin b) :
    rowPoly p w (p ((doubles p w).orderEmbOfFin hb j, false)) =
      Rpoly p w * X ^ (2 * (j : ℕ) + 1) := by
  rw [rowPoly_snd p w (Finset.orderEmbOfFin_mem _ hb j), frm_dblRank_orderEmbOfFin]

/-- The total degree of a word as a sum over its increasing enumeration. -/
theorem frm_degSum_ord (p : Pairing n) (w : Word n) :
    ∑ l, rowDeg p w (ord w l) = degSum p w :=
  frm_sum_ord w (rowDeg p w)

/-- The value of the polynomial of the singles at a node, as a product. -/
theorem frm_Rpoly_eval (p : Pairing n) (w : Word n) (y : ℝ) :
    (Rpoly p w).eval y = ∏ a ∈ singles p w, (y - node p a) := by
  unfold Rpoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- The labels of a double pair are not singles. -/
theorem frm_not_mem_singles (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ doubles p w)
    (c : Bool) : p (i, c) ∉ singles p w := by
  intro h
  have h2 := ((mem_singles p w _).mp h).2
  rw [pair_partner_apply] at h2
  cases c
  · exact h2 ((mem_doubles p w i).mp hi).1
  · exact h2 ((mem_doubles p w i).mp hi).2

/-- The polynomial of the singles does not vanish at the nodes of a double pair. -/
theorem frm_Rpoly_eval_double_ne (p : Pairing n) (w : Word n) {i : Fin n}
    (hi : i ∈ doubles p w) (c : Bool) : (Rpoly p w).eval (node p (p (i, c))) ≠ 0 :=
  Rpoly_eval_ne p w (frm_not_mem_singles p w hi c)

/-- Twice the total degree of a word with `k` singles and `b` doubles:
`k (k - 1) + 4 k b + 2 b² + 4 ∑ (rank among the free pairs)`, the sum over the doubles. -/
theorem frm_two_mul_degSum (p : Pairing n) (w : Word n) :
    2 * degSum p w = (singles p w).card * ((singles p w).card - 1) +
      4 * ((singles p w).card * (doubles p w).card) + 2 * (doubles p w).card ^ 2 +
      4 * ∑ i ∈ doubles p w, freeRank p w i := by
  have h1 := frm_sum_sglRank p w
  have h2 := frm_sum_dblRank p w
  have h3 : ∑ i ∈ doubles p w, (((singles p w).card + 2 * freeRank p w i) +
        ((singles p w).card + (2 * dblRank p w i + 1))) =
      2 * ((singles p w).card * (doubles p w).card) + 2 * ∑ i ∈ doubles p w, freeRank p w i +
        2 * ∑ i ∈ doubles p w, dblRank p w i + (doubles p w).card := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, mul_one]
    ring
  have h4 : (doubles p w).card * ((doubles p w).card - 1) + (doubles p w).card =
      (doubles p w).card ^ 2 := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self _), sq]
  rw [pair_degSum, h3]
  omega

/-! ### Frames -/

/-- The labels of a word listed as singles, first labels of the doubles and second labels of
the doubles, each family in increasing order. -/
def frm_label (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) : Fin k ⊕ (Fin b ⊕ Fin b) → Fin (2*n) :=
  Sum.elim (fun s => (singles p w).orderEmbOfFin hk s)
    (Sum.elim (fun j => p ((doubles p w).orderEmbOfFin hb j, true))
      (fun j => p ((doubles p w).orderEmbOfFin hb j, false)))

@[simp] theorem frm_label_inl (p : Pairing n) (w : Word n) {k b : ℕ}
    (hk : (singles p w).card = k) (hb : (doubles p w).card = b) (s : Fin k) :
    frm_label p w hk hb (Sum.inl s) = (singles p w).orderEmbOfFin hk s := rfl

@[simp] theorem frm_label_fst (p : Pairing n) (w : Word n) {k b : ℕ}
    (hk : (singles p w).card = k) (hb : (doubles p w).card = b) (j : Fin b) :
    frm_label p w hk hb (Sum.inr (Sum.inl j)) = p ((doubles p w).orderEmbOfFin hb j, true) := rfl

@[simp] theorem frm_label_snd (p : Pairing n) (w : Word n) {k b : ℕ}
    (hk : (singles p w).card = k) (hb : (doubles p w).card = b) (j : Fin b) :
    frm_label p w hk hb (Sum.inr (Sum.inr j)) = p ((doubles p w).orderEmbOfFin hb j, false) := rfl

theorem frm_label_mem (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) (x : Fin k ⊕ (Fin b ⊕ Fin b)) :
    frm_label p w hk hb x ∈ w.val := by
  rcases x with s | j | j
  · exact pair_singles_subset p w (Finset.orderEmbOfFin_mem _ hk s)
  · exact ((mem_doubles p w _).mp (Finset.orderEmbOfFin_mem _ hb j)).1
  · exact ((mem_doubles p w _).mp (Finset.orderEmbOfFin_mem _ hb j)).2

theorem frm_label_injective (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) : Function.Injective (frm_label p w hk hb) := by
  have hs : ∀ s : Fin k, (singles p w).orderEmbOfFin hk s ∈ singles p w := fun s =>
    Finset.orderEmbOfFin_mem _ hk s
  have hd : ∀ j : Fin b, (doubles p w).orderEmbOfFin hb j ∈ doubles p w := fun j =>
    Finset.orderEmbOfFin_mem _ hb j
  intro x y h
  rcases x with s | j | j <;> rcases y with s' | j' | j'
  · rw [frm_label_inl, frm_label_inl] at h
    rw [((singles p w).orderEmbOfFin hk).injective h]
  · rw [frm_label_inl, frm_label_fst] at h
    exact absurd (h ▸ hs s) (frm_not_mem_singles p w (hd j') true)
  · rw [frm_label_inl, frm_label_snd] at h
    exact absurd (h ▸ hs s) (frm_not_mem_singles p w (hd j') false)
  · rw [frm_label_fst, frm_label_inl] at h
    exact absurd (h ▸ hs s') (frm_not_mem_singles p w (hd j) true)
  · rw [frm_label_fst, frm_label_fst] at h
    rw [((doubles p w).orderEmbOfFin hb).injective (Prod.mk.inj (p.injective h)).1]
  · rw [frm_label_fst, frm_label_snd] at h
    exact absurd (Prod.mk.inj (p.injective h)).2 (by simp)
  · rw [frm_label_snd, frm_label_inl] at h
    exact absurd (h ▸ hs s') (frm_not_mem_singles p w (hd j) false)
  · rw [frm_label_snd, frm_label_fst] at h
    exact absurd (Prod.mk.inj (p.injective h)).2 (by simp)
  · rw [frm_label_snd, frm_label_snd] at h
    rw [((doubles p w).orderEmbOfFin hb).injective (Prod.mk.inj (p.injective h)).1]

/-- The position of a listed label in the increasing enumeration of the word. -/
def frm_pos (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) (x : Fin k ⊕ (Fin b ⊕ Fin b)) : Fin n :=
  Classical.choose (exists_ord (frm_label_mem p w hk hb x))

theorem frm_ord_pos (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) (x : Fin k ⊕ (Fin b ⊕ Fin b)) :
    ord w (frm_pos p w hk hb x) = frm_label p w hk hb x :=
  Classical.choose_spec (exists_ord (frm_label_mem p w hk hb x))

theorem frm_pos_bijective (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) : Function.Bijective (frm_pos p w hk hb) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    apply frm_label_injective p w hk hb
    rw [← frm_ord_pos p w hk hb x, ← frm_ord_pos p w hk hb y, h]
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    have h := card_decomp p w
    omega

/-- The frame of a word: the bijection from the list of its singles, first labels of the
doubles and second labels of the doubles onto the positions in its increasing enumeration. -/
def frm_frame (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) : Fin k ⊕ (Fin b ⊕ Fin b) ≃ Fin n :=
  Equiv.ofBijective (frm_pos p w hk hb) (frm_pos_bijective p w hk hb)

theorem frm_ord_frame (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) (x : Fin k ⊕ (Fin b ⊕ Fin b)) :
    ord w (frm_frame p w hk hb x) = frm_label p w hk hb x :=
  frm_ord_pos p w hk hb x

/-- Every label of the word is listed. -/
theorem frm_exists_label (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) {a : Fin (2*n)} (ha : a ∈ w.val) :
    ∃ x, frm_label p w hk hb x = a := by
  obtain ⟨l, rfl⟩ := exists_ord ha
  obtain ⟨x, rfl⟩ := (frm_frame p w hk hb).surjective l
  exact ⟨x, (frm_ord_frame p w hk hb x).symm⟩

/-- A product over the labels of a word, taken along the list of singles, first labels of the
doubles and second labels of the doubles. -/
@[to_additive /-- A sum over the labels of a word, taken along the list of singles, first
labels of the doubles and second labels of the doubles. -/]
theorem frm_prod_label {M : Type*} [CommMonoid M] (p : Pairing n) (w : Word n) {k b : ℕ}
    (hk : (singles p w).card = k) (hb : (doubles p w).card = b) (g : Fin (2*n) → M) :
    ∏ x, g (frm_label p w hk hb x) = ∏ a ∈ w.val, g a := by
  rw [← frm_prod_ord w g, ← Equiv.prod_comp (frm_frame p w hk hb) fun l => g (ord w l)]
  exact Finset.prod_congr rfl fun x _ => by rw [frm_ord_frame]

theorem exists_frame (p : Pairing n) (w : Word n) (k b : ℕ) (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) :
    ∃ e : Fin k ⊕ (Fin b ⊕ Fin b) ≃ Fin n,
      (∀ s, ord w (e (Sum.inl s)) = (singles p w).orderEmbOfFin hk s) ∧
      (∀ j, ord w (e (Sum.inr (Sum.inl j))) = p ((doubles p w).orderEmbOfFin hb j, true)) ∧
      (∀ j, ord w (e (Sum.inr (Sum.inr j))) = p ((doubles p w).orderEmbOfFin hb j, false)) :=
  ⟨frm_frame p w hk hb, fun s => frm_ord_frame p w hk hb (Sum.inl s),
    fun j => frm_ord_frame p w hk hb (Sum.inr (Sum.inl j)),
    fun j => frm_ord_frame p w hk hb (Sum.inr (Sum.inr j))⟩

end XXZ.Step37
