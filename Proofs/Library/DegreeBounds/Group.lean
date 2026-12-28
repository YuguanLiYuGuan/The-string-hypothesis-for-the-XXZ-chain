import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Alternant
import XXZ.Step37Compound
import XXZ.Step37Block
import XXZ.Step37Pairs
import XXZ.Step37Frame

/-! Step 37. The key rank theorem: the Slater frame inside a group of words.

Words are grouped by their singles. For every word `q` the alternant expansion of the polynomials
`rowPoly p q` gives a vector `grp_e p q` on the site words, supported on the site words of
position sum at most `degSum p q`.

* `grp_eval`: for `w`, `q` in the same group, the coordinate of `grp_e p q` on the Slater vector
  of `w` is `grp_sgn p q * grp_Cw p w * gvDet …`, a sign depending only on `q`, a nonzero factor
  depending only on `w`, and a generalized Vandermonde minor in the squares of the nodes of the
  doubles of `w`, with the ranks of the doubles of `q` among the free pairs as exponents.
* `group_rank`: the matrix of these coordinates, truncated to the pairs `(w, q)` in the same
  group, is nonsingular.
* `group_rank_threshold`: inside a group, the group components of the site vectors of position
  sum at most `a` span a space of dimension at least the number of words `q` of the group with
  `degSum p q ≤ a`.

Auxiliary declarations carry the prefix `grp_`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### The polynomials of a word and their alternant coefficients -/

/-- The polynomials of the labels of `q`, in increasing order of the labels. -/
def grp_g (p : Pairing n) (q : Word n) (i : Fin n) : ℝ[X] := rowPoly p q (ord q i)

theorem grp_natDegree_g (p : Pairing n) (q : Word n) (i : Fin n) :
    (grp_g p q i).natDegree = rowDeg p q (ord q i) :=
  frm_natDegree_rowPoly p q (ord q i)

theorem grp_natDegree_g_lt (p : Pairing n) (q : Word n) (i : Fin n) :
    (grp_g p q i).natDegree < 2*n := by
  rw [grp_natDegree_g]
  exact rowDeg_lt p q (ord_mem q i)

theorem grp_sum_natDegree_g (p : Pairing n) (q : Word n) :
    ∑ i, (grp_g p q i).natDegree = degSum p q := by
  rw [← frm_degSum_ord p q]
  exact Finset.sum_congr rfl fun i _ => grp_natDegree_g p q i

/-- The vector attached to the word `q`: the coefficients of the alternant expansion of the
polynomials of `q`, a function of the site word `s`. -/
def grp_e (p : Pairing n) (q s : Word n) : ℝ :=
  ((alt_coeffMatrix (grp_g p q)).submatrix id (ord s)).det

/-- The vector of `q` is supported on the site words of position sum at most `degSum p q`. -/
theorem grp_e_support (p : Pairing n) (q s : Word n) (h : grp_e p q s ≠ 0) :
    posSum s ≤ degSum p q := by
  rw [← grp_sum_natDegree_g p q]
  exact alt_support (grp_g p q) s h

/-- The coordinate of the vector of `q` on the Slater vector of `w`. -/
theorem grp_e_sum (p : Pairing n) (q w : Word n) :
    ∑ s, slaterMatrix p s w * grp_e p q s =
      (∏ a ∈ w.val, lead p a) *
        (Matrix.of fun i l : Fin n => (grp_g p q i).eval (node p (ord w l))).det := by
  rw [← alt_expansion_eq p (grp_g p q) (grp_natDegree_g_lt p q) w]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-! ### Signs of frames -/

/-- The sign of a frame `f` relative to a reference frame `f0`. -/
def grp_eps {m : Type*} (f0 f : m ≃ Fin n) : ℝ :=
  ((Equiv.Perm.sign (f0.symm.trans f) : ℤ) : ℝ)

theorem grp_eps_mul_self {m : Type*} (f0 f : m ≃ Fin n) : grp_eps f0 f * grp_eps f0 f = 1 := by
  unfold grp_eps
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

theorem grp_eps_ne_zero {m : Type*} (f0 f : m ≃ Fin n) : grp_eps f0 f ≠ 0 := by
  intro h
  have h1 := grp_eps_mul_self f0 f
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- Reindexing the rows and the columns of a square matrix by two frames multiplies the
determinant by the signs of the two frames. -/
theorem grp_det_submatrix {m : Type*} [Fintype m] [DecidableEq m] (f0 f1 f2 : m ≃ Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.submatrix f1 f2).det = grp_eps f0 f1 * grp_eps f0 f2 * A.det := by
  have h : A.submatrix f1 f2 =
      ((A.submatrix (f0.symm.trans f1) id).submatrix id (f0.symm.trans f2)).submatrix f0 f0 := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_permute', Matrix.det_permute]
  unfold grp_eps
  ring

/-- A reference frame, depending only on the numbers of singles and of doubles. -/
def grp_ref (k b : ℕ) (h : k + 2 * b = n) : Fin k ⊕ (Fin b ⊕ Fin b) ≃ Fin n :=
  ((Equiv.sumCongr (Equiv.refl (Fin k)) (finSumFinEquiv (m := b) (n := b))).trans
    (finSumFinEquiv (m := k) (n := b + b))).trans (finCongr (by omega))

/-- The sign of the frame of a word. -/
def grp_sgn (p : Pairing n) (q : Word n) : ℝ :=
  grp_eps (grp_ref (singles p q).card (doubles p q).card (card_decomp p q))
    (frm_frame p q rfl rfl)

theorem grp_sgn_eq (p : Pairing n) (q : Word n) {k b : ℕ} (hk : (singles p q).card = k)
    (hb : (doubles p q).card = b) (h : k + 2 * b = n) :
    grp_sgn p q = grp_eps (grp_ref k b h) (frm_frame p q hk hb) := by
  subst hk hb
  rfl

theorem grp_sgn_mul_self (p : Pairing n) (q : Word n) : grp_sgn p q * grp_sgn p q = 1 :=
  grp_eps_mul_self _ _

theorem grp_sgn_ne_zero (p : Pairing n) (q : Word n) : grp_sgn p q ≠ 0 :=
  grp_eps_ne_zero _ _

/-! ### The matrix of a pair of words of the same group, in the frames -/

/-- The nodes of the singles of `w`, in increasing order of the labels. -/
def grp_u (p : Pairing n) (w : Word n) {k : ℕ} (hk : (singles p w).card = k) (s : Fin k) : ℝ :=
  node p ((singles p w).orderEmbOfFin hk s)

/-- The nodes of the first labels of the doubles of `w`, in increasing order of the pairs. -/
def grp_y (p : Pairing n) (w : Word n) {b : ℕ} (hb : (doubles p w).card = b) (j : Fin b) : ℝ :=
  node p (p ((doubles p w).orderEmbOfFin hb j, true))

theorem grp_u_injective (p : Pairing n) (w : Word n) {k : ℕ} (hk : (singles p w).card = k) :
    Function.Injective (grp_u p w hk) := fun _ _ h =>
  ((singles p w).orderEmbOfFin hk).injective (node_injective p h)

theorem grp_y_sq_injective (p : Pairing n) (w : Word n) {b : ℕ} (hb : (doubles p w).card = b) :
    Function.Injective fun j : Fin b => grp_y p w hb j ^ 2 := fun _ _ h =>
  ((doubles p w).orderEmbOfFin hb).injective (node_sq_injective p h)

/-- The polynomials of the labels of a word, listed along its frame. -/
theorem grp_rowPoly_label (p : Pairing n) (q : Word n) {k b : ℕ} (hk : (singles p q).card = k)
    (hb : (doubles p q).card = b) (r : Fin k ⊕ (Fin b ⊕ Fin b)) :
    rowPoly p q (frm_label p q hk hb r) =
      Sum.elim (fun s : Fin k => (X : ℝ[X]) ^ (s : ℕ))
        (Sum.elim
          (fun i : Fin b => Rpoly p q * X ^ (2 * freeRank p q ((doubles p q).orderEmbOfFin hb i)))
          (fun i : Fin b => Rpoly p q * X ^ (2 * (i : ℕ) + 1))) r := by
  rcases r with s | i | i
  · exact frm_rowPoly_orderEmb_single p q hk s
  · exact frm_rowPoly_orderEmb_fst p q hb i
  · exact frm_rowPoly_orderEmb_snd p q hb i

/-- The nodes of the labels of a word, listed along its frame. -/
theorem grp_node_label (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) (c : Fin k ⊕ (Fin b ⊕ Fin b)) :
    node p (frm_label p w hk hb c) =
      Sum.elim (grp_u p w hk) (Sum.elim (grp_y p w hb) (fun j => - grp_y p w hb j)) c := by
  rcases c with s | j | j
  · rfl
  · rfl
  · show node p (p ((doubles p w).orderEmbOfFin hb j, false)) =
      - node p (p ((doubles p w).orderEmbOfFin hb j, true))
    rw [pair_node_false, pair_node_true]

/-- In the frames of `q` (rows) and of `w` (columns), the matrix of the values of the
polynomials of `q` at the nodes of `w` is the matrix of `block_det`. -/
theorem grp_submatrix_eq (p : Pairing n) (q w : Word n) {k b : ℕ} (hkq : (singles p q).card = k)
    (hbq : (doubles p q).card = b) (hkw : (singles p w).card = k) (hbw : (doubles p w).card = b) :
    (Matrix.of fun i l : Fin n => (grp_g p q i).eval (node p (ord w l))).submatrix
        (frm_frame p q hkq hbq) (frm_frame p w hkw hbw) =
      Matrix.of fun (r c : Fin k ⊕ (Fin b ⊕ Fin b)) =>
        (Sum.elim (fun s : Fin k => (X : ℝ[X]) ^ (s : ℕ))
          (Sum.elim
            (fun i : Fin b =>
              Rpoly p q * X ^ (2 * freeRank p q ((doubles p q).orderEmbOfFin hbq i)))
            (fun i : Fin b => Rpoly p q * X ^ (2 * (i : ℕ) + 1))) r).eval
          (Sum.elim (grp_u p w hkw) (Sum.elim (grp_y p w hbw) (fun j => - grp_y p w hbw j)) c) := by
  ext r c
  simp only [Matrix.submatrix_apply, Matrix.of_apply, grp_g]
  rw [frm_ord_frame, frm_ord_frame, grp_rowPoly_label, grp_node_label]

/-- `block_det` with the monomials `X ^ s` in the first rows and the exponents `2 i + 1` in the
last rows. -/
theorem grp_block_det (k b : ℕ) (u : Fin k → ℝ) (y : Fin b → ℝ) (R : ℝ[X])
    (hR : ∀ s, R.eval (u s) = 0) (ee : Fin b → ℕ) :
    (Matrix.of fun (r c : Fin k ⊕ (Fin b ⊕ Fin b)) =>
        (Sum.elim (fun s : Fin k => (X : ℝ[X]) ^ (s : ℕ))
          (Sum.elim (fun i : Fin b => R * X ^ (2 * ee i))
            (fun i : Fin b => R * X ^ (2 * (i : ℕ) + 1))) r).eval
          (Sum.elim u (Sum.elim y (fun j => - y j)) c)).det
      = (Matrix.of fun s s' : Fin k => u s' ^ (s : ℕ)).det
        * (∏ j, (R.eval (y j) * R.eval (- y j)))
        * (-2) ^ b * (∏ j, y j)
        * (Matrix.of fun i j : Fin b => (y j ^ 2) ^ ee i).det
        * (Matrix.of fun i j : Fin b => (y j ^ 2) ^ (i : ℕ)).det := by
  have hP : (Matrix.of fun s s' : Fin k => ((X : ℝ[X]) ^ (s : ℕ)).eval (u s')) =
      Matrix.of fun s s' : Fin k => u s' ^ (s : ℕ) := by
    ext s s'
    rw [Matrix.of_apply, Matrix.of_apply, eval_pow, eval_X]
  rw [← hP]
  exact block_det k b u y R hR (fun s : Fin k => (X : ℝ[X]) ^ (s : ℕ)) ee
    (fun i : Fin b => (i : ℕ))

/-- A transposed Vandermonde determinant with distinct nodes is not zero. -/
theorem grp_vandermonde_ne_zero {k : ℕ} (v : Fin k → ℝ) (hv : Function.Injective v) :
    (Matrix.of fun s s' : Fin k => v s' ^ (s : ℕ)).det ≠ 0 := by
  have h : (Matrix.of fun s s' : Fin k => v s' ^ (s : ℕ)) = (Matrix.vandermonde v).transpose := by
    ext s s'
    rw [Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
  rw [h, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hv

/-- The factor of the block determinant that depends only on the word of the columns. -/
def grp_K (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) : ℝ :=
  (Matrix.of fun s s' : Fin k => grp_u p w hk s' ^ (s : ℕ)).det
    * (∏ j, ((Rpoly p w).eval (grp_y p w hb j) * (Rpoly p w).eval (- grp_y p w hb j)))
    * (-2) ^ b * (∏ j, grp_y p w hb j)
    * (Matrix.of fun i j : Fin b => (grp_y p w hb j ^ 2) ^ (i : ℕ)).det

theorem grp_K_ne_zero (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) : grp_K p w hk hb ≠ 0 := by
  have hd : ∀ j : Fin b, (doubles p w).orderEmbOfFin hb j ∈ doubles p w := fun j =>
    Finset.orderEmbOfFin_mem _ hb j
  have h1 := grp_vandermonde_ne_zero (grp_u p w hk) (grp_u_injective p w hk)
  have h2 : (∏ j, ((Rpoly p w).eval (grp_y p w hb j) * (Rpoly p w).eval (- grp_y p w hb j)))
      ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero ?_ ?_
    · exact frm_Rpoly_eval_double_ne p w (hd j) true
    · have h := frm_Rpoly_eval_double_ne p w (hd j) false
      rw [pair_node_false, ← pair_node_true p] at h
      exact h
  have h3 : ((-2 : ℝ)) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4 : (∏ j, grp_y p w hb j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => node_ne_zero p _
  have h5 := grp_vandermonde_ne_zero (fun j : Fin b => grp_y p w hb j ^ 2)
    (grp_y_sq_injective p w hb)
  unfold grp_K
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5

/-- The generalized Vandermonde minor of a group: nodes the squares of the nodes of the pairs,
exponents the ranks among the free pairs of `q`. -/
def grp_gv (p : Pairing n) (q : Word n) (I J : Finset (Fin n)) : ℝ :=
  gvDet (fun i : Fin n => (node p (p (i, true))) ^ 2)
    (fun j => ((freePairs p q).filter (· < j)).card) I J

/-- The minor depends only on the group. -/
theorem grp_gv_congr (p : Pairing n) {q q' : Word n} (h : singles p q = singles p q') :
    grp_gv p q = grp_gv p q' := by
  funext I J
  unfold grp_gv
  rw [(group_data p h).1]

/-- The determinant in the frames: a factor depending only on `w`, times a generalized
Vandermonde minor. -/
theorem grp_det_frame (p : Pairing n) (q w : Word n) {k b : ℕ} (hkq : (singles p q).card = k)
    (hbq : (doubles p q).card = b) (hkw : (singles p w).card = k) (hbw : (doubles p w).card = b)
    (hs : singles p w = singles p q) :
    ((Matrix.of fun i l : Fin n => (grp_g p q i).eval (node p (ord w l))).submatrix
        (frm_frame p q hkq hbq) (frm_frame p w hkw hbw)).det =
      grp_K p w hkw hbw * grp_gv p q (doubles p q) (doubles p w) := by
  have hR : ∀ s, (Rpoly p q).eval (grp_u p w hkw s) = 0 := by
    intro s
    have hm : (singles p w).orderEmbOfFin hkw s ∈ singles p q := by
      rw [← hs]
      exact Finset.orderEmbOfFin_mem _ hkw s
    exact Rpoly_eval_single p q hm
  have hE : (Matrix.of fun i j : Fin b =>
        (grp_y p w hbw j ^ 2) ^ freeRank p q ((doubles p q).orderEmbOfFin hbq i)).det =
      grp_gv p q (doubles p q) (doubles p w) :=
    (cmp_gvDet_eq (fun i : Fin n => (node p (p (i, true))) ^ 2)
      (fun j => ((freePairs p q).filter (· < j)).card) hbq hbw).symm
  rw [grp_submatrix_eq p q w hkq hbq hkw hbw,
    grp_block_det k b (grp_u p w hkw) (grp_y p w hbw) (Rpoly p q) hR
      (fun i => freeRank p q ((doubles p q).orderEmbOfFin hbq i)), hE]
  unfold grp_K
  rw [pair_Rpoly_congr p hs]
  ring

theorem grp_alg {εq εw L A K g : ℝ} (hq : εq * εq = 1) (hw : εw * εw = 1)
    (h2 : K * g = εq * εw * A) : L * A = εq * (L * εw * K) * g := by
  linear_combination (-(εq * εw * L)) * h2 - L * A * εw ^ 2 * hq - L * A * hw

/-- The coordinate of the vector of `q` on the Slater vector of `w`, for two words of the same
group, with the signs of the two frames relative to a reference frame. -/
theorem grp_eval_frame (p : Pairing n) (q w : Word n) {k b : ℕ} (hkq : (singles p q).card = k)
    (hbq : (doubles p q).card = b) (hkw : (singles p w).card = k) (hbw : (doubles p w).card = b)
    (hs : singles p w = singles p q) (f0 : Fin k ⊕ (Fin b ⊕ Fin b) ≃ Fin n) :
    ∑ s, slaterMatrix p s w * grp_e p q s =
      grp_eps f0 (frm_frame p q hkq hbq) *
        ((∏ a ∈ w.val, lead p a) * grp_eps f0 (frm_frame p w hkw hbw) * grp_K p w hkw hbw) *
        grp_gv p q (doubles p q) (doubles p w) := by
  have h2 := grp_det_submatrix f0 (frm_frame p q hkq hbq) (frm_frame p w hkw hbw)
    (Matrix.of fun i l : Fin n => (grp_g p q i).eval (node p (ord w l)))
  have h3 := grp_det_frame p q w hkq hbq hkw hbw hs
  rw [grp_e_sum]
  exact grp_alg (grp_eps_mul_self f0 (frm_frame p q hkq hbq))
    (grp_eps_mul_self f0 (frm_frame p w hkw hbw)) (h3.symm.trans h2)

/-- The nonzero factor attached to the word `w`. -/
def grp_Cw (p : Pairing n) (w : Word n) : ℝ :=
  (∏ a ∈ w.val, lead p a) * grp_sgn p w * grp_K p w rfl rfl

theorem grp_Cw_eq (p : Pairing n) (w : Word n) {k b : ℕ} (hk : (singles p w).card = k)
    (hb : (doubles p w).card = b) :
    grp_Cw p w = (∏ a ∈ w.val, lead p a) * grp_sgn p w * grp_K p w hk hb := by
  subst hk hb
  rfl

theorem grp_Cw_ne_zero (p : Pairing n) (w : Word n) : grp_Cw p w ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => lead_ne_zero p a) (grp_sgn_ne_zero p w))
    (grp_K_ne_zero p w rfl rfl)

/-- **Evaluation inside a group.** For two words `w`, `q` with the same singles, the coordinate
of the vector of `q` on the Slater vector of `w` is a sign depending only on `q`, times a nonzero
factor depending only on `w`, times a generalized Vandermonde minor. -/
theorem grp_eval (p : Pairing n) {q w : Word n} (hs : singles p w = singles p q) :
    ∑ s, slaterMatrix p s w * grp_e p q s =
      grp_sgn p q * grp_Cw p w * grp_gv p q (doubles p q) (doubles p w) := by
  have hkw : (singles p w).card = (singles p q).card := by rw [hs]
  have hbw : (doubles p w).card = (doubles p q).card := (group_data p hs).2
  rw [grp_eval_frame p q w rfl rfl hkw hbw hs
      (grp_ref (singles p q).card (doubles p q).card (card_decomp p q)),
    grp_Cw_eq p w hkw hbw, grp_sgn_eq p q rfl rfl (card_decomp p q),
    grp_sgn_eq p w hkw hbw (card_decomp p q)]

/-! ### Nonsingularity -/

/-- A vector killed by the group-truncated matrix of coordinates is zero. -/
theorem grp_kernel (p : Pairing n) (c : Word n → ℝ)
    (hc : ∀ w : Word n, ∑ q : Word n,
      (if singles p w = singles p q then ∑ s, slaterMatrix p s w * grp_e p q s else 0) * c q = 0)
    (q0 : Word n) : c q0 = 0 := by
  have key : ∀ J ∈ (freePairs p q0).powersetCard (doubles p q0).card,
      ∑ I ∈ (freePairs p q0).powersetCard (doubles p q0).card,
        (grp_sgn p (pair_groupWord p q0 I) * c (pair_groupWord p q0 I)) * grp_gv p q0 I J = 0 := by
    intro J hJ
    obtain ⟨w, hw, hdw⟩ : ∃ w : Word n, singles p w = singles p q0 ∧ doubles p w = J :=
      ⟨_, pair_groupWord_singles p q0 hJ, pair_groupWord_doubles p q0 hJ⟩
    have h1 : ∑ q : Word n,
          (if singles p w = singles p q then ∑ s, slaterMatrix p s w * grp_e p q s else 0) * c q =
        ∑ q ∈ univ.filter (fun q : Word n => singles p q = singles p q0),
          (if singles p w = singles p q then ∑ s, slaterMatrix p s w * grp_e p q s else 0) * c q :=
      (Finset.sum_filter_of_ne fun q _ hq => by
        by_contra hne
        refine hq ?_
        show (if singles p w = singles p q then ∑ s, slaterMatrix p s w * grp_e p q s else 0) *
          c q = 0
        rw [ite_eq_right (fun h => hne (h.symm.trans hw)), zero_mul]).symm
    have h2 : ∀ I ∈ (freePairs p q0).powersetCard (doubles p q0).card,
        (if singles p w = singles p (pair_groupWord p q0 I) then
          ∑ s, slaterMatrix p s w * grp_e p (pair_groupWord p q0 I) s else 0) *
            c (pair_groupWord p q0 I) =
          grp_Cw p w * ((grp_sgn p (pair_groupWord p q0 I) * c (pair_groupWord p q0 I)) *
            grp_gv p q0 I J) := by
      intro I hI
      have hI1 := pair_groupWord_singles p q0 hI
      have hI2 := pair_groupWord_doubles p q0 hI
      rw [ite_eq_left (hw.trans hI1.symm), grp_eval p (hw.trans hI1.symm), grp_gv_congr p hI1,
        hI2, hdw]
      ring
    have h3 : grp_Cw p w * ∑ I ∈ (freePairs p q0).powersetCard (doubles p q0).card,
          (grp_sgn p (pair_groupWord p q0 I) * c (pair_groupWord p q0 I)) * grp_gv p q0 I J =
        ∑ q : Word n,
          (if singles p w = singles p q then ∑ s, slaterMatrix p s w * grp_e p q s else 0) *
            c q := by
      rw [h1, pair_sum_group p q0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun I hI => (h2 I hI).symm
    exact (mul_eq_zero.mp (h3.trans (hc w))).resolve_left (grp_Cw_ne_zero p w)
  have h4 : grp_sgn p (pair_groupWord p q0 (doubles p q0)) *
      c (pair_groupWord p q0 (doubles p q0)) = 0 :=
    gvDet_unique (freePairs p q0) (fun i : Fin n => (node p (p (i, true))) ^ 2)
      ((node_sq_injective p).injOn) (doubles p q0).card
      (fun I => grp_sgn p (pair_groupWord p q0 I) * c (pair_groupWord p q0 I)) key
      (doubles p q0) (pair_doubles_mem p (q := q0) (w := q0) rfl)
  rw [pair_groupWord_self p (q := q0) (w := q0) rfl] at h4
  exact (mul_eq_zero.mp h4).resolve_left (grp_sgn_ne_zero p q0)

/-- **The key rank theorem.** For every word `q` there is a vector `e q` on the site words,
supported on the words of position sum at most `degSum p q`, such that the matrix of the
coordinates of the `e q` in the Slater frame, truncated to the pairs `(w, q)` in the same group,
is nonsingular. -/
theorem group_rank (p : Pairing n) : ∃ e : Word n → Word n → ℝ,
    (∀ q s, e q s ≠ 0 → posSum s ≤ degSum p q) ∧
    (Matrix.of fun w q : Word n =>
        if singles p w = singles p q then ∑ s, slaterMatrix p s w * e q s else 0).det ≠ 0 := by
  refine ⟨grp_e p, fun q s h => grp_e_support p q s h, fun hdet => ?_⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hc0 (funext fun q0 => grp_kernel p c (fun w => congrFun hc w) q0)

/-! ### The rank at a threshold -/

/-- The group component of the combination of the Slater vectors with the coefficients `e q`. -/
def grp_vec (p : Pairing n) (S : Finset (Fin (2*n))) (e : Word n → Word n → ℝ) (q : Word n) :
    {w : Word n // singles p w = S} → ℝ :=
  fun w => ∑ s, slaterMatrix p s w.1 * e q s

/-- The group component of a vector supported on the site words of position sum at most `a` lies
in the span of the group components of these site vectors. -/
theorem grp_vec_mem (p : Pairing n) (S : Finset (Fin (2*n))) (a : ℕ) (e : Word n → Word n → ℝ)
    (q : Word n) (hq : ∀ s, e q s ≠ 0 → posSum s ≤ a) :
    grp_vec p S e q ∈ Submodule.span ℝ (Set.range fun s : {s : Word n // posSum s ≤ a} =>
      (fun w : {w : Word n // singles p w = S} => slaterMatrix p s.1 w.1)) := by
  have hv : grp_vec p S e q =
      ∑ s : Word n, e q s • (fun w : {w : Word n // singles p w = S} => slaterMatrix p s w.1) := by
    funext w
    rw [Finset.sum_apply]
    show ∑ s, slaterMatrix p s w.1 * e q s = _
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [hv]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : e q s = 0
  · rw [hs, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, hq s hs⟩, rfl⟩)

/-- Extension by zero of a function on the words `q` with `singles p q = S`, `degSum p q ≤ a`. -/
def grp_ext (p : Pairing n) (S : Finset (Fin (2*n))) (a : ℕ)
    (g : {q : Word n // singles p q = S ∧ degSum p q ≤ a} → ℝ) (q : Word n) : ℝ :=
  if h : singles p q = S ∧ degSum p q ≤ a then g ⟨q, h⟩ else 0

theorem grp_ext_neg (p : Pairing n) (S : Finset (Fin (2*n))) (a : ℕ)
    (g : {q : Word n // singles p q = S ∧ degSum p q ≤ a} → ℝ) {q : Word n}
    (h : ¬ (singles p q = S ∧ degSum p q ≤ a)) : grp_ext p S a g q = 0 :=
  dite_eq_right h

theorem grp_ext_coe (p : Pairing n) (S : Finset (Fin (2*n))) (a : ℕ)
    (g : {q : Word n // singles p q = S ∧ degSum p q ≤ a} → ℝ)
    (i : {q : Word n // singles p q = S ∧ degSum p q ≤ a}) : grp_ext p S a g i.1 = g i :=
  dite_eq_left i.2

theorem grp_sum_ext (p : Pairing n) (S : Finset (Fin (2*n))) (a : ℕ)
    (g : {q : Word n // singles p q = S ∧ degSum p q ≤ a} → ℝ) (T : Word n → ℝ) :
    ∑ q : Word n, T q * grp_ext p S a g q =
      ∑ i : {q : Word n // singles p q = S ∧ degSum p q ≤ a}, T i.1 * g i := by
  have h2 : ∑ q : Word n, T q * grp_ext p S a g q =
      ∑ q ∈ univ.filter (fun q : Word n => singles p q = S ∧ degSum p q ≤ a),
        T q * grp_ext p S a g q :=
    (Finset.sum_filter_of_ne fun q _ hq => by
      by_contra hP
      refine hq ?_
      show T q * grp_ext p S a g q = 0
      rw [grp_ext_neg p S a g hP, mul_zero]).symm
  have h3 : ∑ q ∈ univ.filter (fun q : Word n => singles p q = S ∧ degSum p q ≤ a),
        T q * grp_ext p S a g q =
      ∑ i : {q : Word n // singles p q = S ∧ degSum p q ≤ a}, T i.1 * grp_ext p S a g i.1 :=
    Finset.sum_subtype _ (fun q => by simp) _
  rw [h2, h3]
  exact Finset.sum_congr rfl fun i _ => by rw [grp_ext_coe]

/-- The group components of the vectors `e q`, for the words `q` of the group with
`degSum p q ≤ a`, are linearly independent. -/
theorem grp_vec_linearIndependent (p : Pairing n) (S : Finset (Fin (2*n))) (a : ℕ)
    (e : Word n → Word n → ℝ)
    (hZ : (Matrix.of fun w q : Word n =>
        if singles p w = singles p q then ∑ s, slaterMatrix p s w * e q s else 0).det ≠ 0) :
    LinearIndependent ℝ (fun q : {q : Word n // singles p q = S ∧ degSum p q ≤ a} =>
      grp_vec p S e q.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hc : Matrix.mulVec (Matrix.of fun w q : Word n =>
      if singles p w = singles p q then ∑ s, slaterMatrix p s w * e q s else 0)
      (grp_ext p S a g) = 0 := by
    funext w
    show ∑ q : Word n,
      (if singles p w = singles p q then ∑ s, slaterMatrix p s w * e q s else 0) *
        grp_ext p S a g q = 0
    by_cases hw : singles p w = S
    · have h1 : ∑ i : {q : Word n // singles p q = S ∧ degSum p q ≤ a},
          (g i • grp_vec p S e i.1) ⟨w, hw⟩ = 0 := by
        have h := congrFun hg ⟨w, hw⟩
        rwa [Finset.sum_apply] at h
      rw [grp_sum_ext]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
      rw [ite_eq_left (hw.trans i.2.1.symm)]
      exact mul_comm _ _
    · refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : singles p q = S ∧ degSum p q ≤ a
      · rw [ite_eq_right (fun h => hw (h.trans hq.1)), zero_mul]
      · rw [grp_ext_neg p S a g hq, mul_zero]
  have hc0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hZ hc) i.1
  rw [grp_ext_coe] at hc0
  exact hc0

/-- **The rank at a threshold.** Inside the group `S`, the group components of the site vectors
of position sum at most `a` span a space of dimension at least the number of words `q` of the
group with `degSum p q ≤ a`. -/
theorem group_rank_threshold (p : Pairing n) (S : Finset (Fin (2*n))) (a : ℕ) :
    (univ.filter fun q : Word n => singles p q = S ∧ degSum p q ≤ a).card ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun s : {s : Word n // posSum s ≤ a} =>
        (fun w : {w : Word n // singles p w = S} => slaterMatrix p s.1 w.1))) := by
  obtain ⟨e, he, hZ⟩ := group_rank p
  have hli := grp_vec_linearIndependent p S a e hZ
  have hle : Submodule.span ℝ
      (Set.range fun q : {q : Word n // singles p q = S ∧ degSum p q ≤ a} => grp_vec p S e q.1) ≤
      Submodule.span ℝ (Set.range fun s : {s : Word n // posSum s ≤ a} =>
        (fun w : {w : Word n // singles p w = S} => slaterMatrix p s.1 w.1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, rfl⟩
    exact grp_vec_mem p S a e q.1 (fun s hs => (he q.1 s hs).trans q.2.2)
  calc (univ.filter fun q : Word n => singles p q = S ∧ degSum p q ≤ a).card
      = Fintype.card {q : Word n // singles p q = S ∧ degSum p q ≤ a} :=
        (Fintype.card_subtype _).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range
          fun q : {q : Word n // singles p q = S ∧ degSum p q ≤ a} => grp_vec p S e q.1)) :=
        (finrank_span_eq_card hli).symm
    _ ≤ _ := Submodule.finrank_mono hle

end XXZ.Step37
