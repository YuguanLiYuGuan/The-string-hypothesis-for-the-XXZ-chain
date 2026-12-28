import Mathlib
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import XXZ.Step34MomentSlater

/-! Step 36, item 4c. Slater determinants of the sine modes: definitions and orthogonality.

* `wave_orthogonal`: the normalised sine modes of the open chain are orthonormal.
* `cauchyBinet`, `cauchyBinet_weighted`: the Cauchy–Binet formula of TauCeti
  (`TauCeti.det_mul_transpose_eq_sum_plucker_mul`), restated with the words of the chain as
  the index set, and its form with a product weight.
* `orbital p`: the matrix of the modes, rows labelled as in the pairing `p`, columns by sites.
* `tupleDet p α s`: the determinant of the modes `α` on the sites of the word `s`.
* `gram_weighted`: the weighted sum over words of a product of two such determinants is one
  determinant of size `n`.
* `slaterMatrix p`, `slater_orthogonal`: the Slater matrix is orthogonal, for every pairing.

Only the standard basis of words enters; no ordering of fermions is chosen beyond the increasing
enumeration `ord` of a word. -/
noncomputable section
open Finset Real
namespace XXZ.Step36
open Step33 Step34 Step34.Modes

variable {n : ℕ}

/-! ### Orthogonality of the sine modes -/

/-- Cosines along an arithmetic progression ending at a multiple of `π`. -/
lemma cos_progression (h : ℕ) (t : ℝ) (ht : sin (h*t) = 0) (hn : sin (t/2) ≠ 0) :
    (∑ r ∈ range h, cos (r*t)) = (1 - cos (h*t))/2 := by
  have diff (r : ℕ) : 2*sin (t/2)*cos (r*t) =
      sin (((r+1 : ℕ):ℝ)*t - t/2) - sin ((r:ℝ)*t - t/2) := by
    rw [show (((r+1 : ℕ):ℝ))*t - t/2 = r*t + t/2 by push_cast; ring, sin_add, sin_sub]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℝ) hn)
  rw [mul_sum]
  simp_rw [diff]
  rw [sum_range_sub (fun r : ℕ => sin ((r:ℝ)*t - t/2)), sin_sub ((h:ℝ)*t) (t/2), ht]
  simp only [Nat.cast_zero, zero_mul, zero_sub, sin_neg]
  ring

private lemma sin_orthogonal (h : ℕ) (a b : ℝ) (sa : sin (h*a) = 0) (sb : sin (h*b) = 0)
    (hplus : sin ((a+b)/2) ≠ 0) :
    (∑ r ∈ range h, sin (r*a) * sin (r*b)) =
      ((∑ r ∈ range h, cos (r*(a-b))) - (1 - cos (h*a) * cos (h*b))/2)/2 := by
  have prod (r : ℕ) : sin (r*a) * sin (r*b) = (cos (r*(a-b)) - cos (r*(a+b)))/2 := by
    rw [mul_sub, mul_add, cos_sub, cos_add]
    ring
  have splus : sin (h*(a+b)) = 0 := by
    rw [mul_add, sin_add, sa, sb]
    ring
  have cplus : cos (h*(a+b)) = cos (h*a) * cos (h*b) := by
    rw [mul_add, cos_add, sa, sb]
    ring
  simp_rw [prod]
  rw [← sum_div, sum_sub_distrib, cos_progression h (a+b) splus hplus, cplus]

/-- The normalised sine modes are orthonormal on the sites `0, …, h-1`. -/
theorem wave_orthogonal {h i j : ℕ} (hi : 0 < i) (ih : i < h) (hj : 0 < j) (jh : j < h) :
    (∑ r ∈ range h, wave h i r * wave h j r) = if i = j then 1 else 0 := by
  have hh : 0 < h := by omega
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have sa := phase_sin h i hh
  have sb := phase_sin h j hh
  have h1 := phase_mem hi ih
  have h2 := phase_mem hj jh
  have hplus : sin ((phase h i + phase h j)/2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2])).ne'
  have prod (r : ℕ) : wave h i r * wave h j r =
      (2/(h:ℝ)) * (sin (r*phase h i) * sin (r*phase h j)) := by
    unfold wave
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)]
  simp_rw [prod]
  rw [← mul_sum, sin_orthogonal h _ _ sa sb hplus]
  split_ifs with hij
  · subst hij
    have hc : cos (h*phase h i) * cos (h*phase h i) = 1 := by
      have := sin_sq_add_cos_sq ((h:ℝ)*phase h i)
      rw [sa] at this
      nlinarith
    rw [hc, sub_self]
    simp only [mul_zero, cos_zero, sum_const, card_range, nsmul_eq_mul, mul_one, sub_self,
      zero_div, sub_zero]
    field_simp
  · have hminus : sin ((phase h i - phase h j)/2) ≠ 0 :=
      fun he => hij (cos_phase_inj hi ih hj jh (cos_same he))
    have sminus : sin (h*(phase h i - phase h j)) = 0 := by
      rw [mul_sub, sin_sub, sa, sb]
      ring
    have cminus : cos (h*(phase h i - phase h j)) =
        cos (h*phase h i) * cos (h*phase h j) := by
      rw [mul_sub, cos_sub, sa, sb]
      ring
    rw [cos_progression h _ sminus hminus, cminus]
    ring

/-! ### Words in increasing order and the Cauchy–Binet formula -/

/-- The increasing enumeration of the elements of a word. -/
def ord (s : Word n) : Fin n ↪o Fin (2*n) := s.val.orderEmbOfFin s.property

lemma ord_mem (s : Word n) (l : Fin n) : ord s l ∈ s.val :=
  Finset.orderEmbOfFin_mem _ _ _

lemma exists_ord {s : Word n} {x : Fin (2*n)} (hx : x ∈ s.val) : ∃ l, ord s l = x := by
  have h : x ∈ Set.range (s.val.orderEmbOfFin s.property) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  exact h

lemma prod_ord (s : Word n) (g : Fin (2*n) → ℝ) : ∏ l, g (ord s l) = ∏ x ∈ s.val, g x := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s.val s.property]
  rw [Finset.prod_map]
  rfl

lemma sum_ord (s : Word n) (g : Fin (2*n) → ℝ) : ∑ l, g (ord s l) = ∑ x ∈ s.val, g x := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s.val s.property]
  rw [Finset.sum_map]
  rfl

/-- Words as elements of Mathlib's `Set.powersetCard`. -/
def wordEquiv (n : ℕ) : Word n ≃ Set.powersetCard (Fin (2*n)) n where
  toFun s := ⟨s.val, Set.powersetCard.mem_iff.mpr s.property⟩
  invFun s := ⟨s.val, Set.powersetCard.mem_iff.mp s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The Cauchy–Binet formula**, with the words of the chain as index set. -/
theorem cauchyBinet (X Y : Matrix (Fin n) (Fin (2*n)) ℝ) :
    (X * Y.transpose).det =
      ∑ s : Word n, (X.submatrix id (ord s)).det * (Y.submatrix id (ord s)).det := by
  have hX : Matrix.of X.row = X := by ext; simp only [Matrix.of_apply, Matrix.row_apply]
  have hY : Matrix.of Y.row = Y := by ext; simp only [Matrix.of_apply, Matrix.row_apply]
  have h := TauCeti.det_mul_transpose_eq_sum_plucker_mul X.row Y.row
  rw [hX, hY] at h
  rw [h]
  symm
  refine Fintype.sum_equiv (wordEquiv n) _ _ fun s => ?_
  rw [TauCeti.plucker_apply, TauCeti.plucker_apply]
  rfl

/-- The Cauchy–Binet formula with a product weight. -/
theorem cauchyBinet_weighted (X Y : Matrix (Fin n) (Fin (2*n)) ℝ) (g : Fin (2*n) → ℝ) :
    (X * Matrix.diagonal g * Y.transpose).det =
      ∑ s : Word n, (∏ x ∈ s.val, g x) *
        ((X.submatrix id (ord s)).det * (Y.submatrix id (ord s)).det) := by
  rw [cauchyBinet]
  refine sum_congr rfl fun s _ => ?_
  have hsub : (X * Matrix.diagonal g).submatrix id (ord s) =
      X.submatrix id (ord s) * Matrix.diagonal fun l => g (ord s l) := by
    ext k l
    simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, id_eq]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, prod_ord]
  ring

/-! ### The orbital matrix -/

/-- The orbital matrix. Rows are the mode labels of the pairing, columns are the sites. -/
def orbital (p : Pairing n) : Matrix (Fin (2*n)) (Fin (2*n)) ℝ :=
  Matrix.of fun a x => wave (2*n+1) (number p a) (x.val+1)

theorem orbital_orthogonal (p : Pairing n) (a b : Fin (2*n)) :
    (∑ x, orbital p a x * orbital p b x) = if a = b then 1 else 0 := by
  have h := wave_orthogonal (number_pos p a) (number_lt p a) (number_pos p b) (number_lt p b)
  have h0 : wave (2*n+1) (number p a) 0 * wave (2*n+1) (number p b) 0 = 0 := by simp [wave]
  rw [sum_range_succ', h0, add_zero] at h
  simp only [orbital, Matrix.of_apply]
  rw [← Finset.sum_range (fun r => wave (2*n+1) (number p a) (r+1) *
    wave (2*n+1) (number p b) (r+1)), h]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, (number_inj p).ne hab]

/-- The determinant of the modes `α` on the sites of the word `s`. -/
def tupleDet (p : Pairing n) (α : Fin n → Fin (2*n)) (s : Word n) : ℝ :=
  ((orbital p).submatrix α (ord s)).det

/-- A weighted sum over words of products of two determinants is a determinant of size `n`. -/
theorem gram_weighted (p : Pairing n) (α β : Fin n → Fin (2*n)) (g : Fin (2*n) → ℝ) :
    ∑ s : Word n, (∏ x ∈ s.val, g x) * (tupleDet p α s * tupleDet p β s) =
      (Matrix.of fun k l => ∑ x, orbital p (α k) x * g x * orbital p (β l) x).det := by
  have h := cauchyBinet_weighted ((orbital p).submatrix α id) ((orbital p).submatrix β id) g
  simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp] at h
  unfold tupleDet
  rw [← h]
  refine congrArg Matrix.det ?_
  ext k l
  rw [Matrix.of_apply, Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
  rfl

theorem gram_one (p : Pairing n) (α β : Fin n → Fin (2*n)) :
    ∑ s : Word n, tupleDet p α s * tupleDet p β s =
      (Matrix.of fun k l => if α k = β l then (1:ℝ) else 0).det := by
  have h := gram_weighted p α β (fun _ => 1)
  simp only [prod_const_one, one_mul, mul_one] at h
  rw [h]
  refine congrArg Matrix.det ?_
  ext k l
  exact orbital_orthogonal p (α k) (β l)

/-! ### The Slater matrix -/

/-- The Slater matrix: the column `w` is the determinant of the modes of `w`, listed in
increasing order of their labels, on the sites of the row. -/
def slaterMatrix (p : Pairing n) : Matrix (Word n) (Word n) ℝ :=
  Matrix.of fun s w => tupleDet p (ord w) s

theorem slater_orthogonal (p : Pairing n) :
    (slaterMatrix p).transpose * slaterMatrix p = 1 := by
  ext w v
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, slaterMatrix, Matrix.of_apply]
  rw [gram_one, Matrix.one_apply]
  split_ifs with hwv
  · subst hwv
    have h1 : (Matrix.of fun k l => if ord w k = ord w l then (1:ℝ) else 0) = 1 := by
      ext k l
      simp [Matrix.one_apply, (ord w).injective.eq_iff]
    rw [h1, Matrix.det_one]
  · obtain ⟨a, haw, hav⟩ : ∃ a ∈ w.val, a ∉ v.val := by
      by_contra hcon
      push_neg at hcon
      exact hwv (Subtype.ext (Finset.eq_of_subset_of_card_le hcon
        (by rw [w.property, v.property])))
    obtain ⟨k, rfl⟩ := exists_ord haw
    apply Matrix.det_eq_zero_of_row_eq_zero k
    intro l
    rw [Matrix.of_apply, ite_eq_right]
    intro h
    exact hav (h ▸ ord_mem v l)

end XXZ.Step36
