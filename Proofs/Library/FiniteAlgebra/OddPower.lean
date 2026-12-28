import XXZ.PhaseThreeShiftDefs
import XXZ.Step37FreePoint
import XXZ.Step37Transfer

/-! Step 61, rank §2. At the free point the spectral variable of the
one-mode factors is t/(1+t²). Each pair of occupied opposite modes
contributes one. To remove the common scalar we cross-multiply two
eigenvalues, without requiring either word to have empty singles. -/
noncomputable section
open Polynomial Finset Matrix
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37
variable {n : ℕ}

def freeEntry (s t : Word n) : ℝ[X] :=
  (transferPoly n s t).map (eval₂RingHom (algebraMap ℚ ℝ) 0)

private def freeColumn (p : Pairing n) (s w : Word n) : ℝ[X] :=
  ∑ t : Word n, freeEntry s t * C (slaterMatrix p t w)

def freeEigen (p : Pairing n) (w : Word n) : ℝ[X] :=
  ∑ s : Word n, C (slaterMatrix p s w) * freeColumn p s w

def scalarAt (n : ℕ) (t : ℝ) : ℝ :=
  1 + V1 (L := 2*n) t (Real.sqrt (1+t*t)) 0 0

private theorem freeColumn_eval (p : Pairing n) (s w : Word n) (t : ℝ) :
    (freeColumn p s w).eval t = slaterMatrix p s w *
      (scalarAt n t * ∏ a ∈ singles p w, mu t (node p a)) := by
  let c := Real.sqrt (1+t*t)
  have hc : c * c = 1 + t*t := Real.mul_self_sqrt (by nlinarith [sq_nonneg t])
  have h := tr_transferPoly_ev (0:ℝ) t c (by rw [sq, hc, sq]; ring) n
  have hv (v : Word n) : (freeEntry s v).eval t = transfer 1 t c s v := by
    rw [freeEntry, eval_map, ← h]
    rfl
  simp only [freeColumn, eval_finsetSum, eval_mul, eval_C, hv]
  rw [← prod_mu_singles]
  exact fp_entry p t c hc s w

theorem freeEigen_eval (p : Pairing n) (w : Word n) (t : ℝ) :
    (freeEigen p w).eval t = scalarAt n t * ∏ a ∈ singles p w, mu t (node p a) := by
  have hs : ∑ s : Word n, slaterMatrix p s w * slaterMatrix p s w = 1 := by
    have e := congrFun (congrFun (slater_orthogonal p) w) w
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using e
  simp only [freeEigen, eval_finsetSum, eval_mul, eval_C, freeColumn_eval, ← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hs, one_mul]

theorem freeEigen_zero_ne (p : Pairing n) (w : Word n) : (freeEigen p w).eval 0 ≠ 0 := by
  rw [freeEigen_eval]
  apply ne_of_gt
  exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (V1_zero_zero_nonneg _ _))
    (sep_prod_mu_pos p 0 _)

/-- The actual coefficient matrices have these polynomial eigenvalues
coefficient by coefficient. -/
theorem opCoeff_slater (p : Pairing n) (j : ℕ) :
    opCoeff n 0 j * slaterMatrix p =
      slaterMatrix p * Matrix.diagonal (fun w => (freeEigen p w).coeff j) := by
  ext s w
  have he : freeColumn p s w = C (slaterMatrix p s w) * freeEigen p w := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono ?_
    intro t _
    simp only [Set.mem_ofPred_eq, freeColumn_eval, eval_mul, eval_C, freeEigen_eval]
  have h := congrArg (fun q : ℝ[X] => q.coeff j) he
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simpa only [freeColumn, freeEntry, finsetSum_coeff, coeff_mul_C, coeff_C_mul, coeff_map,
    opCoeff, Matrix.map_apply, transferCoeff] using h

namespace OddPower

def numerator (p : Pairing n) (w : Word n) : ℝ[X] :=
  ∏ a ∈ singles p w, (1 + X^2 + C (node p a) * X)

def denominator (p : Pairing n) (w : Word n) : ℝ[X] :=
  ∏ a ∈ singles p w, (1 + X^2 - C (node p a) * X)

private theorem clear_mu (t y : ℝ) (hy : |y| < 2) :
    mu t y * (1 + t^2 - y*t) = 1+t^2 + y*t := by
  have hs : 0 < 1+t^2 := by positivity
  have hd := (one_sub_sOf_mul_pos t y hy).ne'
  unfold mu
  rw [div_mul_eq_mul_div, div_eq_iff hd]
  unfold sOf
  field_simp

private theorem clear_eval (p : Pairing n) (w : Word n) (t : ℝ) :
    (freeEigen p w).eval t * (denominator p w).eval t =
      scalarAt n t * (numerator p w).eval t := by
  rw [freeEigen_eval, mul_assoc]
  simp only [numerator, denominator, eval_prod, eval_sub, eval_add, eval_C, eval_mul,
    eval_pow, eval_X, eval_one, ← Finset.prod_mul_distrib]
  exact congrArg (scalarAt n t * ·) (Finset.prod_congr rfl fun a _ => clear_mu t _ (node_abs_lt p a))

theorem freeEigen_cross (p : Pairing n) (w v : Word n) :
    freeEigen p w * denominator p w * numerator p v =
    freeEigen p v * denominator p v * numerator p w := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_univ.mono ?_
  intro t _
  simp only [Set.mem_ofPred_eq, eval_mul, clear_eval]
  ring

end OddPower
end XXZ.Step61.Fixed
