import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Step 69 §6 (18). Restrict the outer indices to the
half-filled sector only after the two passes have been grouped.
The Hilbert–Schmidt norms remain sums over all physical words. -/
noncomputable section
open Matrix Complex Finset
open scoped ComplexConjugate
namespace XXZ.Step61.Site.Fusion.Spin.Pass

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

def square (A : Matrix ι κ ℂ) := ∑ i, ∑ j, ‖A i j‖^2

omit [DecidableEq ι] in
theorem square_trace (A : Matrix ι κ ℂ) : square A = (A*Aᴴ).trace.re := by
  simp only [square,Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum,
    Matrix.conjTranspose_apply,star_def,mul_conj,Complex.ofReal_re,normSq_eq_norm_sq]

theorem square_left {U : Matrix ι ι ℂ} (h : U*Uᴴ=1) (A : Matrix ι κ ℂ) :
    square (Uᴴ * A) = square A := by
  rw [square_trace,square_trace,conjTranspose_mul,conjTranspose_conjTranspose,
    trace_mul_cycle,Matrix.mul_assoc Aᴴ U Uᴴ,h,Matrix.mul_one,trace_mul_comm]

theorem square_right {U : Matrix ι ι ℂ} (h : U*Uᴴ=1) (A : Matrix κ ι ℂ) :
    square (A * U) = square A := by
  rw [square_trace,square_trace,conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc A U Uᴴ,h,
    Matrix.mul_one]

omit [DecidableEq ι] in
theorem diagonal_estimate (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    2 * (∑ i, ‖(A*B) i i‖) ≤ square A + square B := by
  rw [square,square,Finset.sum_comm (f:=fun i j => ‖B i j‖^2),←Finset.sum_add_distrib,
    Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖A i j‖ - ‖B j i‖)]



omit [DecidableEq ι] in
theorem sector_sum {e : ι → κ} (hi : Function.Injective e)
    (f : κ → ℝ) (h : ∀ x, 0 ≤ f x) :
    (∑ i : ι, f (e i)) ≤ ∑ x, f x := by
  classical
  rw [←Finset.sum_image (f:=f) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => h x)

theorem physical_trace {U : Matrix ι ι ℂ} (h : U*Uᴴ=1) {K : ℝ}
    {e : ι → κ} (hi : Function.Injective e)
    {A B : Matrix κ κ ℂ} (ha : square A ≤ K) (hb : square B ≤ K) :
    (∑ r, ‖(Uᴴ * (A*B).submatrix e e * U) r r‖) ≤ K := by
  let X := A.submatrix e id
  let Y := B.submatrix id e
  have hx : square X ≤ K := (sector_sum hi (fun i => ∑ j, ‖A i j‖^2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ha
  have hy : square Y ≤ K := (sum_le_sum (fun i _ => sector_sum hi (fun j => ‖B i j‖^2)
    (fun _ => sq_nonneg _))).trans hb
  have he : (A*B).submatrix e e = X*Y := rfl
  have hd := diagonal_estimate (Uᴴ*X) (Y*U)
  rw [square_left h,square_right h,←Matrix.mul_assoc,Matrix.mul_assoc Uᴴ X,←he] at hd
  linarith

end XXZ.Step61.Site.Fusion.Spin.Pass
end

