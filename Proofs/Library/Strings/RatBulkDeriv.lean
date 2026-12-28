import AnnalsGibbs.PVIIITrace
import Mathlib.Analysis.Calculus.LogDeriv

/-! Differentiate the product at opposite shifts. Only scalar derivatives
and finite sums are needed. In the application, AB is a scalar matrix. -/
noncomputable section
namespace XXZ.AnnalsGibbs.BulkTrace
open Complex Matrix Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {M n : ℕ} {η v χ z : ℂ}
variable {ι : Type} [Fintype ι]

def entryDeriv (A : ℂ → Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => deriv (fun w => A w i j) z

theorem opposite_shift {a b : ℂ → ℂ} (ha : DifferentiableAt ℂ a z)
    (hb : DifferentiableAt ℂ b z) :
    HasDerivAt (fun t : ℂ => a (z+t/2)*b (z-t/2))
      (deriv a z * b z - deriv (fun w => a w * b w) z / 2) 0 := by
  have hu : HasDerivAt a (deriv a z) (z+(0:ℂ)/2) := by simpa using ha.hasDerivAt
  have hv : HasDerivAt b (deriv b z) (z-(0:ℂ)/2) := by simpa using hb.hasDerivAt
  have hs := (hasDerivAt_id' (0:ℂ)).div_const 2
  have h₁ := hu.comp (0:ℂ) (hs.const_add z)
  have h₂ := hv.comp (0:ℂ) (hs.const_sub z)
  convert h₁.fun_mul h₂ using 1
  · rfl
  rw [(ha.hasDerivAt.fun_mul hb.hasDerivAt).deriv]
  simp only [Function.comp_apply,zero_div,add_zero,sub_zero]
  ring

theorem matrix_shift {A B : ℂ → Matrix ι ι ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun w => A w i j) z)
    (hB : ∀ i j, DifferentiableAt ℂ (fun w => B w i j) z) (i j : ι) :
    HasDerivAt (fun t : ℂ => (A (z+t/2)*B (z-t/2)) i j)
      ((entryDeriv A z * B z) i j - deriv (fun w => (A w * B w) i j) z / 2) 0 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) fun k _ =>
    opposite_shift (hA i k) (hB k j)
  have he := deriv_fun_sum (u:=Finset.univ) fun k _ => (hA i k).fun_mul (hB k j)
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← he] at h
  exact h

theorem matrix_shift_normalized [DecidableEq ι] {A B : ℂ → Matrix ι ι ℂ} {f : ℂ → ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun w => A w i j) z)
    (hB : ∀ i j, DifferentiableAt ℂ (fun w => B w i j) z)
    (hf : f z ≠ 0) (he : ∀ w, A w * B w = f w • (1 : Matrix ι ι ℂ)) (i j : ι) :
    HasDerivAt (fun t : ℂ => ((f z)⁻¹ • (A (z+t/2)*B (z-t/2))) i j)
      ((entryDeriv A z * (A z)⁻¹ - (logDeriv f z / 2) • (1 : Matrix ι ι ℂ)) i j) 0 := by
  have hi : (A z)⁻¹ = (f z)⁻¹ • B z := by
    apply Matrix.inv_eq_right_inv
    rw [mul_smul_comm,he,smul_smul,inv_mul_cancel₀ hf,one_smul]
  have h := (matrix_shift hA hB i j).const_mul (f z)⁻¹
  simp only [he,Matrix.smul_apply,smul_eq_mul,deriv_mul_const_field] at h
  simp only [hi,mul_smul_comm,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,logDeriv_apply]
  convert h using 1
  ring

#print axioms XXZ.AnnalsGibbs.BulkTrace.opposite_shift
#print axioms XXZ.AnnalsGibbs.BulkTrace.matrix_shift
#print axioms XXZ.AnnalsGibbs.BulkTrace.matrix_shift_normalized
end XXZ.AnnalsGibbs.BulkTrace
end
