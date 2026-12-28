import StringsIX.RatBulkDeriv
import StringsIX.RatBulkInsert
import StringsIX.RatBulkLog

/-! Identification of the differentiated local product in Lemma 5.1.
The normalized product at opposite shifts in ζ is exactly K(λ)e. -/
noncomputable section
namespace XXZ.AnnalsGibbs.BulkTrace
open Complex Matrix Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {M n : ℕ} {η v χ z : ℂ}

def back (M : ℕ) (η χ ζ : ℂ) : Local M :=
  χ⁻¹ • (-L M η (-(base M η ζ)-M*η))

theorem inverse_right (M : ℕ) (η v : ℂ) :
    L M η (v+η) * (-L M η (-v-M*η)) = scalar M η v • (1 : Local M) := by
  have h := L_inverse M η (-v-M*η)
  rw [show reflected M η (-v-M*η) = v+η by unfold reflected; ring,
    show S η (-v-M*η) M = -sinh v by rw [S,←sinh_neg];congr 1;ring,
    show sinh (-v-M*η-η) = -S η v (M+1) by rw [S,←sinh_neg];congr 1;push_cast;ring,
    neg_mul_neg,mul_comm (sinh v)] at h
  rw [Matrix.mul_neg,h,neg_smul,neg_neg,Spin.scalar]

theorem kernel_zero (hg : scalar M η v ≠ 0) :
    kernel M η v 0 = 1 := by
  rw [kernel,zero_div,add_zero,sub_zero,inverse_right,inv_smul_smul₀ hg]

theorem scaled_inverse (M : ℕ) (η χ z : ℂ) :
    mat M η χ z * back M η χ z = g M η χ z • (1 : Local M) := by
  rw [mat,back,smul_mul_assoc,mul_smul_comm,inverse_right,smul_smul,smul_smul,g]
  congr 1
  ring

theorem mat_diff (M : ℕ) (η χ z : ℂ) (i j : Spin.State M) :
    DifferentiableAt ℂ (fun w => mat M η χ w i j) z := by
  simp only [mat,L,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,S,base]
  fun_prop

theorem back_diff (M : ℕ) (η χ z : ℂ) (i j : Spin.State M) :
    DifferentiableAt ℂ (fun w => back M η χ w i j) z := by
  simp only [back,L,Matrix.smul_apply,Matrix.of_apply,Matrix.neg_apply,smul_eq_mul,S,base]
  fun_prop

theorem kernel_mat (hχ : χ ≠ 0) (M : ℕ) (η z t : ℂ) :
    kernel M η (base M η z) t =
      (g M η χ z)⁻¹ • (mat M η χ (z+t/2) * back M η χ (z-t/2)) := by
  rw [g,mat,back,
    show base M η (z+t/2) = base M η z+t/4 by unfold base;ring,
    show base M η (z-t/2) = base M η z-t/4 by unfold base;ring,
    smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,kernel]
  congr 1
  rw [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

def derivative (M : ℕ) (η χ z : ℂ) : Local M :=
  entryDeriv (mat M η χ) z * (mat M η χ z)⁻¹ -
    (logDeriv (g M η χ) z / 2) • (1 : Local M)

theorem kernel_deriv (hχ : χ ≠ 0) (hg : scalar M η (base M η z) ≠ 0)
    (i j : Spin.State M) :
    HasDerivAt (fun t => kernel M η (base M η z) t i j) (derivative M η χ z i j) 0 := by
  simp only [kernel_mat hχ]
  exact matrix_shift_normalized (mat_diff M η χ z) (back_diff M η χ z) (g_ne hχ hg)
    (scaled_inverse M η χ) i j

theorem insertion_matrix (hχ : χ ≠ 0) (hg : scalar M η (base M η z) ≠ 0) :
    insertion M η (base M η z) = entryDeriv (mat M η χ) z * (mat M η χ z)⁻¹ -
      (logDeriv (g M η χ) z / 2) • (1 : Local M) := by
  ext i j
  exact (kernel_deriv hχ hg i j).deriv

#print axioms XXZ.AnnalsGibbs.BulkTrace.inverse_right
#print axioms XXZ.AnnalsGibbs.BulkTrace.kernel_zero
#print axioms XXZ.AnnalsGibbs.BulkTrace.scaled_inverse
#print axioms XXZ.AnnalsGibbs.BulkTrace.kernel_mat
#print axioms XXZ.AnnalsGibbs.BulkTrace.kernel_deriv
#print axioms XXZ.AnnalsGibbs.BulkTrace.insertion_matrix
end XXZ.AnnalsGibbs.BulkTrace
end
