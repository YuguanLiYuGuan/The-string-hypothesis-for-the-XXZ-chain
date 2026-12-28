import AnnalsGibbs.GibbsWeight

/-! To bound a diagonal entry of exp K from below we compare
1 = exp(K/2) exp(-K/2) with exp(K/2) using factor_bound.
The series comparison for the L2 operator norm uses Mathlib's
NormedSpace.norm_expSeries_summable' and norm_pow_le. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1100000
variable {n : ℕ}

theorem exp_operator_bound (K : Physical n) :
    ‖NormedSpace.exp K‖ ≤ Real.exp ‖K‖ := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  have h := NormedSpace.norm_expSeries_summable' (𝕂:=ℝ) K
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum ?_
    (NormedSpace.expSeries_summable' (𝕂:=ℝ) ‖K‖))
  intro j
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le K j) (by positivity)

theorem half_operator_bound {K : Physical n} {A : ℝ} (h : ‖K‖ ≤ A) :
    ‖half K‖ ≤ Real.exp (A/2) := by
  refine (exp_operator_bound _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  linarith

theorem re_diagonal_mono {A B : Physical n} (h : A ≤ B) (x : Bits n) :
    (A x x).re ≤ (B x x).re := by
  have he := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).diag_nonneg (i:=x))).1
  rwa [Matrix.sub_apply,Complex.sub_re,sub_nonneg] at he

theorem exp_diagonal_bounds {K : Physical n} {A : ℝ} (hk : IsSelfAdjoint K)
    (h : ‖K‖ ≤ A) (x : Bits n) :
    Real.exp (-A) ≤ (NormedSpace.exp K x x).re ∧
      (NormedSpace.exp K x x).re ≤ Real.exp A := by
  have hu := re_diagonal_mono
    (factor_bound (show half K = 1 * half K by rw [one_mul]) (half_operator_bound h)) x
  have hl := re_diagonal_mono
    (factor_bound (half_inv K).symm (half_operator_bound (show ‖-K‖ ≤ A by rwa [norm_neg]))) x
  have he : (Real.exp (A/2))^2 = Real.exp A := by
    rw [sq,← Real.exp_add,add_halves]
  simp only [half_sq hk,conjTranspose_one,mul_one,he,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hu hl
  refine ⟨?_,hu⟩
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact hl

#print axioms exp_operator_bound
#print axioms half_operator_bound
#print axioms re_diagonal_mono
#print axioms exp_diagonal_bounds
end XXZ.AnnalsGibbs.Gibbs.Bond
end
