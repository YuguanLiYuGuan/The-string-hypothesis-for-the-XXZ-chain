import AnnalsGibbs.MedianFieldNorm
import AnnalsGibbs.CovBond
import AnnalsGibbs.BondSector
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The field commutes with the XXZ interaction, so its contribution to
each diagonal weight can be separated exactly. This leaves an exponent
of operator norm at most a constant times the length. The field need
not be bounded for this comparison. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

theorem free_norm (b z Δ : ℝ) (n : ℕ) :
    ‖freeExponent b z Δ n‖ ≤ size b z Δ * n := by
  unfold freeExponent cutExponent
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => masked_norm b z Δ n 0 i)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem number_diagonal (z : ℝ) (n : ℕ) :
    z • centeredNumber n =
      diagonal (fun x : Bits n => ((z*((Bethe.numberDown x:ℝ)-n/2):ℝ):ℂ)) := by
  rw [centeredNumber,← totalSz_eq,totalSz]
  ext x y
  simp only [Matrix.smul_apply,Matrix.neg_apply,diagonal_apply,Complex.real_smul]
  split
  · rw [spinSum_count,← Complex.ofReal_neg,neg_sub,Complex.ofReal_mul]
  · simp

theorem free_shift_diagonal (b z Δ : ℝ) {n : ℕ} (x : Bits n) :
    (NormedSpace.exp (freeExponent b z Δ n) x x).re =
      (NormedSpace.exp (freeExponent b 0 Δ n) x x).re *
      Real.exp (z*((Bethe.numberDown x:ℝ)-n/2)) := by
  have hf := add_field b z Δ 0 0 0 false n
  rw [free_ends,free_ends] at hf
  have hc : Commute (freeExponent b 0 Δ n) (z • centeredNumber n) := by
    rw [centeredNumber,← totalSz_eq]
    exact (totalSz_cutExponent b 0 Δ n 0).symm.neg_right.smul_right z
  rw [hf,Matrix.exp_add_of_commute _ _ hc,number_diagonal,Matrix.exp_diagonal,
    Matrix.mul_diagonal,Pi.coe_exp,← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem free_diagonal (b Δ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ (x : Bits n) (z : ℝ),
      Real.exp (-A*n + z*((Bethe.numberDown x:ℝ)-n/2)) ≤
        (NormedSpace.exp (freeExponent b z Δ n) x x).re ∧
      (NormedSpace.exp (freeExponent b z Δ n) x x).re ≤
        Real.exp (A*n + z*((Bethe.numberDown x:ℝ)-n/2)) := by
  refine ⟨size b 0 Δ,size_nonneg b 0 Δ,?_⟩
  intro n x z
  have h := exp_diagonal_bounds (free_self b 0 Δ n) (free_norm b 0 Δ n) x
  rw [free_shift_diagonal,neg_mul,Real.exp_add,Real.exp_add]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_right h.2 (Real.exp_pos _).le⟩

#print axioms free_norm
#print axioms number_diagonal
#print axioms free_shift_diagonal
#print axioms free_diagonal
end XXZ.AnnalsGibbs.Gibbs.Bond
end
