import AnnalsGibbs.SpinCluster
import AnnalsGibbs.GibbsCovariance

/-! Separate the connected part from the scalar discrepancy for the
quadratic norm with density matrix S Sᴴ.  The operator need not be
self-adjoint. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}

def mean (K X : Physical n) : ℂ := (state K * X).trace

theorem mean_sum (K : Physical n) (A : Fin N → Physical n) :
    mean K (∑ i, A i) = ∑ i, mean K (A i) := by
  simp only [mean, Finset.mul_sum, trace_sum]

theorem mean_star {K : Physical n} (hK : IsSelfAdjoint K) (A : Physical n) :
    mean K Aᴴ = star (mean K A) := by
  have hh : (state K)ᴴ = state K := (state_pos hK).posSemidef.isHermitian
  rw [mean, mean, ← trace_conjTranspose, conjTranspose_mul, hh, trace_mul_comm]

theorem mean_one {K : Physical n} (hK : IsSelfAdjoint K) :
    (state K).trace = 1 := by
  apply Complex.ext
  · exact state_trace hK
  · exact (Complex.nonneg_iff.mp (state_pos hK).posSemidef.trace_nonneg).2.symm

theorem weighted_shift (hH : IsSelfAdjoint (H n)) (A : Physical n) (z : ℂ) :
    weighted (root H n) (A - z • 1) =
      (connected (H n) A A).re + ‖mean (H n) A - z‖ ^ 2 := by
  have he (x : ℂ) : (star x * x).re = ‖x‖ ^ 2 := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [weighted_trace, root_eq H hH, ← he, ← Complex.add_re]
  apply congrArg Complex.re
  have hs := mean_star hH A
  unfold mean at hs
  simp only [connected, mean, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, trace_sub, trace_smul, smul_eq_mul, hs, mean_one hH, star_sub]
  ring

theorem connected_sum (K : Physical n) (A : Fin N → Physical n) :
    connected K (∑ i, A i) (∑ i, A i) =
      ∑ i, ∑ j, connected K (A i) (A j) := by
  unfold connected
  rw [conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, trace_sum,
    Finset.mul_sum, trace_sum, Finset.sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, trace_sum, Finset.mul_sum, trace_sum,
    Finset.mul_sum, ← sum_sub_distrib]

theorem weighted_translates (hH : IsSelfAdjoint (H n)) (A : Fin N → Physical n)
    (z : ℂ) :
    weighted (root H n) ((∑ i, A i) - z • 1) =
      (∑ i, ∑ j, (connected (H n) (A i) (A j)).re) +
        ‖(∑ i, mean (H n) (A i)) - z‖ ^ 2 := by
  rw [weighted_shift hH, connected_sum, mean_sum]
  simp only [Complex.re_sum]

theorem weighted_scalar (hH : IsSelfAdjoint (H n)) (z : ℂ) :
    weighted (root H n) (z • 1) = ‖z‖ ^ 2 := by
  have h := weighted_shift hH 0 (-z)
  simpa [connected, mean] using h

theorem weighted_add (S A D : Physical n) :
    weighted S (A + D) ≤ 2 * weighted S A + 2 * weighted S D := by
  simp only [weighted, Matrix.add_mul, square, Matrix.add_apply, Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    calc
      _ ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
      _ ≤ _ := by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]
  exact h _ _

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.mean_sum
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.mean_star
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.mean_one
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.weighted_shift
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.connected_sum
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.weighted_translates
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.weighted_scalar
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.weighted_add
end XXZ.AnnalsGibbs.Gibbs.Centered
end
