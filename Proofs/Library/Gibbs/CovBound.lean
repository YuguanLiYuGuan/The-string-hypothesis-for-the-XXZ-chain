import AnnalsGibbs.GibbsCenter

/-! The Gibbs functional has norm one. To see the upper bound,
apply the project's diagonal_estimate to ‖X‖ Sᴴ and X S, with
S Sᴴ = ρ. The second squared norm is bounded by positivity
applied to ‖X‖² 1 - Xᴴ X. Matrix.trace_mul_cycle and
Matrix.l2_opNorm_conjTranspose are from mathlib4 v4.36.0, Apache 2.0. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d : ℕ} {K : Physical n} {H : Product.State} {r : Bool}

theorem norm_state_trace (hk : IsSelfAdjoint K) (X : Physical n) :
    ‖(state K * X).trace‖ ≤ ‖X‖ := by
  rcases eq_zero_or_norm_pos X with h | h
  · simp [h]
  let S := CFC.sqrt (state K)
  have hs : S * Sᴴ = state K := by
    rw [← Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg _).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ (state_pos hk)
  have hn : square Sᴴ = 1 := by
    rw [square_trace, conjTranspose_conjTranspose, trace_mul_comm, hs, state_trace hk]
  have hb : square (X * S) ≤ ‖X‖^2 := by
    have hp := trace_pos_mul (state_pos hk) (sub_nonneg.mpr (star_bound X))
    simp only [Matrix.mul_sub, mul_smul_comm, trace_sub, trace_smul,
      Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, state_trace hk, mul_one, sub_nonneg] at hp
    rw [← weighted, weighted_trace, hs]
    exact hp
  have he : square ((‖X‖:ℂ) • Sᴴ) = ‖X‖^2 * square Sᴴ := by
    simp only [square, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h, mul_pow, ← Finset.mul_sum]
  have hd := diagonal_estimate ((‖X‖:ℂ) • Sᴴ) (X * S)
  rw [he, hn, mul_one, smul_mul_assoc] at hd
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h, ← Finset.mul_sum] at hd
  rw [← hs, trace_mul_cycle, trace_mul_cycle, Matrix.mul_assoc, Matrix.trace]
  simp only [Matrix.diag_apply]
  refine (norm_sum_le _ _).trans ?_
  apply le_of_mul_le_mul_left _ h
  linarith

/-- The connected correlation for two local approximants, with the adjoint
on the first entry as required by the variance. -/
def connected (K X Y : Physical n) : ℂ :=
  (state K * (Xᴴ * Y)).trace - (state K * Xᴴ).trace * (state K * Y).trace

theorem norm_state_pair (hk : IsSelfAdjoint K) (X Y : Physical n) :
    ‖(state K * (Xᴴ * Y)).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  refine (norm_state_trace hk _).trans ((norm_mul_le _ _).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose]

#print axioms norm_state_trace
#print axioms norm_state_pair
end XXZ.AnnalsGibbs.Gibbs
end
