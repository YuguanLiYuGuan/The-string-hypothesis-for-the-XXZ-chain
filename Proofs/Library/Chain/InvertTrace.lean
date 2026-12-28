import InvertZ

/-! Identifying the entire extension with the trace of the matrix
exponential. The free-end exponent commutes with the number operator.
Thus its complex field increment can be applied on the right, and the
trace can be collected by the number of down spins. -/
noncomputable section
open MeasureTheory Finset
open scoped Real Classical
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product Step61.Site.Fusion.Spin.Pass Bethe
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem complex_number_diagonal (L : ℕ) (w : ℂ) :
    w • centeredNumber L = Matrix.diagonal fun x : Bits L =>
      w * ((numberDown x : ℂ) - L/2) := by
  rw [centeredNumber,← totalSz_eq,totalSz]
  ext x y
  simp only [Matrix.smul_apply,Matrix.neg_apply,Matrix.diagonal_apply,smul_eq_mul]
  split
  · rw [spinSum_count]
    push_cast
    ring
  · simp

theorem free_exp_diag_real (b Δ z : ℝ) {L : ℕ} (x : Bits L) :
    (((NormedSpace.exp (freeExponent b z Δ L) x x).re : ℝ) : ℂ) =
      NormedSpace.exp (freeExponent b z Δ L) x x := by
  have h : 0 ≤ NormedSpace.exp (freeExponent b z Δ L) x x :=
    (Matrix.nonneg_iff_posSemidef.mp (free_self b z Δ L).exp_nonneg).diag_nonneg
  exact Complex.ext rfl (Complex.nonneg_iff.mp h).2

theorem sectorZ_complex_shift (b Δ z : ℝ) (L : ℕ) (w : ℂ) :
    ∑ m ∈ range (L+1), (sectorZ m (freeExponent b z Δ L) : ℂ) *
      Complex.exp (w * ((m : ℂ) - L/2)) =
      (NormedSpace.exp (freeExponent b z Δ L + w • centeredNumber L)).trace := by
  have hc : Commute (freeExponent b z Δ L) (w • centeredNumber L) := by
    rw [centeredNumber,← totalSz_eq]
    exact (totalSz_cutExponent b z Δ L 0).symm.neg_right.smul_right w
  rw [Matrix.exp_add_of_commute _ _ hc,complex_number_diagonal,Matrix.exp_diagonal]
  simp only [sector_diag,Complex.ofReal_sum,sum_mul,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_diagonal,Pi.coe_exp,← Complex.exp_eq_exp_ℂ]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (numberDown x)]
  · rw [ite_eq_left rfl,free_exp_diag_real]
  · intro m _ hm
    rw [ite_eq_right (Ne.symm hm),Complex.ofReal_zero,zero_mul]
  · exact fun h => (h (range_number x)).elim

theorem complexFreeZ_trace (b Δ : ℝ) (L : ℕ) (w : ℂ) :
    complexFreeZ b Δ L w =
      (NormedSpace.exp (freeExponent b 0 Δ L + w • centeredNumber L)).trace :=
  sectorZ_complex_shift b Δ 0 L w

theorem tiltZ_trace (b Δ z θ : ℝ) (L : ℕ) :
    tiltZ b Δ z θ L =
      (NormedSpace.exp (freeExponent b z Δ L + ((θ : ℂ) * Complex.I) • centeredNumber L)).trace :=
  sectorZ_complex_shift b Δ z L _

end XXZ.AnnalsGibbs.Original
