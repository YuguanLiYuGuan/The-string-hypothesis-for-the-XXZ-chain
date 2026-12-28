import AnnalsGibbs.GibbsOrder

/-! The spatial average of the replacements can be estimated before
taking the trace norm. After inserting the eigenbasis of the Hermitian
difference, use Pass.diagonal_estimate, square_left and square_right.
The functional calculus and spectral theorem are from mathlib4 v4.36.0
(Apache 2.0), Analysis/Matrix/HermitianFunctionalCalculus and Spectrum. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

open Unitary

theorem abs_diagonal {X : Physical n} (hx : IsHermitian X) :
    traceNorm X =
      ∑ i, ‖((hx.eigenvectorUnitary : Physical n)ᴴ * X *
        (hx.eigenvectorUnitary : Physical n)) i i‖ := by
  have hd := hx.conjStarAlgAut_star_eigenvectorUnitary
  rw [conjStarAlgAut_apply, coe_star, star_star, Matrix.star_eq_conjTranspose] at hd
  rw [traceNorm, CFC.abs_eq_cfc_norm _ hx.isSelfAdjoint, hx.cfc_eq, IsHermitian.cfc,
    conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, Matrix.one_mul,
    trace_diagonal, hd, Complex.re_sum]
  simp

theorem traceNorm_product {X S T : Physical n} (hx : IsSelfAdjoint X) (he : X = S * T)
    {t : ℝ} (ht : 0 < t) :
    2 * t * traceNorm X ≤ t^2 * square S + square T := by
  have hh : IsHermitian X := hx
  let U : Physical n := hh.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := coe_mul_star_self hh.eigenvectorUnitary
  have hd := diagonal_estimate (Uᴴ * ((t:ℂ) • S)) (T * U)
  rw [square_left hu, square_right hu, mul_smul_comm, smul_mul_assoc,
    Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc S, ← he, ← Matrix.mul_assoc Uᴴ X] at hd
  have hs : square ((t:ℂ) • S) = t^2 * square S := by
    simp only [square, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht, mul_pow, ← Finset.mul_sum]
  rw [hs] at hd
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, ← Finset.mul_sum] at hd
  rw [abs_diagonal hh, mul_assoc]
  exact hd

theorem root_unit {H : Product.State} (hh : IsSelfAdjoint (H n)) :
    IsUnit (root H n) := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  rw [root, CFC.isUnit_sqrt_iff _ (state_pos hh)]
  have hu : IsUnit (algebraMap ℂ (Physical n) ((partition (H n) : ℂ)⁻¹)) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (partition_pos hh).ne'))).map _
  have hp := hu.mul (NormedSpace.isUnit_exp (H n))
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul] at hp
  exact hp

/-- The matrix inside the weighted square is the centred spatial average,
with the opposite sign to the replacement minus the original state. -/
def variance (H : Product.State) (r : Bool) (d n : ℕ) :=
  let S := root H n
  weighted S (S⁻¹ * difference (root H) r d n * S⁻¹)

theorem variance_bound {H : Product.State} (hh : IsSelfAdjoint (H n))
    (r : Bool) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    2 * t * traceNorm (difference (root H) r d n) ≤ t^2 + variance H r d n := by
  let S := root H n
  let X := difference (root H) r d n
  have hi := (Matrix.isUnit_iff_isUnit_det S).mp (root_unit hh)
  have he : X = S * (S⁻¹ * X * S⁻¹ * S) := by
    rw [Matrix.mul_assoc (S⁻¹ * X), Matrix.nonsing_inv_mul _ hi, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hi, Matrix.one_mul]
  have hn : square S = 1 := by
    rw [square_trace, root_eq _ hh, state_trace hh]
  have hb := traceNorm_product (difference_sa (root H) r d n) he ht
  rw [hn, mul_one] at hb
  exact hb

theorem refresh_limit {H : Product.State} (hh : ∀ n, IsSelfAdjoint (H n))
    {r : Bool} (hv : Tendsto (variance H r d) atTop (𝓝 0)) :
    Tendsto (fun n => traceNorm (difference (root H) r d n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro t ht
  filter_upwards [hv.eventually (gt_mem_nhds (show 0 < t^2 by positivity))] with L hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (traceNorm_nonneg _)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*t by positivity)
  exact (variance_bound (hh L) r d ht).trans_lt (by linarith)

#print axioms abs_diagonal
#print axioms traceNorm_product
#print axioms root_unit
#print axioms variance_bound
#print axioms refresh_limit
end XXZ.AnnalsGibbs.Gibbs
end
