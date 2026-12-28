import Prefactor

/-! Fourier inversion and an upper bound independent of the sector.
We integrate the nonnegative Gaussian majorant over the real line using
norm_integral_le_of_norm_le, setIntegral_le_integral and integral_gaussian
from Mathlib v4.36.0 (Apache-2.0). -/
noncomputable section
open MeasureTheory Real
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond

theorem gaussian_mass_bound (b Δ x : ℝ) (n m : ℕ) (hn : 0 < n)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ θ : ℝ, |θ| ≤ π → ‖centred b Δ x n m θ‖ ≤ C * exp (-c * n * θ^2)) :
    mass m (freeExponent b x Δ n) ≤ (1 / (2 * π) * C * √(π / c)) / √(n : ℝ) := by
  have hi := (integrable_exp_neg_mul_sq (show 0 < c * (n : ℝ) by positivity)).const_mul C
  have hb : ‖∫ θ in Set.Icc (-π) π, centred b Δ x n m θ‖ ≤
      ∫ θ : ℝ, C * exp (-(c * n) * θ^2) := by
    refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans
      (setIntegral_le_integral hi (ae_of_all _ fun θ => mul_nonneg hC.le (exp_pos _).le))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    simpa only [neg_mul] using h θ (abs_le.mpr hθ)
  have he := congrArg norm (centred_integral b Δ x n m)
  have hp : 0 < 1 / (2 * π) := by positivity
  have he' : (1 : ℂ) / (2 * π) = ((1 / (2 * π) : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.norm_real, Real.norm_of_nonneg (mass_nonneg (free_self _ _ _ _) m),
    norm_mul, he', Complex.norm_real, Real.norm_of_nonneg hp.le] at he
  rw [he]
  refine (mul_le_mul_of_nonneg_left hb hp.le).trans_eq ?_
  rw [integral_const_mul, integral_gaussian,
    show π / (c * (n : ℝ)) = π / c / n by field_simp,
    Real.sqrt_div' _ (Nat.cast_nonneg n)]
  ring

end XXZ.AnnalsGibbs.Original
