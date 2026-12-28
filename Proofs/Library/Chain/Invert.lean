import InvertTrace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Fourier inversion on the free chain. For odd L the separate phases
can have half-integral frequencies. Multiplication by the phase for the
chosen sector leaves the integer difference m-M. The only integral
formula needed is integral_exp_mul_complex from Mathlib 4.36.0. -/
noncomputable section
open MeasureTheory Finset
open scoped Real Classical
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product Step61.Site.Fusion.Spin.Pass Bethe

theorem integral_sector_difference (m M : ℕ) :
    (∫ θ in -π..π, Complex.exp (((m : ℂ) - M) * Complex.I * θ)) =
      if m = M then 2 * (π : ℂ) else 0 := by
  by_cases h : m = M
  · subst m
    simp only [sub_self,zero_mul,Complex.exp_zero,intervalIntegral.integral_const,
      Complex.real_smul,mul_one,ite_true]
    push_cast
    ring
  · have hn : (m : ℂ) - M ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have he : ((m : ℂ) - M) * Complex.I * π =
        ((m : ℂ) - M) * Complex.I * ((-π : ℝ) : ℂ) +
          (((m : ℤ) - M : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [ite_eq_right h, integral_exp_mul_complex (mul_ne_zero hn Complex.I_ne_zero),
      he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,sub_self,zero_div]

theorem centered_coefficient (L M : ℕ) (a : ℕ → ℂ) (ha : M ∉ range (L+1) → a M = 0) :
    (∫ θ in -π..π, Complex.exp (-((θ : ℂ) * Complex.I * ((M : ℂ) - L/2))) *
      ∑ m ∈ range (L+1), a m * Complex.exp ((θ : ℂ) * Complex.I * ((m : ℂ) - L/2))) =
        a M * (2 * π) := by
  have he (θ : ℝ) (m : ℕ) :
      Complex.exp (-((θ : ℂ) * Complex.I * ((M : ℂ) - L/2))) *
        (a m * Complex.exp ((θ : ℂ) * Complex.I * ((m : ℂ) - L/2))) =
      a m * Complex.exp (((m : ℂ) - M) * Complex.I * θ) := by
    rw [mul_left_comm,← Complex.exp_add]
    congr 2
    ring
  simp_rw [mul_sum, he]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul,integral_sector_difference]
    rw [sum_eq_single M]
    · rw [ite_eq_left rfl]
    · intro m _ hm
      rw [ite_eq_right hm,mul_zero]
    · intro hM
      rw [ha hM,zero_mul]
  · intro m _
    apply Continuous.intervalIntegrable
    fun_prop

/-- Extracting a fixed sector gives its unnormalized Gibbs trace.
The formula includes M > L, in which case both sides vanish. -/
theorem tiltZ_coefficient (b Δ z : ℝ) (L M : ℕ) :
    (∫ θ in -π..π, Complex.exp (-((θ : ℂ) * Complex.I * ((M : ℂ) - L/2))) *
      tiltZ b Δ z θ L) =
      (sectorZ M (freeExponent b z Δ L) : ℂ) * (2 * π) := by
  exact centered_coefficient L M (fun m => (sectorZ m (freeExponent b z Δ L) : ℂ))
    fun h => by rw [sectorZ_outside _ _ _ _ _ h,Complex.ofReal_zero]

/-- The actual free-end probability at M down spins, with the finite
partition and the Fourier normalization both outside the integral. -/
theorem tiltZ_inversion (b Δ z : ℝ) (L M : ℕ) :
    (mass M (freeExponent b z Δ L) : ℂ) =
      (∫ θ in -π..π, Complex.exp (-((θ : ℂ) * Complex.I * ((M : ℂ) - L/2))) *
        tiltZ b Δ z θ L) / (2 * π * (partition (freeExponent b z Δ L) : ℂ)) := by
  have hp : (2 : ℂ) * π ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [tiltZ_coefficient,mass_sectorZ,Complex.ofReal_div,← div_div,mul_div_cancel_right₀ _ hp]

/-- Equivalent form in terms of the normalized partition in the integrand. -/
theorem tiltZ_inversion_normalized (b Δ z : ℝ) (L M : ℕ) :
    (mass M (freeExponent b z Δ L) : ℂ) =
      (∫ θ in -π..π, Complex.exp (-((θ : ℂ) * Complex.I * ((M : ℂ) - L/2))) *
        (tiltZ b Δ z θ L / (partition (freeExponent b z Δ L) : ℂ))) / (2 * π) := by
  simp_rw [← mul_div_assoc]
  rw [intervalIntegral.integral_div,div_div,mul_comm (partition (freeExponent b z Δ L) : ℂ)]
  exact tiltZ_inversion b Δ z L M

end XXZ.AnnalsGibbs.Original
