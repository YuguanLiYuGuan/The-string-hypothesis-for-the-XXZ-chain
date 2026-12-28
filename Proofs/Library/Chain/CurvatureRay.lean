import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv

/-! A nonzero homogeneous term whose real part is largest on the real
axis at fixed real part can have degree at most two. If it has degree
two, its coefficient must be positive. We use the complex exponential,
logarithm and norm estimates from Mathlib 4.36.0, commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache-2.0). -/
noncomputable section
open Filter Set
open scoped Real Topology
namespace XXZ.AnnalsGibbs.Original
namespace Curvature

variable {n : ℕ} {c : ℂ}

/-- A direction on which the leading term equals one must itself be
real. Otherwise projection on the real axis strictly reduces its norm. -/
theorem direction_real (hn : 0 < n) (hc : c ≠ 0)
    (h : ∀ a : ℂ, (a ^ n * c).re ≤ ((a.re : ℂ) ^ n * c).re)
    {a : ℂ} (ha : a ^ n * c = 1) : a.im = 0 := by
  by_contra hi
  have hlt : ‖(a.re : ℂ) ^ n * c‖ < ‖a ^ n * c‖ := by
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (Complex.abs_re_lt_norm.mpr hi) (abs_nonneg _) hn.ne')
      (norm_pos_iff.mpr hc)
  have he := ((h a).trans (Complex.re_le_norm _)).trans_lt hlt
  rw [ha,Complex.one_re,norm_one] at he
  exact lt_irrefl _ he

theorem root_of_coefficient (hn : 0 < n) (hc : c ≠ 0) :
    ∃ a : ℂ, a ^ n * c = 1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨Complex.exp (Complex.log (c⁻¹) / n),?_⟩
  rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ hn',Complex.exp_log (inv_ne_zero hc),
    inv_mul_cancel₀ hc]

theorem nonreal_root_of_unity (hn : 2 < n) :
    ∃ u : ℂ, u ^ n = 1 ∧ u.im ≠ 0 := by
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let t := 2 * π / (n : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < π := by
    unfold t
    rw [div_lt_iff₀ hp]
    nlinarith [Real.pi_pos]
  refine ⟨Complex.exp ((t : ℂ) * Complex.I),?_,?_⟩
  · rw [← Complex.exp_nat_mul,← mul_assoc]
    have he : (n : ℂ) * t = 2 * π := by
      unfold t
      push_cast
      rw [mul_div_cancel₀ _ hn0]
    rw [he,Complex.exp_two_pi_mul_I]
  · rw [Complex.exp_ofReal_mul_I_im]
    exact (Real.sin_pos_of_pos_of_lt_pi ht ht').ne'

theorem degree_two (hn : 2 ≤ n) (hc : c ≠ 0)
    (h : ∀ a : ℂ, (a ^ n * c).re ≤ ((a.re : ℂ) ^ n * c).re) :
    n = 2 ∧ ∃ r : ℝ, 0 < r ∧ c = r := by
  have hn' : 0 < n := by omega
  obtain ⟨a,ha⟩ := root_of_coefficient hn' hc
  have hi := direction_real hn' hc h ha
  have he : (a.re : ℂ) = a := Complex.ext rfl hi.symm
  have ha0 : a.re ≠ 0 := by
    intro hz
    rw [← he,hz,Complex.ofReal_zero,zero_pow hn'.ne',zero_mul] at ha
    exact zero_ne_one ha
  have hn2 : n = 2 := by
    by_contra hne
    obtain ⟨u,hu,hui⟩ := nonreal_root_of_unity (show 2 < n by omega)
    have hi' : (a * u).im = 0 := direction_real hn' hc h
      (by rw [mul_pow,hu,mul_one,ha])
    rw [Complex.mul_im,hi,zero_mul,add_zero] at hi'
    exact mul_ne_zero ha0 hui hi'
  refine ⟨hn2,(a.re ^ 2)⁻¹,inv_pos.mpr (sq_pos_of_ne_zero ha0),?_⟩
  rw [Complex.ofReal_inv,Complex.ofReal_pow,he]
  rw [hn2] at ha
  exact (inv_eq_of_mul_eq_one_right ha).symm

end Curvature

end XXZ.AnnalsGibbs.Original
