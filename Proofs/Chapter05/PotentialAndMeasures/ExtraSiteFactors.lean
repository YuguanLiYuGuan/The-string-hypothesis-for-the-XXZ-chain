import Bridge.SixDensity
import AFYFactor

/-! Endpoint factors in equations (2.7) and (6.1). Only the endpoints
of the four paired arcs enter this test. Interior weights may vanish. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Plane Ang Har Filter Set
open scoped Topology Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem sin_half_period {z : ℝ} (hz : |z| < 1) (k : ℤ) :
    Real.sin ((π * (1-z) + 2 * k * π) / 2) ≠ 0 := by
  rw [show (π * (1-z) + 2 * k * π) / 2 = π * (1-z) / 2 + k * π by ring,
    Real.sin_add_int_mul_pi]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).ne'

theorem plane_site_ne {α : ℝ} {J : ℕ∞} {j : ℕ} (hL : IsLen α J)
    (hj : 1 ≤ j) (hj' : (j:ℕ∞) ≤ J) :
    Real.sin (hgtT α j / 2) ≠ 0 ∧ Real.sin (hgtO α j / 2) ≠ 0 := by
  obtain ⟨hc,hd,hA,h₁⟩ := row_data hL hj hj'
  have hu : |(row α j).σ * (row α j).A| < 1 := by
    rw [sg_abs', abs_of_pos (show 0 < (row α j).A by linarith)]; exact h₁
  have hv : |(row α j).σ * ((row α j).A - 2 * (row α j).c)| < 1 := by
    rw [sg_abs', abs_lt]
    constructor <;> linarith
  obtain ⟨k,hk⟩ := (Plane.phase_int α j).2
  refine ⟨by simpa [hgtT] using sin_half_period hu 0, ?_⟩
  rw [show hgtO α j = π*(1 - (row α j).σ * ((row α j).A - 2 * (row α j).c)) +
    2 * k * π by unfold hgtO; rw [← hk]; ring]
  exact sin_half_period hv k

theorem sinh_site_ne {θ : ℝ} (ht : Real.sin (θ/2) ≠ 0) :
    Complex.sinh ((θ:ℂ) * Complex.I / 2) ≠ 0 ∧
    Complex.sinh (-((θ:ℂ) * Complex.I) / 2) ≠ 0 := by
  have he : Complex.sinh ((θ:ℂ) * Complex.I / 2) ≠ 0 := by
    rw [show (θ:ℂ) * Complex.I / 2 = ((θ/2:ℝ):ℂ)*Complex.I by push_cast; ring,
        Complex.sinh_mul_I, ← Complex.ofReal_sin]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  exact ⟨he, by rw [neg_div, Complex.sinh_neg]; exact neg_ne_zero.mpr he⟩

theorem circle_site_ne (x : ℝ) {θ : ℝ} (ht : θ ≠ 0) :
    Complex.sin (((x:ℂ) + θ * Complex.I) / 2) ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hi := congrArg Complex.im hk
  simp [div_eq_mul_inv] at hi
  apply ht
  linarith

/-- Coordinate at real infinity for the rational weights. -/
theorem rational_site (w a : ℂ) (hw : w ≠ 0) :
    w⁻¹ * ((w+a)/2) = (1 + a*w⁻¹) / 2 := by field_simp

/-- Both ends use a holomorphic function of the small coordinate, with
nonzero limit. These are the identities before taking the rL-th power. -/
theorem plane_site_inf (w a : ℂ) :
    Complex.exp (-(w/2)) * Complex.sinh ((w+a)/2) =
      (Complex.exp (a/2) - Complex.exp (-(a/2)) * Complex.exp (-(w/2))^2) / 2 ∧
    Complex.exp (w/2) * Complex.sinh ((w+a)/2) =
      (Complex.exp (a/2) * Complex.exp (w/2)^2 - Complex.exp (-(a/2))) / 2 := by
  constructor <;> rw [Complex.sinh, ← mul_div_assoc, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
    sq, ← Complex.exp_add, ← Complex.exp_add] <;> ring_nf

#print axioms plane_site_ne
#print axioms sinh_site_ne
#print axioms circle_site_ne
#print axioms rational_site
#print axioms plane_site_inf
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
