import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! Compare edge heights by distance to zero on the circle.
The same height is written in the sine and hyperbolic coordinates. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open Real
set_option maxHeartbeats 1000000

def edgeHeight (x : ℝ) (θ : AddCircle (2*π)) :=
  Real.log (Real.sqrt ((Real.cosh x - Real.cos ‖θ‖)/2))

theorem cos_angle (y : ℝ) : Real.cos ‖(y : AddCircle (2*π))‖ = Real.cos y := by
  rw [AddCircle.norm_eq,Real.cos_abs,Real.cos_sub_int_mul_two_pi]

theorem edgeHeight_sin (z : ℂ) :
    edgeHeight (2*z.im) ((2*z.re : ℝ) : AddCircle (2*π)) = Real.log ‖Complex.sin z‖ := by
  have h : ‖Complex.sin z‖ ^ 2 = (Real.cosh (2*z.im) - Real.cos (2*z.re))/2 := by
    rw [Complex.sin_eq,Complex.sq_norm,Complex.normSq_apply]
    simp only [← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      mul_one,sub_zero,zero_add,add_zero,Real.cosh_two_mul,Real.cosh_sq,Real.cos_two_mul_eq_one_sub]
    ring_nf
    rw [Real.cos_sq',Real.cosh_sq]
    ring
  rw [edgeHeight,cos_angle,← h,Real.sqrt_sq (norm_nonneg _)]

theorem edgeHeight_sinh (z : ℂ) :
    edgeHeight (2*z.re) ((2*z.im : ℝ) : AddCircle (2*π)) = Real.log ‖Complex.sinh z‖ := by
  have he := edgeHeight_sin (z*Complex.I)
  rw [Complex.sin_mul_I,norm_mul,Complex.norm_I,mul_one] at he
  simpa only [edgeHeight,Complex.mul_I_re,Complex.mul_I_im,mul_neg,AddCircle.coe_neg,norm_neg] using he

theorem edgeHeight_mono {x : ℝ} (hx : x ≠ 0) {θ φ : AddCircle (2*π)}
    (h : ‖θ‖ < ‖φ‖) : edgeHeight x θ < edgeHeight x φ := by
  have hr (u : AddCircle (2*π)) : ‖u‖ ∈ Set.Icc (0:ℝ) π := by
    have h' := AddCircle.norm_le_half_period (2*π) (x:=u) Real.two_pi_pos.ne'
    rw [abs_of_pos Real.two_pi_pos,mul_div_cancel_left₀ _ (two_ne_zero (α:=ℝ))] at h'
    exact ⟨norm_nonneg _,h'⟩
  have hc := Real.strictAntiOn_cos (hr θ) (hr φ) h
  have hp : 0 < (Real.cosh x - Real.cos ‖θ‖)/2 :=
    half_pos (sub_pos.mpr ((Real.cos_le_one _).trans_lt (Real.one_lt_cosh.mpr hx)))
  exact Real.log_lt_log (Real.sqrt_pos.2 hp) (Real.sqrt_lt_sqrt hp.le
    (div_lt_div_of_pos_right (sub_lt_sub_left hc _) zero_lt_two))

#print axioms XXZ.StringsIX.Segment.edgeHeight_sin
#print axioms XXZ.StringsIX.Segment.edgeHeight_sinh
#print axioms XXZ.StringsIX.Segment.edgeHeight_mono
end XXZ.StringsIX.Segment
end
