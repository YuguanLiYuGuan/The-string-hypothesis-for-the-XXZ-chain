import XXZ.PhaseFourFourierAverage

/-! Fubini for the radial smoothing of a nonzero angular coefficient. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Harmonic
open Angles
attribute [local instance] period

variable (μ : FiniteMeasure Cylinder) (f : ℝ →ᵇ ℝ) {m : ℕ}

lemma profile_product (hm : 0 < m) :
    Integrable (Function.uncurry (fun x : ℝ => fun w : Cylinder =>
      (f x : ℂ)*profile m x w)) (volume.prod (μ : Measure Cylinder)) := by
  let D := fun x : ℝ => exp (-(m:ℝ)*|x|)
  have hi : Integrable (fun p : ℝ × Cylinder => D (p.1-p.2.1))
      (volume.prod (μ : Measure Cylinder)) := by
    rw [integrable_prod_iff' (Continuous.aestronglyMeasurable (by unfold D;fun_prop))]
    refine ⟨Eventually.of_forall fun w => ?_,?_⟩
    · simpa only [sub_eq_add_neg] using (expAbs_integrable (b:=m) (by positivity)).comp_add_right (-w.1)
    · simp only [show ∀ w : Cylinder, (∫ x, ‖D (x-w.1)‖) = ∫ x, ‖D x‖ from
        fun w => integral_sub_right_eq_self (fun x => ‖D x‖) w.1]
      exact integrable_const _
  refine (hi.const_mul ‖f‖).mono' (Continuous.aestronglyMeasurable
    (by unfold Function.uncurry profile; fun_prop)) ?_
  filter_upwards with p
  simp only [Function.uncurry,D,profile,norm_mul,unitary,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (exp_pos _).le

def smoothed (f : ℝ →ᵇ ℝ) (m : ℕ) (w : Cylinder) : ℂ :=
  (average f m w.1:ℂ)*fourier (-(m:ℤ)) w.2

theorem average_integral (hm : 0 < m) :
    ∫ w, smoothed f m w ∂(μ : Measure Cylinder) =
      (m:ℂ) * ∫ x, (f x:ℂ)*moment μ m x := by
  have he (x : ℝ) : (f x:ℂ)*moment μ m x =
      ∫ w, (f x:ℂ)*profile m x w ∂(μ : Measure Cylinder) := (integral_const_mul ..).symm
  simp_rw [he]
  rw [integral_integral_swap (profile_product μ f hm),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [smoothed,average_eq f hm,Complex.ofReal_mul,Complex.ofReal_natCast,← integral_complex_ofReal]
  rw [mul_assoc,←integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.ofReal_mul,profile]
  ring

end XXZ.Step70.Harmonic
end
