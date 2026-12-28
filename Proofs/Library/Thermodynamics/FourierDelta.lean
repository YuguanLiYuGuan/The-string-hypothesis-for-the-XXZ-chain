import XXZ.PhaseFourFourierSmooth
import XXZ.PhaseFourFourierCesaro

/-! A finite-measure uniqueness criterion using only nonzero frequencies. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Harmonic
open Angles
attribute [local instance] period

variable (μ : FiniteMeasure Cylinder) (f : ℝ →ᵇ ℝ) (a : CircleAngle)

lemma average_cont (m : ℕ) : Continuous (average f m) := by
  apply continuous_of_dominated
    (bound:=fun t : ℝ => exp (-|t|)*‖f‖)
  · intro y; exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro y
    filter_upwards with t
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (exp_pos _).le
  · exact exp_ok.mul_const _
  · exact Eventually.of_forall fun t => by fun_prop

def weighted (f : ℝ →ᵇ ℝ) (a : CircleAngle) (m : ℕ) (w : Cylinder) :=
  (2:ℂ)*f w.1*(fourier (m:ℤ) a*fourier (-(m:ℤ)) w.2)

def delta (μ : FiniteMeasure Cylinder) (f : ℝ →ᵇ ℝ) (a : CircleAngle) (m : ℕ) :=
  ∫ w, weighted f a m w - fourier m a*smoothed f m w ∂(μ : Measure Cylinder)

lemma weight_integrable (m : ℕ) :
    Integrable (weighted f a m) (μ : Measure Cylinder) := by
  refine (integrable_const (2*‖f‖)).mono' (Continuous.aestronglyMeasurable
    (by unfold weighted;fun_prop)) ?_
  filter_upwards with w
  simp only [weighted,norm_mul,unitary,mul_one,Complex.norm_real,
    show ‖(2:ℂ)‖=2 by norm_num]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by norm_num)

lemma smoothed_integrable (m : ℕ) :
    Integrable (smoothed f m) (μ : Measure Cylinder) := by
  have hc : Continuous (smoothed f m) := by
    unfold smoothed
    exact (Complex.continuous_ofReal.comp ((average_cont f m).comp continuous_fst)).mul
      ((fourier _).continuous.comp continuous_snd)
  refine (integrable_const (2*‖f‖)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with w
  simp only [smoothed,norm_mul,unitary,mul_one,Complex.norm_real]
  exact average_bound f m w.1

lemma delta_limit : Tendsto (delta μ f a) atTop (𝓝 0) := by
  have h (m : ℕ) (w : Cylinder) :
      ‖weighted f a m w - fourier m a*smoothed f m w‖ =
      ‖2*f w.1-average f m w.1‖ := by
    rw [weighted,smoothed,show ∀ x y z t : ℂ, x*(y*z)-y*(t*z)=(x-t)*(y*z) by
        intros;ring,norm_mul,norm_mul,unitary,unitary,mul_one,mul_one]
    exact congrArg (‖·‖) (show (2:ℂ)*f w.1-average f m w.1 =
        ((2*f w.1-average f m w.1:ℝ):ℂ) by push_cast; rfl) |>.trans (Complex.norm_real _)
  unfold delta
  rw [← integral_zero (μ:=(μ : Measure Cylinder)) (G:=ℂ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 2*‖f‖+2*‖f‖)
    (fun m => ((weight_integrable μ f a m).sub
      ((smoothed_integrable μ f m).const_mul _)).aestronglyMeasurable)
    (integrable_const _) (fun m => Eventually.of_forall fun w => ?_)
    (Eventually.of_forall fun w => ?_)
  · rw [h]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by norm_num))
      (average_bound f m _)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [h]
    simpa using ((tendsto_const_nhds (x:=2*f w.1)).sub (average_limit f w.1)).norm

end XXZ.Step70.Harmonic
end
