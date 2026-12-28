import XXZ.PhaseFourFourierMeasure
import XXZ.PhaseFourGAnglePotentialTransform
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! An approximate identity on the real coordinate. It suffices to
identify the masses on individual lines. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Harmonic
open Angles

def average (f : ℝ →ᵇ ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∫ t : ℝ, exp (-|t|) * f (t / m + y)

lemma exp_int : (∫ t : ℝ, exp (-|t|)) = 2 := by
  simpa [cosineTransform] using expAbs_cosineTransform (b:=1) (by simp) 0

lemma exp_ok : Integrable (fun t : ℝ => exp (-|t|)) := by
  simpa using expAbs_integrable (b:=1) (by simp)

lemma average_bound (f : ℝ →ᵇ ℝ) (m : ℕ) (y : ℝ) : ‖average f m y‖ ≤ 2*‖f‖ := by
  rw [← exp_int,← integral_mul_const]
  apply norm_integral_le_of_norm_le (exp_ok.mul_const _)
  filter_upwards with t
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (exp_pos _).le

lemma average_limit (f : ℝ →ᵇ ℝ) (y : ℝ) :
    Tendsto (fun m : ℕ => average f m y) atTop (𝓝 (2*f y)) := by
  rw [← exp_int,← integral_mul_const]
  refine tendsto_integral_of_dominated_convergence
    (fun t : ℝ => exp (-|t|)*‖f‖) (fun m => Continuous.aestronglyMeasurable (by fun_prop))
    (exp_ok.mul_const _) (fun m => ?_) ?_
  · filter_upwards with t
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (exp_pos _).le
  filter_upwards with t
  have h : Tendsto (fun m : ℕ => t/m+y) atTop (𝓝 y) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat t).add_const y
  exact (f.continuous.continuousAt.tendsto.comp h).const_mul _

lemma average_eq (f : ℝ →ᵇ ℝ) {m : ℕ} (hm : 0 < m) (y : ℝ) :
    average f m y = (m:ℝ) * ∫ x, exp (-(m:ℝ)*|x-y|)*f x := by
  let F := fun x : ℝ => exp (-(m:ℝ)*|x-y|)*f x
  rw [← integral_add_right_eq_self F y, ← smul_eq_mul,
    ← abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)),← Measure.integral_comp_div]
  unfold average
  apply integral_congr_ae
  filter_upwards with t
  unfold F
  rw [add_sub_cancel_right,abs_div, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)),
    neg_mul,mul_div_cancel₀ _ (by positivity)]

end XXZ.Step70.Harmonic
end
