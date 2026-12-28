import StringsIX.OddFilling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FunProp

/-! Endpoint limits on the full real line in §5.6. -/
noncomputable section
namespace XXZ.StringsIX.Odd
open MeasureTheory Real Filter
open scoped Topology
variable {t l γ : ℝ → ℝ} {s : ℝ}

theorem W_bound (T l γ : ℝ) (ht : 0 ≤ T) : |W T l γ| ≤ T := by
  have ha := filling l γ
  have hb := filling (-l) γ
  apply abs_le.mpr
  unfold W
  constructor <;> nlinarith

theorem W_integrable (ht : Integrable t) (hn : ∀ x, 0 ≤ t x) (hl : Measurable l)
    (hg : Measurable γ) : Integrable (fun x => W (t x) (l x) (γ x)) := by
  apply ht.mono'
  · have ht' := ht.aestronglyMeasurable
    have h₁ : Measurable (fun x => f (l x) (γ x)) := by unfold f; fun_prop
    have h₂ : Measurable (fun x => f (-l x) (γ x)) := by unfold f; fun_prop
    exact (ht'.sub (ht'.mul h₁.aestronglyMeasurable)).sub (ht'.mul h₂.aestronglyMeasurable)
  · exact .of_forall fun x => by rw [norm_eq_abs]; exact W_bound _ _ _ (hn x)

theorem tanh_lim : Tendsto tanh atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => exp (-x) / exp x) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_atTop Real.tendsto_exp_atTop
  have h := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub he).div
    ((tendsto_const_nhds (x:=(1:ℝ))).add he) (by norm_num)
  simp only [sub_zero,add_zero,div_one] at h
  refine h.congr (fun x => ?_)
  simp only [Pi.div_apply,tanh_eq]
  have := exp_pos x
  have := exp_pos (-x)
  field_simp

theorem left_lim : Tendsto tanh atBot (𝓝 (-1)) := by
  simpa only [Function.comp_def,tanh_neg,neg_neg] using
    (tanh_lim.comp tendsto_neg_atBot_atTop).neg

theorem tanh_cont : Continuous tanh := by
  simp only [show tanh = fun x => sinh x / cosh x by ext x; rw [tanh_eq_sinh_div_cosh]]
  exact continuous_sinh.div continuous_cosh (fun x => (cosh_pos x).ne')

def response (s : ℝ) (w : ℝ → ℝ) (x : ℝ) := (s/2) * ∫ y, w y * tanh (s*(x-y)/2)

theorem right {w : ℝ → ℝ} (hw : Integrable w) (hs : 0 < s) :
    Tendsto (response s w) atTop (𝓝 (s/2 * ∫ y, w y)) := by
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun y => |w y|)
    (.of_forall fun x => hw.aestronglyMeasurable.mul ?_)
    (.of_forall fun x => .of_forall fun y => ?_) hw.abs (.of_forall fun y => ?_)
  · apply Continuous.aestronglyMeasurable
    exact tanh_cont.comp (show Continuous (fun y => s*(x-y)/2) by fun_prop)
  · rw [norm_mul,norm_eq_abs,norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one _).le
  · have h : Tendsto (fun x => s*(x-y)/2) atTop atTop := by
      apply Tendsto.atTop_div_const (by norm_num)
      apply Tendsto.const_mul_atTop hs
      exact tendsto_atTop.2 fun z => (eventually_ge_atTop (z+y)).mono fun x hx => by linarith
    simpa only [Function.comp_def,mul_one] using (tanh_lim.comp h).const_mul (w y)

theorem left {w : ℝ → ℝ} (hw : Integrable w) (hs : 0 < s) :
    Tendsto (response s w) atBot (𝓝 (-(s/2 * ∫ y, w y))) := by
  rw [← mul_neg,← integral_neg]
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun y => |w y|)
    (.of_forall fun x => hw.aestronglyMeasurable.mul ?_)
    (.of_forall fun x => .of_forall fun y => ?_) hw.abs (.of_forall fun y => ?_)
  · apply Continuous.aestronglyMeasurable
    exact tanh_cont.comp (show Continuous (fun y => s*(x-y)/2) by fun_prop)
  · rw [norm_mul,norm_eq_abs,norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one _).le
  · have h : Tendsto (fun x => s*(x-y)/2) atBot atBot := by
      apply Tendsto.atBot_div_const (by norm_num)
      apply Tendsto.const_mul_atBot hs
      exact tendsto_atBot.2 fun z => (eventually_le_atBot (z+y)).mono fun x hx => by linarith
    simpa only [Function.comp_def,mul_neg,mul_one] using (left_lim.comp h).const_mul (w y)

#print axioms W_integrable
#print axioms right
#print axioms left
end XXZ.StringsIX.Odd
end
