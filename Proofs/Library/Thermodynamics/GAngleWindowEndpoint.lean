import XXZ.PhaseFourGAngleWindowPrefix
import XXZ.PhaseFourGAngleWindowLog

/-! Step 70, step70_det.md §4.2 after (11). The endpoint weight
1+x+log⁻ x has an exponentially small tail under the actual densities.
The bounds below are independent of the finite target window. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

def endpointWeight (x : ℝ) := 1+x+logMinus x
def endpointTail (t x : ℝ) := max (endpointWeight x - (1+2*t)) 0

private def smallEndpoint (t : ℝ) :=
  (Ioc 0 (exp (-t))).indicator (fun x => -t-log x)

private def endpointBound (t x : ℝ) :=
  2*exp (-t/2)*exp ((-1/2)*x) + smallEndpoint t x

private theorem smallEndpoint_eq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    smallEndpoint t x = max (-t-log x) 0 := by
  by_cases h : x ≤ exp (-t)
  · have hh := (log_le_iff_le_exp hx).mpr h
    exact (indicator_of_mem (show x ∈ Ioc 0 (exp (-t)) from ⟨hx,h⟩) _).trans
      (max_eq_left (by linarith)).symm
  have hh := not_le.mp (mt (log_le_iff_le_exp hx).mp h)
  exact (indicator_of_notMem (show x ∉ Ioc 0 (exp (-t)) from fun he => h he.2) _).trans
    (max_eq_right (by linarith)).symm

private theorem endpointTail_bound {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    exp (-x) * endpointTail t x ≤ endpointBound t x := by
  have hu : exp (-x)*(x-t) ≤ 2*exp (-t/2)*exp ((-1/2)*x) := by
    have he : 2*exp (-t/2)*exp ((-1/2)*x) = exp (-x)*(2*exp ((x-t)/2)) := by
      rw [mul_assoc,← exp_add,mul_left_comm (exp (-x)),← exp_add]
      ring_nf
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((x-t)/2)]) (exp_pos _).le
  have hv : exp (-x)*(logMinus x-t) ≤ smallEndpoint t x := by
    rw [smallEndpoint_eq hx,logMinus,abs_of_pos hx]
    have h : max (-log x) 0 - t ≤ max (-t-log x) 0 := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith [le_max_left (-t-log x) 0]) (by linarith [le_max_right (-t-log x) 0])
    exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
      (mul_le_of_le_one_left (le_max_right _ _) (exp_le_one_iff.mpr (by linarith)))
  rw [endpointTail,endpointWeight,mul_max_of_nonneg _ _ (exp_pos _).le,mul_zero,endpointBound]
  refine max_le (by linarith) ?_
  rw [smallEndpoint_eq hx]
  exact add_nonneg (by positivity) (le_max_right _ _)

private theorem smallEndpoint_integrable (t : ℝ) : Integrable (smallEndpoint t) positiveAxis := by
  rw [smallEndpoint,integrable_indicator_iff measurableSet_Ioc,positiveAxis,IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioi,max_self]
  have h : IntegrableOn log (Ioc 0 (exp (-t))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (exp_pos _).le).mp
      intervalIntegral.intervalIntegrable_log'
  exact (integrable_const _).sub h

private theorem smallEndpoint_integral (t : ℝ) :
    (∫ x, smallEndpoint t x ∂positiveAxis) = exp (-t) := by
  have h : IntegrableOn log (Ioc 0 (exp (-t))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (exp_pos _).le).mp
      intervalIntegral.intervalIntegrable_log'
  rw [smallEndpoint,integral_indicator measurableSet_Ioc,positiveAxis,
    Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioi,max_self,
    integral_sub (integrable_const _) h,← intervalIntegral.integral_of_le (exp_pos _).le,
    intervalIntegral.integral_const,smul_eq_mul,← intervalIntegral.integral_of_le (exp_pos _).le,
    integral_log,log_exp]
  ring

private theorem endpointBound_data (t : ℝ) :
    Integrable (endpointBound t) positiveAxis ∧
      (∫ x, endpointBound t x ∂positiveAxis) = 4*exp (-t/2)+exp (-t) := by
  have hi : Integrable (fun x => 2*exp (-t/2)*exp ((-1/2)*x)) positiveAxis :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/2 < 0) 0).const_mul _
  refine ⟨hi.add (smallEndpoint_integrable t),?_⟩
  simp only [endpointBound]
  rw [integral_add hi (smallEndpoint_integrable t),integral_const_mul,smallEndpoint_integral,
    positiveAxis,integral_exp_mul_Ioi (by norm_num : (-1:ℝ)/2 < 0),mul_zero,exp_zero]
  ring

variable {C t α : ℝ}

theorem DetRow.Bounded.endpointTail_data {r : DetRow} (h : r.Bounded C)
    (hC : 0 ≤ C) (ht : 0 ≤ t) :
    Integrable (endpointTail t) r.positive ∧
    (∫ x, endpointTail t x ∂r.positive) ≤ C*r.mass * (4*exp (-t/2)+exp (-t)) := by
  have hb := (endpointBound_data t).1.const_mul (C*r.mass)
  have hm : Measurable (endpointTail t) := by unfold endpointTail endpointWeight logMinus; fun_prop
  have hp := h.mass_nonneg
  have hd : ∀ᵐ x ∂positiveAxis, ‖r.density x * endpointTail t x‖ ≤ C*r.mass*endpointBound t x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have h0 : 0 ≤ endpointTail t x := le_max_right _ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h0]
    have he := h.estimate x
    rw [abs_of_pos hx'] at he
    exact (mul_le_mul_of_nonneg_right he h0).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (endpointTail_bound hx' ht) (by positivity))
  constructor
  · rw [DetRow.positive,integrable_withDensity_iff_integrable_smul' h.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (hb.mono' (h.measurable.mul hm).aestronglyMeasurable hd).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply,smul_eq_mul,ENNReal.toReal_ofReal (h.nonnegative x)]
  · rw [h.integral_positive]
    have h1 := norm_integral_le_of_norm_le hb hd
    rw [Real.norm_eq_abs,integral_const_mul,(endpointBound_data t).2] at h1
    exact (le_abs_self _).trans h1

theorem prefix_endpointTail {k : ℕ} (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ j, (ordinaryRow α j).Bounded C) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (τ : ℕ → Measure ℝ) (hτ : ∀ j < k, τ j ≤ (ordinaryRow α j).positive) :
    (∑ j ∈ Finset.range k, (ordinaryRow α j).len * ∫ x, endpointTail t x ∂(τ j)) ≤
    2*C*(4*exp (-t/2)+exp (-t)) := by
  have hu (j : ℕ) (hj : j ∈ Finset.range k) :
      (ordinaryRow α j).len * (∫ x, endpointTail t x ∂(τ j)) ≤
      rowMass α j * (C*(4*exp (-t/2)+exp (-t))) := by
    obtain ⟨hi,hb⟩ := (h j).endpointTail_data hC ht
    have hl := integral_mono_measure (hτ j (Finset.mem_range.mp hj))
      (Eventually.of_forall fun x => (show 0 ≤ endpointTail t x from le_max_right _ _)) hi
    rw [← ordinaryRow_weight,DetRow.weight]
    exact (mul_le_mul_of_nonneg_left (hl.trans hb) (Nat.cast_nonneg _)).trans_eq (by ring)
  refine (Finset.sum_le_sum hu).trans ?_
  rw [← Finset.sum_mul,mass_used hα,mul_assoc 2]
  have hr : 0 ≤ (state α k).remainder := by unfold Pair.remainder remainingMass; positivity
  exact mul_le_mul_of_nonneg_right (sub_le_self _ hr) (by positivity)

end XXZ.Step70.Angles
