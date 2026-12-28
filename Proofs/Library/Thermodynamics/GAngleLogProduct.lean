import XXZ.PhaseFourGAngleLogDistance
import XXZ.PhaseFourGAngleRowLimit
import XXZ.PhaseFourGAngleDensityMoment

/-! Step 70 determinant §6, integrable majorants in (19).
The shear (x,y) ↦ (x-y,y) preserves planar Lebesgue measure. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

abbrev positiveAxis : Measure ℝ := volume.restrict (Ioi (0:ℝ))
abbrev positivePair : Measure (ℝ × ℝ) := positiveAxis.prod positiveAxis
def weightedPair (z : ℝ × ℝ) := pairBound z.1 z.2 * exp (-|z.1|) * exp (-|z.2|)
def weightedSingle (x : ℝ) := pairBound x 0 * exp (-|x|)

theorem logMinus_measurable : Measurable logMinus := by
  unfold logMinus
  fun_prop

theorem logMinus_integrable : Integrable logMinus := by
  have hl : IntervalIntegrable log volume (-1) 1 := intervalIntegral.intervalIntegrable_log'
  have ht := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp hl
  have hh := (integrable_indicator_iff measurableSet_Ioo).mpr ht
  refine hh.abs.mono' logMinus_measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (logMinus_nonneg _)]
  by_cases hx : x ∈ Ioo (-1:ℝ) 1
  · rw [indicator_of_mem hx,logMinus,log_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  · have h : 1 ≤ |x| := le_of_not_gt (fun h => hx (abs_lt.mp h))
    rw [indicator_of_notMem hx,abs_zero,logMinus]
    exact max_le (neg_nonpos.mpr (log_nonneg h)) le_rfl

theorem weightedSingle_integrable : Integrable weightedSingle := by
  have hd : Integrable (fun x : ℝ => logMinus x * exp (-|x|)) := by
    refine logMinus_integrable.mono' (logMinus_measurable.mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hh := logMinus_nonneg x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hh (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  have h := ((integrable_exp_neg_abs.const_mul (log 4)).add integrable_abs_exp).add (hd.const_mul 2)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [weightedSingle,pairBound]
  ring

theorem weightedPair_integrable : Integrable weightedPair (volume.prod volume) := by
  have hd : Integrable (fun z : ℝ × ℝ => logMinus (z.1-z.2) * exp (-|z.2|)) (volume.prod volume) :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
      (logMinus_integrable.mul_prod integrable_exp_neg_abs)
  have ht : Integrable (fun z : ℝ × ℝ => logMinus (z.1-z.2) * exp (-|z.2|) * exp (-|z.1|))
      (volume.prod volume) := by
    refine hd.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (hd.aestronglyMeasurable.mul (by fun_prop))
    have hh := logMinus_nonneg (z.1-z.2)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  have h := ((((integrable_exp_neg_abs.mul_prod integrable_exp_neg_abs).const_mul (log 4)).add
    (integrable_abs_exp.mul_prod integrable_exp_neg_abs)).add
      (integrable_exp_neg_abs.mul_prod integrable_abs_exp)).add (ht.const_mul 2)
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp [weightedPair,pairBound]
  ring

theorem weightedPair_positive_integrable : Integrable weightedPair positivePair := by
  rw [positivePair,positiveAxis,Measure.prod_restrict]
  exact weightedPair_integrable.restrict

theorem positivePair_ae : ∀ᵐ z ∂positivePair, 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2 := by
  refine (Measure.ae_prod_iff_ae_ae (μ:=positiveAxis) (ν:=positiveAxis)
    (p:=fun z => 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2) (by measurability)).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioi,Measure.ae_ne _ x] with y hy hne
  exact ⟨hx,hy,Ne.symm hne⟩

end XXZ.Step70.Angles
