import Mathlib

/-! A single, fixed logarithm controls all the translates in angle space.
Translation invariance preserves the constant even near 0 and 1. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
namespace XXZ.Step70

abbrev angles : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
abbrev bothSides : Measure ℝ := volume.restrict (Ioo (-1:ℝ) 1)

theorem log_memLp {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞) :
    MemLp log p bothSides := by
  apply (integrable_norm_rpow_iff measurable_log.aestronglyMeasurable hp hpt).mp
  let F : ℝ → ℝ := fun x => ‖log x‖ ^ p.toReal
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hpt
  have hint : IntervalIntegrable F volume 0 1 := by
    have hl := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero p.toReal
      (show (-1:ℝ)/2 < 0 by norm_num)).bound (by norm_num : (0:ℝ)<1)
    obtain ⟨d,hd,he⟩ := (mem_nhdsGT_iff_exists_Ioo_subset'
      (show (0:ℝ)<1 by norm_num)).mp hl
    let b := min d 1
    have hb : 0 < b := lt_min hd one_pos
    have hb' : b ≤ 1 := min_le_right ..
    refine IntervalIntegrable.trans (b:=b) ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le]
      have ht : IntervalIntegrable (fun x : ℝ => x ^ ((-1:ℝ)/2)) volume 0 b :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp ht).mono'
        (show AEStronglyMeasurable F _ from (show Measurable F by unfold F; fun_prop).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hm := he (show x ∈ Ioo 0 d from ⟨hx.1,hx.2.trans_le (min_le_left ..)⟩)
      change ‖|log x| ^ p.toReal‖ ≤ (1:ℝ) * ‖x ^ ((-1:ℝ)/2)‖ at hm
      rw [one_mul,Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)] at hm
      simpa only [F,Real.norm_eq_abs] using hm
    · apply ContinuousOn.intervalIntegrable
      have h : ContinuousOn log (uIcc b 1) := by
        apply continuousOn_log.mono
        rw [uIcc_of_le hb']
        intro x hx
        exact ne_of_gt (hb.trans_le hx.1)
      exact h.norm.rpow_const (fun _ _ => Or.inr hp0.le)
  have hneg := (IntervalIntegrable.iff_comp_neg (f:=F) (a:=0) (b:=1)).mp hint
  simp only [F,log_neg_eq_log,neg_zero] at hneg
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (show (-1:ℝ) ≤ 1 by norm_num)).mp
    (hneg.symm.trans hint)

theorem shift_log (p : ℝ≥0∞) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    eLpNorm (fun a => log (a-b)) p angles ≤ eLpNorm log p bothSides := by
  have hm := (measurePreserving_sub_right (volume : Measure ℝ) b).restrict_preimage
    (measurableSet_Ioo (a:=(-1:ℝ)) (b:=1))
  rw [←eLpNorm_comp_measurePreserving measurable_log.aestronglyMeasurable hm]
  apply eLpNorm_mono_measure
  apply Measure.restrict_mono _ le_rfl
  intro a ha
  change -1 < a-b ∧ a-b < 1
  constructor <;> linarith [hb.1,hb.2,ha.1,ha.2]

end XXZ.Step70

