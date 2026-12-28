import XXZ.PhaseFourGAngleMarginal

/-! Step 70 §6. Every cylinder ball projects into a real interval, whose
candidate mass is bounded by a constant times the radius. -/
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace XXZ.Step70.Angles

variable {α R : ℝ}

theorem candidate_real_set_le (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hR : R ∈ Ico (0:ℝ) 1) (ha : 1-α ≤ R) (hb : α ≤ R)
    (S : Set ℝ) (hm : MeasurableSet S) :
    candidate α (Prod.fst ⁻¹' S) ≤ ENNReal.ofReal (2*densityBound R) * volume S := by
  rw [← Measure.map_apply measurable_fst hm,candidate_real_marginal hα hi,withDensity_apply _ hm]
  have hl (x : ℝ) : ENNReal.ofReal (realDensity α x) ≤ ENNReal.ofReal (2*densityBound R) := by
    have he : exp (-|x|) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    have hd := densityBound_pos hR
    apply ENNReal.ofReal_le_ofReal
    refine (realDensity_data hα hi hR ha hb x).2.2.trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) he
  exact (lintegral_mono hl).trans_eq (by rw [setLIntegral_const])

theorem candidate_real_interval_le (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hR : R ∈ Ico (0:ℝ) 1) (ha : 1-α ≤ R) (hb : α ≤ R) (x r : ℝ) :
    candidate α (Prod.fst ⁻¹' Icc (x-r) (x+r)) ≤ ENNReal.ofReal (4*densityBound R*r) := by
  have hd := densityBound_pos hR
  refine (candidate_real_set_le hα hi hR ha hb _ measurableSet_Icc).trans_eq ?_
  rw [Real.volume_Icc,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem candidate_ball_le (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hR : R ∈ Ico (0:ℝ) 1) (ha : 1-α ≤ R) (hb : α ≤ R) (x : Cylinder) (r : ℝ) :
    candidate α (Metric.ball x r) ≤ ENNReal.ofReal (4*densityBound R*r) := by
  refine (measure_mono ?_).trans (candidate_real_interval_le hα hi hR ha hb x.1 r)
  intro y hy
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hy
  have h := hy.1.le
  rw [Real.dist_eq,abs_le] at h
  change x.1-r ≤ y.1 ∧ y.1 ≤ x.1+r
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

end XXZ.Step70.Angles
