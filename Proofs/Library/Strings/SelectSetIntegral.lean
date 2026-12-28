import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Integration over a measurable part of a bounded observation window
is a continuous linear functional on Lᵖ, including at p = 1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open scoped ENNReal
variable {Y : Type} [MeasurableSpace Y] {m : Measure Y} [IsFiniteMeasure m]
  {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

def windowFactor (m : Measure Y) (p : ℝ≥0∞) : ℝ :=
  (m univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / p.toReal)).toReal

theorem window_bound (f : Lp ℝ p m) :
    (∫ y, ‖f y‖ ∂m) ≤ windowFactor m p * ‖f‖ := by
  by_cases hz : m = 0
  · simp only [hz,integral_zero_measure]
    exact mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.out (Lp.aestronglyMeasurable f)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
    (ENNReal.rpow_ne_top_of_ne_zero (Measure.measure_univ_ne_zero.mpr hz)
      (measure_ne_top _ _))) h
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),ENNReal.toReal_mul,mul_comm] at ht
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),Lp.norm_def]
  exact ht

def windowLinear (m : Measure Y) [IsFiniteMeasure m] (p : ℝ≥0∞) [hq : Fact (1 ≤ p)] (s : Set Y) :
    Lp ℝ p m →ₗ[ℝ] ℝ where
  toFun := fun f => ∫ y in s, f y ∂m
  map_add' := by
    intro f g
    refine (integral_congr_ae ((Lp.coeFn_add f g).filter_mono ae_restrict_le)).trans ?_
    exact integral_add ((Lp.memLp f).integrable hq.out).integrableOn
      ((Lp.memLp g).integrable hq.out).integrableOn
  map_smul' := by
    intro c f
    refine (integral_congr_ae ((Lp.coeFn_smul c f).filter_mono ae_restrict_le)).trans ?_
    exact integral_smul c f

def windowIntegral (m : Measure Y) [IsFiniteMeasure m] (p : ℝ≥0∞) [hq : Fact (1 ≤ p)]
    (s : Set Y) : Lp ℝ p m →L[ℝ] ℝ :=
  (windowLinear m p s).mkContinuous (windowFactor m p) (by
    intro f
    change ‖∫ y in s, f y ∂m‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (window_bound f))
    exact setIntegral_le_integral ((Lp.memLp f).integrable hq.out).norm
      (ae_of_all m fun y => norm_nonneg _))

theorem windowIntegral_apply (s : Set Y) (f : Lp ℝ p m) :
    windowIntegral m p s f = ∫ y in s, f y ∂m := rfl

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.window_bound
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.windowIntegral_apply
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
