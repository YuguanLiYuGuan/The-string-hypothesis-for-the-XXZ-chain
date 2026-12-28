import XXZ.PhaseFourFourierDelta
import XXZ.PhaseFourFourierEquality

/-! Integrate the angular Cesàro means and compare against a measure on
the real axis. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Harmonic
open Angles
attribute [local instance] period

variable {μ ν : FiniteMeasure Cylinder} (f : ℝ →ᵇ ℝ) (a : CircleAngle)

def projection (μ : FiniteMeasure Cylinder) (a : CircleAngle) : FiniteMeasure ℝ :=
  ⟨((μ:Measure Cylinder).restrict (line univ a)).map Prod.fst, inferInstance⟩

theorem projection_apply (μ : FiniteMeasure Cylinder) {S : Set ℝ} (hS : MeasurableSet S) :
    (projection μ a:Measure ℝ) S = (μ:Measure Cylinder) (line S a) := by
  simp only [projection, FiniteMeasure.toMeasure_mk,Measure.map_apply measurable_fst hS,
    Measure.restrict_apply (measurable_fst hS)]
  congr 1;ext; simp [line]

theorem projected (μ : FiniteMeasure Cylinder) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • ∑ m ∈ Finset.range n,
      ∫ w, weighted f a m w ∂(μ : Measure Cylinder)) atTop
      (𝓝 ((2:ℂ) * (∫ y, f y ∂(projection μ a:Measure ℝ)))) := by
  let F := fun n : ℕ => fun w : Cylinder => (2:ℂ)*f w.1*mean n a w.2
  have hf : ∀ n, Continuous (F n) := by intro n;unfold F mean;fun_prop
  have hl : Tendsto (fun n => ∫ w, F n w ∂(μ:Measure Cylinder)) atTop
      (𝓝 (∫ w, (line univ a).indicator (fun p => (2:ℂ)*f p.1) w ∂(μ:Measure Cylinder))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2*‖f‖)
      (fun n => (hf n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
    · simp only [F,norm_mul,Complex.norm_real,show ‖(2:ℂ)‖=2 by norm_num]
      apply (mul_le_of_le_one_right (by positivity) (mean_le _ _ _)).trans
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)
    · have h := (mean_limit a w.2).const_mul ((2:ℂ)*f w.1)
      by_cases he : w.2=a <;> simpa [F,indicator,line,he] using h
  rw [integral_indicator (show MeasurableSet (line univ a) from lineSubset_measurable MeasurableSet.univ a),integral_const_mul,
    integral_complex_ofReal] at hl
  simp only [projection,FiniteMeasure.toMeasure_mk]
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  apply hl.congr'
  filter_upwards with n
  rw [←integral_finsetSum _ (fun m _ => weight_integrable μ f a m),←integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [F,mean,weighted,←Finset.mul_sum,mul_smul_comm]

theorem Match.projection (h : Match μ ν) : projection μ a = projection ν a := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  let d (m : ℕ) :=
    (∫ w, weighted f a m w ∂(μ : Measure Cylinder)) -
      ∫ w, weighted f a m w ∂(ν : Measure Cylinder)
  have hd : Tendsto d atTop (𝓝 0) := by
    have hv := (delta_limit μ f a).sub (delta_limit ν f a)
    rw [sub_zero] at hv
    apply hv.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have ht : (∫ w, smoothed f m w ∂(μ : Measure Cylinder)) =
        ∫ w, smoothed f m w ∂(ν : Measure Cylinder) := by
      rw [average_integral μ f hm,average_integral ν f hm]
      congr 1
      exact integral_congr_ae (h.mono fun x hx => by simp only [hx m hm])
    unfold delta d
    rw [integral_sub (weight_integrable μ _ _ _) ((smoothed_integrable μ _ _).const_mul _),
      integral_sub (weight_integrable ν _ _ _) ((smoothed_integrable ν _ _).const_mul _),
      integral_const_mul,integral_const_mul,ht,sub_sub_sub_cancel_right]
  have hz := hd.cesaro_smul
  simp only [d,Finset.sum_sub_distrib,smul_sub] at hz
  exact Complex.ofReal_inj.mp (mul_left_cancel₀ two_ne_zero (sub_eq_zero.mp
    (tendsto_nhds_unique ((projected f a μ).sub (projected f a ν)) hz)))

theorem Match.lines (h : Match μ ν) (b : ℝ) :
    LineInvariant b (μ:Measure Cylinder) (ν:Measure Cylinder) := by
  intro S hS θ
  have he (c : CircleAngle) : (μ:Measure Cylinder) (line S c) = (ν:Measure Cylinder) (line S c) := by
    rw [←projection_apply c μ hS,←projection_apply c ν hS,h.projection c]
  rw [Measure.real,Measure.real,Measure.real,Measure.real,he,he,sub_self,sub_self]

end XXZ.Step70.Harmonic
end
