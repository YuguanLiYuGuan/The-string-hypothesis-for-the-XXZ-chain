import StringsIX.GridIXZeros
import StringsIX.GridIXWeak
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Transfer weak convergence of the real projections to weak convergence
of the original complex measures when the imaginary parts vanish uniformly
on an eventually full measure set. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

open MeasureTheory BoundedContinuousFunction

variable {μ : ℕ → FiniteMeasure ℂ} {ν : FiniteMeasure ℝ}
    {r : ℕ → ℝ} {a d : ℝ}

def NearAxis (μ : ℕ → FiniteMeasure ℂ) (a d : ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ᵐ z ∂(μ i:Measure ℂ), z.re ∈ Icc a d ∧ |z.im| ≤ r i

theorem NearAxis.control (h : NearAxis μ a d r) (hr : Tendsto r atTop (𝓝 0))
    (f : ℂ →ᵇ ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᵐ z ∂(μ i:Measure ℂ), ‖f z - f z.re‖ ≤ ε := by
  let K := Complex.ofReal '' Icc a d
  have hk : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hc : IsCompact (cthickening 1 K) := hk.cthickening
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous f.continuous.continuousOn) ε he
  filter_upwards [h,hr.eventually (gt_mem_nhds (lt_min zero_lt_one hδ))] with i hi hd
  filter_upwards [hi] with z hz
  have h₁ : (z.re:ℂ) ∈ K := ⟨z.re,hz.1,rfl⟩
  have h₂ := closedBall_subset_cthickening h₁ 1
  have ht : dist z (z.re:ℂ) < min 1 δ := by
    rw [dist_eq_norm,norm_vertical]
    exact hz.2.trans_lt hd
  rw [← dist_eq_norm]
  exact (hu z (h₂ (mem_closedBall.mpr (lt_min_iff.mp ht).1.le)) _
    (h₂ (mem_closedBall_self zero_le_one)) (lt_min_iff.mp ht).2).le

theorem NearAxis.integral (h : NearAxis μ a d r) (hr : Tendsto r atTop (𝓝 0))
    (hm : Tendsto (fun i => ((μ i).mass:ℝ)) atTop (𝓝 (ν.mass:ℝ))) (f : ℂ →ᵇ ℝ) :
    Tendsto (fun i => (∫ z, f z ∂(μ i:Measure ℂ)) -
      ∫ z, f z.re ∂(μ i:Measure ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let C := (ν.mass:ℝ) + 1
  have hc : 0 < C := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) zero_lt_one
  have hp := div_pos he hc
  filter_upwards [h.control hr f hp,hm.eventually (gt_mem_nhds (lt_add_one _))] with i hi hμ
  have hm' : (μ i:Measure ℂ).real univ < C := hμ
  let g : ℂ →ᵇ ℝ := f.compContinuous
    ⟨fun z : ℂ => (z.re:ℂ),Complex.continuous_ofReal.comp Complex.continuous_re⟩
  rw [dist_zero_right,← integral_sub (f.integrable _) (show
    Integrable (fun z : ℂ => f z.re) (μ i:Measure ℂ) from g.integrable _)]
  apply (norm_integral_le_of_norm_le_const hi).trans_lt
  exact (mul_lt_mul_of_pos_left hm' hp).trans_eq (div_mul_cancel₀ _ hc.ne')

theorem NearAxis.weak (h : NearAxis μ a d r) (hr : Tendsto r atTop (𝓝 0))
    (hp : Tendsto (fun i => (μ i).map Complex.re) atTop (𝓝 ν)) :
    Tendsto μ atTop (𝓝 (ν.map Complex.ofReal)) := by
  have hm : Tendsto (fun i => ((μ i).mass:ℝ)) atTop (𝓝 (ν.mass:ℝ)) := by
    apply NNReal.tendsto_coe.mpr
    exact hp.mass.congr fun i => by
      rw [FiniteMeasure.mass,FiniteMeasure.map_apply _ Complex.continuous_re.measurable
        MeasurableSet.univ,preimage_univ]
      rfl
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : ℝ →ᵇ ℝ := f.compContinuous ⟨Complex.ofReal,Complex.continuous_ofReal⟩
  have hg := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hp g
  have hh : Tendsto (fun i => ∫ z, f z.re ∂(μ i:Measure ℂ)) atTop
      (𝓝 (∫ z, f z ∂(ν.map Complex.ofReal:Measure ℂ))) := by
    rw [FiniteMeasure.toMeasure_map,
      integral_map_of_stronglyMeasurable Complex.continuous_ofReal.measurable
        f.continuous.stronglyMeasurable]
    apply hg.congr
    intro i
    rw [FiniteMeasure.toMeasure_map,integral_map_of_stronglyMeasurable
      Complex.continuous_re.measurable g.continuous.stronglyMeasurable]
    rfl
  simpa only [sub_add_cancel,zero_add] using (h.integral hr hm f).add hh

#print axioms XXZ.StringsIX.GridIX.NearAxis.control
#print axioms XXZ.StringsIX.GridIX.NearAxis.integral
#print axioms XXZ.StringsIX.GridIX.NearAxis.weak
end XXZ.StringsIX.GridIX
end
