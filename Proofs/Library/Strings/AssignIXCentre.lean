import StringsIX.AssignIXBins
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Approximation of a limiting centre measure by its exact midpoint
quadrature. Tests need only be bounded continuous on the real line. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set LineMeasures.Cylinder
open scoped Classical Topology BoundedContinuousFunction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ

variable {D : Set ℝ} {η : ℝ}
def quant (η : ℝ) (x : Base) := middle η ⌊x.val/η⌋

theorem quant_meas (η : ℝ) : Measurable (quant η) := by
  have hi : Measurable (fun x : Base => ⌊x.val/η⌋) := by fun_prop
  exact (measurable_of_countable (middle η)).comp hi

theorem quant_error (he : 0 < η) (x : Base) :
    dist (quant η x) x.val ≤ η := by
  have h₁ := (le_div_iff₀ he).mp (Int.floor_le (x.val/η))
  have h₂ := (div_lt_iff₀ he).mp (Int.lt_floor_add_one (x.val/η))
  rw [Real.dist_eq]
  unfold quant middle
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem quant_limit {e : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (ht : Tendsto e atTop (𝓝 0)) (x : Base) :
    Tendsto (fun n => quant (e n) x) atTop (𝓝 x.val) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun n => quant_error (he n) x)

theorem quant_avg (m : Measure Base) [IsFiniteMeasure m] (D : Set ℝ)
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (ht : Tendsto e atTop (𝓝 0)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x in (Subtype.val ⁻¹' D : Set Base), f (quant (e n) x) ∂m)
      atTop (𝓝 (∫ x in (Subtype.val ⁻¹' D : Set Base), f x.val ∂m)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun n => (f.continuous.measurable.comp (quant_meas _)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun x => f.norm_coe_le_norm _
  exact Eventually.of_forall fun x => (f.continuous.tendsto x.val).comp (quant_limit he ht x)

#print axioms quant_meas
#print axioms quant_error
#print axioms quant_limit
#print axioms quant_avg
end XXZ.StringsIX.Assign
end
