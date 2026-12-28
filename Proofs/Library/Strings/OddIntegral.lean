import StringsIX.OddRatio
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A parameter integral over a noncompact rapidity line, controlled
on compact sets in the product with the compactified auxiliary variable. -/
noncomputable section
namespace XXZ.StringsIX.Odd
open MeasureTheory Complex Set Filter Metric
open scoped Topology
variable {z : ℂ} {w t : ℝ → ℝ} {F F' : ℂ → ℝ → ℂ}
set_option maxHeartbeats 1100000

def window := Icc (-1:ℝ) 1

theorem bounded_continuous (hw : Integrable w) (ht : Continuous t) (ht' : ∀ y, t y ∈ window)
    (hf : ContinuousOn (F z) window) :
    Integrable (fun y => (w y : ℂ) * F z (t y)) := by
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hh := hf.comp_continuous ht ht'
  exact hw.ofReal.mul_bdd hh.aestronglyMeasurable (.of_forall fun x => hc _ (ht' x))

def integralAt (F : ℂ → ℝ → ℂ) (w t : ℝ → ℝ) (z : ℂ) := ∫ y : ℝ, (w y : ℂ) * F z (t y)

theorem differentiate (hw : Integrable w) (ht : Continuous t) (ht' : ∀ y, t y ∈ window)
    (hz : z ∈ strip)
    (hF : ∀ x ∈ strip, ContinuousOn (F x) window)
    (hG : ContinuousOn (fun a : ℂ × ℝ => F' a.1 a.2) (strip ×ˢ window))
    (hd : ∀ x ∈ strip, ∀ u ∈ window, HasDerivAt (fun b => F b u) (F' x u) x) :
    HasDerivAt (integralAt F w t) (integralAt F' w t z) z := by
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (strip_open.mem_nhds hz)
  have hb := hG.mono (prod_mono hδ' (Subset.refl _))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z δ).prod isCompact_Icc).exists_bound_of_continuousOn hb
  have hx : ContinuousOn (F' z) window :=
    hG.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨hz,h⟩)
  have hm := bounded_continuous hw ht ht' hx
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x y => (w y:ℂ)*F x (t y)) (F':=fun x y => (w y:ℂ)*F' x (t y))
    (closedBall_mem_nhds z hδ) ?_ (bounded_continuous hw ht ht' (hF z hz))
    hm.aestronglyMeasurable ?_ (hw.norm.mul_const C) ?_).2
  · filter_upwards [strip_open.mem_nhds hz] with x hx'
    exact (bounded_continuous hw ht ht' (hF x hx')).aestronglyMeasurable
  · refine .of_forall fun a x hx' => ?_
    rw [norm_mul,norm_real]
    exact mul_le_mul_of_nonneg_left (hC (x,t a) ⟨hx',ht' a⟩) (norm_nonneg _)
  · exact .of_forall fun a x hx' => (hd x (hδ' hx') _ (ht' a)).const_mul _

#print axioms differentiate
end XXZ.StringsIX.Odd
end
