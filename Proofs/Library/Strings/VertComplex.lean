import StringsIX.OpSegCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Compatibility of the cylinder coordinates with planar a.e. limits. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open MeasureTheory MeasureTheory.Measure
set_option maxHeartbeats 600000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

theorem complex_measure {μ : Measure ℝ} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (η : Measure (AddCircle (2*Real.pi))) [η.IsAddHaarMeasure] [IsProbabilityMeasure η] :
    QuasiMeasurePreserving (fun p : Point => 2 * spectral p) (μ.prod η) volume := by
  let d := 2*Real.pi
  let a := -Real.pi
  have hc : QuasiMeasurePreserving id η volume :=
    ⟨measurable_id.aemeasurable, by rw [map_id]; exact absolutelyContinuous_isAddHaarMeasure η _⟩
  have he := (AddCircle.measurePreserving_equivIoc (2*Real.pi) (a:=a)).quasiMeasurePreserving.comp hc
  have hi : QuasiMeasurePreserving (fun x : Set.Ioc a (a+d) => x.1)
      (Measure.comap Subtype.val volume) volume := by
    refine ⟨measurable_subtype_coe.aemeasurable, ?_⟩
    rw [map_comap_subtype_coe measurableSet_Ioc]
    exact restrict_le_self.absolutelyContinuous
  have hr : QuasiMeasurePreserving id μ volume :=
    ⟨measurable_id.aemeasurable, by rw [map_id]; exact hac⟩
  have H := Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp
    (hr.prodMap (hi.comp he))
  have heq : (fun p : Point => 2 * spectral p) =
      Complex.measurableEquivRealProd.symm ∘ Prod.map id (Subtype.val ∘
        (AddCircle.equivIoc (2*Real.pi) a ∘ id)) := by
    funext p
    simp only [spectral,Function.comp_apply,Prod.map_apply,id_eq,
      Complex.measurableEquivRealProd_symm_apply]
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0)]
    apply Complex.ext <;> simp <;> rfl
  rw [heq]
  exact H

#print axioms complex_measure
end XXZ.StringsIX.Segment.Plane
end
