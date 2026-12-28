import StringsIX.JoinWeak
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Testing with compactly supported smooth functions determines a finite
measure on the plane. On the one-point compactification a separate total
mass condition recovers the measure of the point at infinity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open MeasureTheory Set Filter Complex Metric
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 380000

variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem smooth_ext
    (he : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ z, ψ z ∂μ) = ∫ z, ψ z ∂ν) : μ = ν := by
  let m := μ + ν
  have hμ : μ ≪ m := Measure.AbsolutelyContinuous.rfl.add_right _
  have hν : ν ≪ m := Measure.AbsolutelyContinuous.rfl.add_right' _
  let f := fun z => (μ.rnDeriv m z).toReal
  let g := fun z => (ν.rnDeriv m z).toReal
  have hf : Integrable f m := by
    simpa [f,IntegrableOn] using
      (Measure.integrableOn_toReal_rnDeriv (ν:=m) (measure_ne_top μ Set.univ))
  have hg : Integrable g m := by
    simpa [g,IntegrableOn] using
      (Measure.integrableOn_toReal_rnDeriv (ν:=m) (measure_ne_top ν Set.univ))
  have ha : f =ᵐ[m] g := by
    apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
    intro ψ hψ hc
    simp_rw [smul_eq_mul,mul_comm (ψ _),f,g]
    rw [integral_toReal_rnDeriv_mul hμ,integral_toReal_rnDeriv_mul hν]
    exact he ψ hψ hc
  ext1 s hs'
  have hs : μ.real s = ν.real s := by
    rw [← Measure.setIntegral_toReal_rnDeriv hμ,← Measure.setIntegral_toReal_rnDeriv hν]
    exact integral_congr_ae (ha.filter_mono ae_restrict_le)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp hs

def finitePart (ρ : FiniteMeasure (OnePoint ℂ)) : Measure ℂ :=
  (ρ : Measure (OnePoint ℂ)).comap ((↑) : ℂ → OnePoint ℂ)

instance finitePart_finite (ρ : FiniteMeasure (OnePoint ℂ)) : IsFiniteMeasure (finitePart ρ) := by
  unfold finitePart
  infer_instance

def extension (ψ : ℂ → ℝ) (z : OnePoint ℂ) := z.elim 0 ψ

theorem coordinate_embedding : MeasurableEmbedding ((↑) : ℂ → OnePoint ℂ) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding

theorem extension_integral (ρ : FiniteMeasure (OnePoint ℂ)) (ψ : ℂ → ℝ) :
    (∫ z, extension ψ z ∂(ρ : Measure (OnePoint ℂ))) = ∫ x, ψ x ∂finitePart ρ := by
  let j : ℂ → OnePoint ℂ := (↑)
  have he : MeasurableEmbedding j := coordinate_embedding
  calc
    _ = ∫ z in range j, extension ψ z ∂(ρ : Measure (OnePoint ℂ)) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [OnePoint.notMem_range_coe_iff.mp hz]
      rfl
    _ = _ := by
      rw [← he.map_comap,he.integral_map]
      rfl

variable {ρ κ : FiniteMeasure (OnePoint ℂ)}

theorem off_infinity (he : finitePart ρ = finitePart κ)
    {s : Set (OnePoint ℂ)} (hs : OnePoint.infty ∉ s) :
    (ρ : Measure (OnePoint ℂ)) s = (κ : Measure (OnePoint ℂ)) s := by
  let j : ℂ → OnePoint ℂ := (↑)
  have hh : MeasurableEmbedding j := coordinate_embedding
  have hsub : s ⊆ range j := by
    intro x hx
    by_contra hc
    exact hs ((OnePoint.notMem_range_coe_iff.mp hc) ▸ hx)
  have h := congrArg (fun m : Measure ℂ => m (j ⁻¹' s)) he
  change (ρ : Measure (OnePoint ℂ)).comap j (j ⁻¹' s) =
    (κ : Measure (OnePoint ℂ)).comap j (j ⁻¹' s) at h
  rwa [hh.comap_apply,hh.comap_apply,image_preimage_eq_inter_range,
    inter_eq_self_of_subset_left hsub] at h

theorem sphere_ext (he : finitePart ρ = finitePart κ)
    (hm : (ρ : Measure (OnePoint ℂ)).real univ = (κ : Measure (OnePoint ℂ)).real univ) :
    ρ = κ := by
  have ht : (ρ : Measure (OnePoint ℂ)) univ = (κ : Measure (OnePoint ℂ)) univ :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hm
  apply FiniteMeasure.toMeasure_injective
  ext1 s hs
  by_cases hi : OnePoint.infty ∈ s
  · have hh := off_infinity he (s:=sᶜ) (not_not.mpr hi)
    rw [← compl_compl s,measure_compl hs.compl (measure_ne_top _ _),
      measure_compl hs.compl (measure_ne_top _ _),ht,hh]
  exact off_infinity he hi

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.smooth_ext
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.coordinate_embedding
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.extension_integral
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.off_infinity
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.sphere_ext
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
end
