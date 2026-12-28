import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import StringsIX.SelectTranslated
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! An inverse-distance bound suffices for local Lᵖ membership in
the plane when p < 2. The bound can be chosen separately near each
point and is only required on a punctured neighborhood. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open Complex Metric
open scoped ENNReal
variable {p : ℝ≥0∞}

theorem inverse_mem (hp : 0 < p) (hq : p < 2) (R : ℝ) :
    MemLp (fun z : ℂ => ‖z‖⁻¹) p (window R) := by
  have htop : p ≠ ∞ := (hq.trans (by simp)).ne
  have hreal : p.toReal < Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex]
    simpa using (ENNReal.toReal_lt_toReal htop (by simp)).mpr hq
  have hm : Measurable (fun z : ℂ => ‖z‖⁻¹) := by fun_prop
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable hp.ne' htop).mp
  apply LocallyIntegrable.integrableOn_isCompact _ (isCompact_closedBall (0:ℂ) R)
  refine locallyIntegrable_of_norm_le_rpow (by simp [Complex.finrank_real_complex])
    (C := 1) hreal ?_ (by fun_prop)
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),Real.norm_of_nonneg
    (inv_nonneg.mpr (norm_nonneg _)),Real.inv_rpow (norm_nonneg _),one_mul,Real.rpow_neg (norm_nonneg _)]

theorem local_of_bound (hp : 0 < p) (hq : p < 2) {f : ℂ → ℝ} (hm : Measurable f)
    (hb : ∀ a : ℂ, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖f z‖ ≤ C * ‖z-a‖⁻¹) (R : ℝ) :
    MemLp f p (window R) := by
  have htop : p ≠ ∞ := (hq.trans (by simp)).ne
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable hp.ne' htop).mp
  apply LocallyIntegrable.integrableOn_isCompact _ (isCompact_closedBall (0:ℂ) R)
  intro a
  obtain ⟨C,hC⟩ := hb a
  have hball : closedBall (0:ℂ) (‖a‖+1) ∈ 𝓝 a :=
    closedBall_mem_nhds_of_mem (by simp)
  obtain ⟨s,hs,ho,ha⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hball (eventually_nhdsWithin_iff.mp hC))
  have hi := (mem_shift (inverse_mem hp hq) (‖a‖+1) a).const_mul C
  have hg := hi.mono_measure (Measure.restrict_mono_set (μ := volume)
    (show s ⊆ closedBall (0:ℂ) (‖a‖+1) from fun _ hx => (hs hx).1))
  have hf : MemLp f p (volume.restrict s) := by
    refine hg.mono' hm.aestronglyMeasurable ?_
    have hn : ∀ᵐ z : ℂ ∂volume, z ≠ a := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton a
    filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae hn] with z hz hne
    exact (hs hz).2 hne
  exact ⟨s,ho.mem_nhds ha,hf.integrable_norm_rpow hp.ne' htop⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.inverse_mem
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.local_of_bound
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
