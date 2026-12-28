import StringsIX.SelectZeros
import StringsIX.SelectSingular

/-! The same planar estimate controls real parts of logarithmic
derivatives, including both coordinate directions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open Complex Metric
open scoped ENNReal
variable {p : ℝ≥0∞}

variable {f g : ℂ → ℂ}

theorem SimpleZeros.ratio_bound (h : SimpleZeros f) (hf : Continuous f)
    (hg : Continuous g) (a : ℂ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖(g z / f z).re‖ ≤ C * ‖z-a‖⁻¹ := by
  by_cases ha : f a = 0
  · obtain ⟨C,hC⟩ := h.inverse_bound ha
    have ht : ∀ᶠ z in 𝓝 a, ‖g z‖ < ‖g a‖+1 :=
      hg.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨(‖g a‖+1)*C,?_⟩
    filter_upwards [hC,ht.filter_mono nhdsWithin_le_nhds] with z hz he
    rw [Real.norm_eq_abs]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_div,div_eq_mul_inv,mul_assoc]
    exact mul_le_mul he.le hz (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  have hc : ContinuousAt (fun z => (g z / f z).re) a :=
    Complex.continuous_re.continuousAt.comp (hg.continuousAt.div hf.continuousAt ha)
  exact punctured_bound hc

theorem SimpleZeros.ratio_mem (h : SimpleZeros f) (hf : Continuous f) (hg : Continuous g)
    (hp : 0 < p) (hq : p < 2) (R : ℝ) :
    MemLp (fun z => (g z / f z).re) p (window R) :=
  local_of_bound hp hq (Complex.measurable_re.comp (hg.measurable.div hf.measurable))
    (h.ratio_bound hf hg) R

theorem exponential_simple {P : ℂ → ℂ} {e : ℂ} (he : e ≠ 0) (h : ∀ w, P w = w*e) :
    SimpleZeros (fun z => exp (P z)-1) := by
  intro z _
  simp_rw [h]
  exact ⟨_,mul_ne_zero (exp_ne_zero (z*e)) (mul_ne_zero one_ne_zero he),
    (((hasDerivAt_id' z).mul_const e).cexp.sub_const 1)⟩

theorem identity_simple : SimpleZeros id :=
  fun z _ => ⟨1,one_ne_zero,hasDerivAt_id' z⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.SimpleZeros.ratio_mem
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.exponential_simple
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.identity_simple
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
