import StringsIX.SelectLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Local estimates for the three scalar factors. A simple zero gives
a linear lower bound in the distance to that zero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open Complex Metric

def SimpleZeros (f : ℂ → ℂ) : Prop :=
  ∀ a, f a = 0 → ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt f d a

theorem plane_simple : SimpleZeros plane := by
  intro a _
  exact ⟨1/2,by norm_num,(hasDerivAt_id' a).div_const 2⟩

theorem hyperbolic_simple : SimpleZeros hyperbolic := by
  intro a ha
  have hn : cosh (a/2) ≠ 0 := by
    intro h
    have hh := cosh_sq (a/2)
    unfold hyperbolic at ha
    simp [h,ha] at hh
  exact ⟨_,mul_ne_zero hn (show (1:ℂ)/2 ≠ 0 by norm_num),((hasDerivAt_id' a).div_const 2).csinh⟩

theorem circular_simple : SimpleZeros circular := by
  intro a ha
  have hn : cos (a/2) ≠ 0 := by
    intro h
    have hh := cos_sq' (a/2)
    unfold circular at ha
    simp [h,ha] at hh
  exact ⟨_,mul_ne_zero hn (show (1:ℂ)/2 ≠ 0 by norm_num),((hasDerivAt_id' a).div_const 2).csin⟩

variable {f : ℂ → ℂ}

theorem punctured_bound {g : ℂ → ℝ} {a : ℂ} (h : ContinuousAt g a) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖g z‖ ≤ C * ‖z-a‖⁻¹ := by
  refine ⟨1,?_⟩
  have hv : ContinuousAt (fun z => ‖g z‖ * ‖z-a‖) a :=
    h.norm.mul (continuousAt_id.sub continuousAt_const).norm
  have hl : ∀ᶠ z in 𝓝 a, ‖g z‖ * ‖z-a‖ < 1 :=
    hv.eventually (gt_mem_nhds (by simp))
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
  exact hz.le

theorem SimpleZeros.inverse_bound (h : SimpleZeros f) {a : ℂ} (ha : f a = 0) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖f z‖⁻¹ ≤ C * ‖z-a‖⁻¹ := by
  obtain ⟨d,hd,hf⟩ := h a ha
  have hd' := norm_pos_iff.mpr hd
  refine ⟨(‖d‖/2)⁻¹,?_⟩
  filter_upwards [hf.tendsto_slope.norm.eventually_const_lt (half_lt_self hd'),
    self_mem_nhdsWithin] with z hz hn
  rw [slope_def_field,ha,sub_zero,norm_div] at hz
  have hza : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  rw [← mul_inv]
  simpa only [one_div] using (one_div_le_one_div_of_le (mul_pos (half_pos hd') hza)
    ((lt_div_iff₀ hza).mp hz).le)

theorem SimpleZeros.log_bound (h : SimpleZeros f) (hf : Continuous f) (a : ℂ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖Real.log ‖f z‖‖ ≤ C * ‖z-a‖⁻¹ := by
  by_cases ha : f a = 0
  · obtain ⟨C,hC⟩ := h.inverse_bound ha
    refine ⟨C,?_⟩
    have ht : ∀ᶠ z in 𝓝 a, ‖f z‖ < 1 := hf.norm.continuousAt.eventually (gt_mem_nhds (by simp [ha]))
    filter_upwards [hC,ht.filter_mono nhdsWithin_le_nhds] with z hz he
    rw [Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos (norm_nonneg _) he.le)]
    exact (neg_le.mp (Real.neg_inv_le_log (norm_nonneg _))).trans hz
  exact punctured_bound (hf.norm.continuousAt.log (norm_ne_zero_iff.mpr ha))

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.plane_simple
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.hyperbolic_simple
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.circular_simple
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.SimpleZeros.inverse_bound
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.SimpleZeros.log_bound
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
