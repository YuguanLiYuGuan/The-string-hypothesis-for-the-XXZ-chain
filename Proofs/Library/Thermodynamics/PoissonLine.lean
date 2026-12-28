import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-! Step 70 potential §4. Use the same circle for every root. The Möbius
map has its pole at θ = π. We do not assign that single parameter any mass. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace XXZ.Step70.Poisson

abbrev arc : Measure ℝ := volume.restrict (Ioo (0:ℝ) (2*π))
def e (t : ℝ) := circleMap 0 1 t
def mean (f : ℝ → ℝ) := (2*π)⁻¹ * ∫ t, f t ∂arc

theorem mean_const (C : ℝ) : mean (fun _ => C) = C := by
  simp only [mean,integral_const,Measure.real,arc,Measure.restrict_apply_univ,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal two_pi_pos.le,smul_eq_mul]
  exact inv_mul_cancel_left₀ two_pi_pos.ne' _

theorem mean_add {f g : ℝ → ℝ} (hf : Integrable f arc) (hg : Integrable g arc) :
    mean (fun t => f t+g t) = mean f+mean g := by
  simp only [mean,integral_add hf hg,mul_add]

theorem mean_sub {f g : ℝ → ℝ} (hf : Integrable f arc) (hg : Integrable g arc) :
    mean (fun t => f t-g t) = mean f-mean g := by
  simp only [mean,integral_sub hf hg,mul_sub]

theorem mean_le {f g : ℝ → ℝ} (hf : Integrable f arc) (hg : Integrable g arc)
    (h : f ≤ᵐ[arc] g) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h) (by positivity)

theorem mean_smul (c : ℝ) (f : ℝ → ℝ) :
    mean (fun t => c * f t) = c * mean f := by
  rw [mean,integral_const_mul,mean,mul_left_comm]

theorem e_ae (z : ℂ) : ∀ᵐ t ∂arc, e t ≠ z := by
  by_cases h : ∃ t ∈ Ioo 0 (2*π), e t = z
  · obtain ⟨a,ha,rfl⟩ := h
    filter_upwards [ae_restrict_mem measurableSet_Ioo,Measure.ae_ne arc a] with t ht hne
    have hi : InjOn e (Ico 0 (2*π)) :=
      injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)
    exact fun he => hne (hi ⟨ht.1.le,ht.2⟩ ⟨ha.1.le,ha.2⟩ he)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact fun he => h ⟨t,ht,he⟩

theorem chord (z : ℂ) :
    Integrable (fun t => log ‖e t-z‖) arc ∧
    mean (fun t => log ‖e t-z‖) = posLog ‖z‖ := by
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le two_pi_pos.le).mp
      (circleIntegrable_log_norm_sub_const (a:=z) (c:=0) 1)
  · have h := circleAverage_log_norm_sub_const_eq_posLog (a:=z)
    rw [circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,
      integral_Ioc_eq_integral_Ioo] at h
    exact h

theorem line (A B : ℂ) (h : A ≠ 0 ∨ B ≠ 0) :
    Integrable (fun t => log ‖A+B*e t‖) arc ∧
    mean (fun t => log ‖A+B*e t‖) = log (max ‖A‖ ‖B‖) := by
  clear h
  by_cases hb : B = 0
  · simpa [hb,max_eq_left (norm_nonneg A)] using
      And.intro (integrable_const (μ:=arc) (log ‖A‖)) (mean_const (log ‖A‖))
  let z := -A/B
  have he : (fun t => log ‖A+B*e t‖) =ᵐ[arc]
      (fun t => log ‖B‖ + log ‖e t-z‖) := by
    filter_upwards [e_ae z] with t ht
    rw [show A+B*e t = B*(e t-z) by unfold z; field_simp; ring,norm_mul,
      log_mul (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht))]
  obtain ⟨hi,hv⟩ := chord z
  refine ⟨((integrable_const _).add hi).congr he.symm,?_⟩
  rw [show mean (fun t => log ‖A+B*e t‖) =
      mean (fun t => log ‖B‖+log ‖e t-z‖) from congrArg ((2*π)⁻¹ * ·) (integral_congr_ae he),
    mean_add (integrable_const _) hi, mean_const, hv]
  have hp := norm_pos_iff.mpr hb
  rw [show ‖z‖ = ‖A‖/‖B‖ by unfold z;rw [norm_div,norm_neg]]
  rcases le_total ‖A‖ ‖B‖ with h'|h'
  · rw [max_eq_right h',(posLog_eq_zero_iff _).mpr (by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hp.le)];exact (div_le_one hp).mpr h'),add_zero]
  · rw [max_eq_left h',posLog_eq_log (by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hp.le)];exact (one_le_div hp).mpr h'),
      log_div (hp.trans_le h').ne' hp.ne']
    ring

end XXZ.Step70.Poisson

