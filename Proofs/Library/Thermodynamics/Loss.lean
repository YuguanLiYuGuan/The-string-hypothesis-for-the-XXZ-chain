import XXZ.PhaseFourSupport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Step 70, potential §1. One real interval loses at most 2r per
zero under the lower truncation. The real part may lie on the interval. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace XXZ.Step70

def gap (x : ℝ) (z : ℂ) := ‖2*(x:ℂ)-2*z‖
def loss (r x : ℝ) (z : ℂ) := log (max r (gap x z)) - kernel x z

theorem gap_re (x : ℝ) (z : ℂ) : |x-z.re| ≤ gap x z := by
  unfold gap
  rw [←mul_sub,norm_mul,Complex.norm_ofNat]
  have h := Complex.abs_re_le_norm ((x:ℂ)-z)
  rw [Complex.sub_re,Complex.ofReal_re] at h
  linarith [norm_nonneg ((x:ℂ)-z)]

theorem gap_pos {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : 0 < gap x z := by
  rw [gap,← mul_sub,norm_pos_iff]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun he => hz (by rw [←he];simp))

theorem loss_nonneg {z : ℂ} (hz : z.im ≠ 0) (x r : ℝ) : 0 ≤ loss r x z :=
  sub_nonneg.mpr (Real.log_le_log (gap_pos hz x) (le_max_right _ _))

theorem loss_cont {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) :
    Continuous (fun x => loss r x z) := by
  have hg : Continuous (fun x => gap x z) := by unfold gap; fun_prop
  exact ((continuous_const.max hg).log (fun x => (lt_max_of_lt_right (gap_pos hz x)).ne')).sub
    (hg.log fun x => (gap_pos hz x).ne')

theorem loss_integral {z : ℂ} (hz : z.im ≠ 0) {r : ℝ} (hr : 0 < r)
    {a b : ℝ} (_hab : a ≤ b) : (∫ x in Ioc a b, loss r x z) ≤ 2*r := by
  let A := Ioc (z.re-r) (z.re+r)
  let f := fun x : ℝ => loss r x z
  have hd : z.re-r ≤ z.re+r := by linarith
  have hf : IntegrableOn f A := ((loss_cont hz r).intervalIntegrable _ _).1
  have he : A.indicator f = f := by
    ext x
    by_cases hx : x ∈ A
    · exact Set.indicator_of_mem hx f
    rw [Set.indicator_of_notMem hx,eq_comm]
    have hlt : r ≤ |x-z.re| := by
      contrapose! hx
      exact ⟨by linarith [(abs_lt.mp hx).1],by linarith [(abs_lt.mp hx).2]⟩
    exact sub_eq_zero.mpr (congrArg log (max_eq_right (hlt.trans (gap_re x z))))
  change (∫ x in Ioc a b, f x) ≤ _
  refine le_trans (b := ∫ x in A, f x) ?_ ?_
  · rw [←integral_indicator (show MeasurableSet A from measurableSet_Ioc),he]
    have hfi : Integrable f := by
      have aux := (integrable_indicator_iff (show MeasurableSet A from measurableSet_Ioc)).mpr hf
      rwa [he] at aux
    exact setIntegral_le_integral hfi (ae_of_all _ fun x => loss_nonneg hz x r)
  · rw [← intervalIntegral.integral_of_le hd]
    have hg : IntervalIntegrable (fun x => log (x-z.re)) volume (z.re-r) (z.re+r) := by
      simpa only [sub_add_cancel] using
        (intervalIntegral.intervalIntegrable_log' (a:=z.re-r-z.re) (b:=z.re+r-z.re)).comp_sub_right z.re
    have hh : IntervalIntegrable (fun x => log r - log (x-z.re)) volume
        (z.re-r) (z.re+r) := intervalIntegrable_const.sub hg
    refine (intervalIntegral.integral_mono_ae_restrict hd
      ((loss_cont hz r).intervalIntegrable _ _) hh ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ z.re from by simp [ae_iff])] with x hx hx'
      change log (max r (gap x z)) - log (gap x z) ≤ log r - log (x-z.re)
      have ha : |x-z.re| ≤ r := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
      rw [← log_abs (x-z.re)]
      have he' := abs_pos.mpr (sub_ne_zero.mpr hx')
      rcases le_total r (gap x z) with h|h
      · rw [max_eq_right h,sub_self]
        exact sub_nonneg.mpr (log_le_log he' ha)
      · rw [max_eq_left h]
        exact sub_le_sub_left (log_le_log he' (gap_re x z)) _
    · rw [intervalIntegral.integral_sub intervalIntegrable_const hg,
        intervalIntegral.integral_const,smul_eq_mul,
        intervalIntegral.integral_comp_sub_right, integral_log,
        show z.re+r-z.re = r by ring,show z.re-r-z.re = -r by ring,log_neg_eq_log]
      exact le_of_eq (by ring)

end XXZ.Step70

