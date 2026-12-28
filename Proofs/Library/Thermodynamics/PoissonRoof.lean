import XXZ.PhaseFourPoissonKernel
import XXZ.PhaseFourCosDistance

/-! Integrate a single real majorant exactly. In particular the pole of
the change of variables costs a logarithm, not a fractional power. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Interval Topology
namespace XXZ.Step70.Poisson

def L (y u : ℝ) := log (u+π*y) - log u
def roof (y t : ℝ) := L y |t-π|

theorem arc_distance {t : ℝ} (ht : t ∈ Ioo 0 (2*π)) :
    2 * |t-π| ≤ π * ‖1+e t‖ := by
  have hh := abs_le.mpr (show -π ≤ t-π ∧ t-π ≤ π by constructor <;> linarith [ht.1,ht.2])
  have hs := mul_le_sin (show 0 ≤ |t-π|/2 by positivity) (by linarith)
  have hi : cos (t-π) = 1 - 2*sin (|t-π|/2)^2 := by
    rw [← cos_two_mul_eq_one_sub,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_abs]
  have he : circleMap 0 1 π = -1 := by simp [circleMap_zero,Complex.exp_pi_mul_I]
  have hn := norm_circleMap_sub_circleMap_sq 0 1 1 t π
  rw [he,sub_neg_eq_add,add_comm (circleMap ..),hi] at hn
  change ‖1+circleMap 0 1 t‖ ^ 2 = _ at hn
  have hw : 2*sin (|t-π|/2) ≤ ‖1+circleMap 0 1 t‖ :=
    le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
  have hh' : |t-π| ≤ π*sin (|t-π|/2) := by
    convert mul_le_mul_of_nonneg_left hs pi_pos.le using 1
    field_simp
  unfold e
  nlinarith [mul_le_mul_of_nonneg_left hw pi_pos.le]

theorem shift_control {y t : ℝ} (hy : 0 < y) (ht : t ∈ Ioo 0 (2*π)) (hn : t ≠ π) :
    log (1+|y*shift t|) ≤ roof y t := by
  have hu := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hπ := pi_pos
  have hi := arc_distance ht
  have he : 0 < ‖1+e t‖ := pos_of_mul_pos_right (by linarith : 0 < π*‖1+e t‖) hπ.le
  have hq : |shift t| * ‖1+e t‖ ≤ 2 := by
    apply (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) he.le).trans
    rw [norm_div,norm_mul,Complex.norm_I,one_mul,div_mul_cancel₀ _ he.ne']
    simpa [norm_e,one_add_one_eq_two] using norm_sub_le (1:ℂ) (e t)
  have ht' : |shift t| * |t-π| ≤ π := by
    nlinarith [mul_le_mul_of_nonneg_left hi (abs_nonneg (shift t)), mul_le_mul_of_nonneg_left hq hπ.le]
  rw [roof,L,←log_div (by positivity) hu.ne']
  apply log_le_log (by positivity)
  rw [le_div_iff₀ hu,abs_mul,abs_of_pos hy]
  nlinarith [mul_le_mul_of_nonneg_left ht' hy.le]

theorem roof_integrable {y : ℝ} (hy : 0 < y) :
    Integrable (roof y) arc ∧ mean (roof y) = (1+y)*log (1+y) - y*log y := by
  have hL : IntervalIntegrable (L y) volume 0 π := by
    apply IntervalIntegrable.sub _ intervalIntegral.intervalIntegrable_log'
    simpa using (intervalIntegral.intervalIntegrable_log' (a:=0+π*y) (b:=π+π*y)).comp_add_right (π*y)
  have he₁ : EqOn (roof y) (fun t => L y (π-t)) [[0,π]] := by
    rw [uIcc_of_le pi_pos.le]
    intro x hx
    rw [roof,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.2)]
  have he₂ : EqOn (roof y) (fun t => L y (t-π)) [[π,2*π]] := by
    rw [uIcc_of_le (by linarith [pi_pos] : π ≤ 2*π)]
    intro x hx
    rw [roof,abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have h₁ : IntervalIntegrable (roof y) volume 0 π := by
    have h : IntervalIntegrable (fun t => L y (π-t)) volume 0 π := by
      simpa using (hL.comp_sub_left π).symm
    exact h.congr (he₁.symm.mono uIoc_subset_uIcc)
  have h₂ : IntervalIntegrable (roof y) volume π (2*π) := by
    have h : IntervalIntegrable (fun t => L y (t-π)) volume π (2*π) := by
      simpa [two_mul] using (hL.comp_sub_right π)
    exact h.congr (he₂.symm.mono uIoc_subset_uIcc)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le two_pi_pos.le).mp (h₁.trans h₂),?_⟩
  have hv : (∫ u in (0:ℝ)..π, L y u) = π*((1+y)*log (1+y)-y*log y) := by
    have hg : IntervalIntegrable (fun t => log (t+π*y)) volume 0 π := by
      simpa using (intervalIntegral.intervalIntegrable_log' (a:=0+π*y) (b:=π+π*y)).comp_add_right (π*y)
    rw [show L y = (fun t => log (t+π*y)-log t) by rfl,
      intervalIntegral.integral_sub hg intervalIntegral.intervalIntegrable_log',
      intervalIntegral.integral_comp_add_right,integral_log,integral_log,zero_add]
    rw [show π+π*y = π*(1+y) by ring,log_mul pi_pos.ne' (by positivity),log_mul pi_pos.ne' hy.ne']
    ring
  rw [mean,show (∫ t, roof y t ∂arc) = (∫ t in 0..2*π, roof y t) by
      rw [intervalIntegral.integral_of_le two_pi_pos.le, integral_Ioc_eq_integral_Ioo],
    ←intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    intervalIntegral.integral_congr he₁,intervalIntegral.integral_congr he₂,
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_sub_right,
    sub_self,sub_zero,show 2*π-π = π by ring,hv]
  field_simp
  ring

end XXZ.Step70.Poisson

