import XXZ.PhaseFourLpLog
import XXZ.PhaseFourCosDistance

noncomputable section
open Set MeasureTheory Real Filter
open scoped ENNReal Topology
namespace XXZ.Step70
open Arithmetic

def Kp (p : ℝ≥0∞) := ENNReal.ofReal (log (2*(1+coarseRadius))) +
  ‖(2:ℝ)‖ₑ * eLpNorm log p bothSides

theorem Kp_ne {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) : Kp p ≠ ∞ := by
  have h : eLpNorm log p bothSides < ∞ := log_memLp (one_pos.trans_le hp).ne' ht
  unfold Kp
  finiteness

theorem log_bound {z : ℂ} (hz : ‖z‖ ≤ coarseRadius) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (h : a ≠ angleOf z.re) :
    ‖kernel (point a) z‖ ≤ log (2 * (1+coarseRadius)) + 2 * ‖log (a-angleOf z.re)‖ := by
  have hl : (a-angleOf z.re)^2 ≤ gap (point a) z := by
    linarith [gap_lower z (Ioo_subset_Icc_self ha),sq_nonneg (a-angleOf z.re)]
  have hp : 0 < (a-angleOf z.re)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have hu : gap (point a) z ≤ 2 * (1+coarseRadius) := by
    rw [gap,←mul_sub,norm_mul,Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (norm_sub_le ..).trans (add_le_add ?_ hz)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_cos_le_one _
  have hl' := log_le_log hp hl
  rw [log_pow,Nat.cast_ofNat] at hl'
  change ‖log (gap (point a) z)‖ ≤ _
  rw [Real.norm_eq_abs,abs_le]
  have hpos := log_nonneg (show 1 ≤ 2*(1+coarseRadius) by linarith [norm_nonneg z])
  have hn := norm_nonneg (log (a-angleOf z.re))
  constructor
  · linarith [neg_le_abs (log (a-angleOf z.re)), Real.norm_eq_abs (log (a-angleOf z.re))]
  · linarith [log_le_log (hp.trans_le hl) hu]

theorem eLp_kernel {z : ℂ} (hz : ‖z‖ ≤ coarseRadius) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun a => kernel (point a) z) p angles ≤ Kp p := by
  let b := angleOf z.re
  let F := fun _ : ℝ => log (2*(1+coarseRadius))
  let f := fun a => log (a-b)
  have hm : AEStronglyMeasurable (fun a => kernel (point a) z) angles := by
    apply Measurable.aestronglyMeasurable
    unfold kernel point
    fun_prop
  have hall : eLpNorm (fun a => kernel (point a) z) p angles ≤
      eLpNorm (F + (2:ℝ) • (fun a => ‖f a‖)) p angles := by
    apply eLpNorm_mono_ae hm
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae
      (show ∀ᵐ a ∂(volume:Measure ℝ), a ≠ b from Measure.ae_ne _ _)] with a ha he
    exact (log_bound hz ha he).trans (le_abs_self _ |>.trans_eq (Real.norm_eq_abs _).symm)
  refine hall.trans ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_))
  · have hpos := log_nonneg (show 1 ≤ 2*(1+coarseRadius) by linarith [norm_nonneg z])
    have he := eLpNorm_le_of_ae_bound (p:=p)
      (show AEStronglyMeasurable F angles from aestronglyMeasurable_const)
      (ae_of_all _ fun _ => (Real.norm_of_nonneg hpos).le)
    simpa [angles,Measure.restrict_apply_univ] using he
  · rw [eLpNorm_const_smul,eLpNorm_norm f ((show Measurable f by unfold f; fun_prop).aestronglyMeasurable)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (shift_log p
      (show b ∈ Icc (0:ℝ) 1 from ⟨div_nonneg (arccos_nonneg _) pi_pos.le,
        (div_le_one pi_pos).mpr (arccos_le_pi _)⟩))

end XXZ.Step70

