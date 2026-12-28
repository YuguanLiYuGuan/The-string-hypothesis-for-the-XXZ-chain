import AFOEdgeClosed

/-! A primitive normalized at 0, avoiding a singularity at frequency 0. -/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ContDiff
namespace XXZ.AnnalsGibbs.TBA.Smooth.Edge
open Plane


variable {Φ : ℝ → ℂ} {b : ℝ}

def waveInt (κ : ℝ) (w : ℂ) : ℂ :=
  if κ = 0 then -w * I else (cexp (-(κ * w * I)) - 1) / κ

def prim (Φ : ℝ → ℂ) (w : ℂ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ κ : ℝ, Φ κ * waveInt κ w

theorem waveInt_deriv (κ : ℝ) (w : ℂ) :
    HasDerivAt (waveInt κ) (cexp (-(κ * w * I)) * (-I)) w := by
  unfold waveInt
  by_cases hk : κ = 0
  · subst κ
    simpa using (hasDerivAt_id w).neg.mul_const I
  · simp only [ite_eq_right hk]
    have h1 : HasDerivAt (fun w : ℂ => -(κ * w * I)) (-(κ * I)) w := by
      have h2 := (hasDerivAt_id w).const_mul (-(κ * I) : ℂ)
      rw [mul_one] at h2
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change -((κ:ℂ) * w * I) = -(κ * I) * w
      ring
    refine ((h1.cexp.sub_const 1).div_const (κ:ℂ)).congr_deriv ?_
    rw [div_eq_iff (ofReal_ne_zero.mpr hk)]
    ring

theorem waveInt_bound (κ : ℝ) {w : ℂ} (hw : |w.im| ≤ b) :
    ‖waveInt κ w‖ ≤ 2 * Real.cosh (b*κ) * ‖w‖ := by
  have hc : Convex ℝ {z : ℂ | |z.im| ≤ b} := by
    simp_rw [abs_le]
    exact (convex_halfSpace_im_ge (-b)).inter (convex_halfSpace_im_le b)
  have hz : (0 : ℂ) ∈ {z : ℂ | |z.im| ≤ b} := by
    simpa using (abs_nonneg _).trans hw
  have hd : ∀ z ∈ {z : ℂ | |z.im| ≤ b}, ‖cexp (-(κ * z * I)) * (-I)‖ ≤ 2 * Real.cosh (b*κ) := by
    intro z h
    rw [norm_mul, norm_neg, norm_I, mul_one, norm_wave]
    exact exp_le_cosh h
  have he := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (waveInt_deriv κ z).hasDerivWithinAt) hd hz (show w ∈ _ from hw)
  have he0 : waveInt κ 0 = 0 := by simp [waveInt]
  rwa [he0, sub_zero, sub_zero] at he

theorem prim_meas (h : Decay b Φ) (w : ℂ) : AEStronglyMeasurable (fun κ => Φ κ * waveInt κ w) volume := by
  apply h.1.mul
  exact (Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)).aestronglyMeasurable

theorem prim_dom (Φ : ℝ → ℂ) {w : ℂ} (hw : |w.im| ≤ b) (κ : ℝ) :
    ‖Φ κ * waveInt κ w‖ ≤ 2 * (Real.cosh (b * κ) * ‖Φ κ‖) * ‖w‖ := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (waveInt_bound κ hw) (norm_nonneg _)).trans_eq (by ring)

theorem prim_int (h : Decay b Φ) {w : ℂ} (hw : |w.im| ≤ b) :
    Integrable fun κ : ℝ => Φ κ * waveInt κ w :=
  ((h.2.const_mul 2).mul_const ‖w‖).mono' (prim_meas h w) (Eventually.of_forall (prim_dom Φ hw))

theorem prim_cont (h : Decay b Φ) : ContinuousOn (prim Φ) {z : ℂ | |z.im| ≤ b} := by
  unfold prim
  apply continuousOn_const.mul
  intro w hw
  let s := {z : ℂ | |z.im| ≤ b}
  have hh : {z : ℂ | ‖z‖ < ‖w‖+1} ∈ 𝓝 w := continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by linarith : ‖w‖ < ‖w‖+1))
  rw [← continuousWithinAt_inter hh]
  refine continuousOn_of_dominated (s := s ∩ {z : ℂ | ‖z‖ < ‖w‖+1})
    (F := fun z κ => Φ κ * waveInt κ z)
    (bound := fun κ => 2 * (Real.cosh (b * κ) * ‖Φ κ‖) * (‖w‖+1))
    (fun z _ => prim_meas h z) ?_ ((h.2.const_mul 2).mul_const _) ?_ w ⟨hw, by simp⟩
  · intro z hz
    exact Eventually.of_forall fun κ => (prim_dom Φ hz.1 κ).trans
      (mul_le_mul_of_nonneg_left (le_of_lt hz.2) (by positivity))
  · exact Eventually.of_forall fun κ => (continuous_const.mul
      (continuous_iff_continuousAt.mpr (fun z => (waveInt_deriv κ z).continuousAt))).continuousOn

#print axioms waveInt_deriv
#print axioms waveInt_bound
#print axioms prim_meas
#print axioms prim_dom
#print axioms prim_int
#print axioms prim_cont
end XXZ.AnnalsGibbs.TBA.Smooth.Edge
end
