import AFOEdgePrimitive

/-! The derivative of the primitive is -i times the Fourier extension. -/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ContDiff
namespace XXZ.AnnalsGibbs.TBA.Smooth.Edge
open Plane


variable {Φ : ℝ → ℂ} {b : ℝ}

theorem prim_interior (hΦ : Decay b Φ) {w₀ : ℂ} (hw : |w₀.im| < b) :
    HasFDerivAt (prim Φ) (op (fext Φ w₀ * -I)) w₀ := by
  let s := {w : ℂ | |w.im| < b}
  have hs : s ∈ 𝓝 w₀ := (isOpen_lt continuous_im.abs continuous_const).mem_nhds hw
  have hd : ∀ (κ : ℝ) (w : ℂ), HasDerivAt (fun w => Φ κ * waveInt κ w)
      (Φ κ * cexp (-(κ * w * I)) * -I) w := by
    intro κ w
    rw [mul_assoc]
    exact (waveInt_deriv κ w).const_mul _
  have hbd : ∀ (κ : ℝ) (w : ℂ), w ∈ s →
      ‖Φ κ * cexp (-(κ * w * I)) * -I‖ ≤ 2 * (Real.cosh (b * κ) * ‖Φ κ‖) := by
    intro κ w h
    rw [norm_mul, norm_neg, norm_I, mul_one, norm_mul, norm_wave]
    exact (mul_le_mul_of_nonneg_left (exp_le_cosh (le_of_lt h)) (norm_nonneg _)).trans_eq (by ring)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
    (F := fun w (κ : ℝ) => Φ κ * waveInt κ w)
    (F' := fun w (κ : ℝ) => Φ κ * cexp (-(κ * w * I)) * -I)
    (bound := fun κ => 2 * (Real.cosh (b * κ) * ‖Φ κ‖)) hs
    (Eventually.of_forall fun w => prim_meas hΦ w) (prim_int hΦ hw.le)
    ((meas_wave hΦ.1 w₀).mul aestronglyMeasurable_const) (Eventually.of_forall hbd) (hΦ.2.const_mul _)
    (Eventually.of_forall fun κ w _ => hd κ w)
  have h₁ : HasDerivAt (prim Φ) (fext Φ w₀ * -I) w₀ := by
    unfold fext
    rw [mul_assoc, ← integral_mul_const]
    exact h.2.const_mul _
  refine (h₁.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext z
  change z * (fext Φ w₀ * -I) = (fext Φ w₀ * -I) * z
  exact mul_comm _ _

theorem prim_smooth (hb : 0 < b) (h : ∀ n, Decay b (weighted Φ n)) :
    ContDiffOn ℝ ∞ (prim Φ) {z : ℂ | |z.im| ≤ b} := by
  have hΦ : Decay b Φ := by
    simpa only [show weighted Φ 0 = Φ from funext fun κ => by simp [weighted]] using h 0
  let s := im ⁻¹' Ioo (-b) b
  have ho : IsOpen s := isOpen_Ioo.preimage continuous_im
  have hc : Convex ℝ s := (convex_halfSpace_im_gt (-b)).inter (convex_halfSpace_im_lt b)
  have he : closure s = {z : ℂ | |z.im| ≤ b} := by
    unfold s
    rw [closure_preimage_im, closure_Ioo (by linarith : -b ≠ b)]
    ext z
    exact abs_le.symm
  have hd : ∀ z ∈ s, HasFDerivAt (prim Φ) (op (fext Φ z * -I)) z :=
    fun z hz => prim_interior hΦ (abs_lt.2 hz)
  have hcont := prim_cont hΦ
  have hdcont : ContDiffOn ℝ ∞ (fun z => op (fext Φ z * -I)) (closure s) := by
    rw [he]
    exact (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn
      ((fext_smooth hb h).mul contDiffOn_const)
  rw [← he] at hcont ⊢
  have hu : UniqueDiffOn ℝ (closure s) := uniqueDiffOn_convex hc.closure
    ⟨0, interior_maximal subset_closure ho (by simp [s,hb])⟩
  rw [show ∞ = ∞ + 1 by rfl, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
  refine ⟨by simp,_,hdcont,?_⟩
  intro w hw
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) hc ho
    (fun z hz => (hcont z hz).mono subset_closure) ?_
  refine ((hdcont.continuousOn w hw).mono subset_closure).tendsto.congr' ?_
  exact eventually_mem_nhdsWithin.mono fun z hz => (hd z hz).fderiv.symm

#print axioms prim_interior
#print axioms prim_smooth
end XXZ.AnnalsGibbs.TBA.Smooth.Edge
end
