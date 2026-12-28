import XXZ.PhaseFourDetOrbitCircle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax

/-! Step 65 orbit §2. Work on the closed annulus t⁻¹≤|w|≤t.
The two boundary components have the same image under x(w). -/
noncomputable section
open Polynomial Set
namespace XXZ.Step65.Orbits.Annulus
variable {P : ℂ[X]} {t B : ℝ} {u w : ℂ}

@[simp] theorem x_inv (w : ℂ) : x w⁻¹ = x w := by simp [x,add_comm]

theorem x_preimage (u : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ x w = u := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root (factor u)
    (by rw [factor,degree_quadratic (by norm_num)];norm_num)
  have hn : w ≠ 0 := by
    intro he
    simp [IsRoot,he,factor] at hw
  rw [IsRoot,factor_eval u hn,mul_eq_zero] at hw
  exact ⟨w,hn,sub_eq_zero.mp (hw.resolve_left (mul_ne_zero (by norm_num) hn))⟩

theorem x_circle (w : ℂ) (hw : 1 ≤ ‖w‖) (hw' : ‖w‖ ≤ 40) : ‖x w‖ ≤ 11 := by
  have hi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv];exact inv_le_one_of_one_le₀ hw
  rw [x,norm_div]
  norm_num
  linarith [norm_sub_le (w+w⁻¹) (2:ℂ),norm_add_le w w⁻¹,show ‖(2:ℂ)‖=2 by norm_num]

theorem x_inside (hw : 1 ≤ ‖w‖) (hu : ‖x w‖ ≤ 2) : ‖w‖ ≤ 11 := by
  have hi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv];exact inv_le_one_of_one_le₀ hw
  have he : w = (x w*4+2)-w⁻¹ := by unfold x;ring
  apply (congrArg norm he).le.trans
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul]
  norm_num
  rw [norm_inv] at hi
  linarith

theorem x_onto (ht : 32 ≤ t) (hu : ‖u‖ ≤ 2) :
    ∃ w : ℂ, ‖w‖ ∈ Icc t⁻¹ t ∧ x w = u := by
  obtain ⟨w,hw,he⟩ := x_preimage u
  have hi : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rcases le_total 1 ‖w‖ with h | h
  · exact ⟨w,⟨hi.trans h,(x_inside h (by rwa [he])).trans (by linarith)⟩,he⟩
  have h' : 1 ≤ ‖w⁻¹‖ := by
    rw [norm_inv]
    exact one_le_inv₀ (norm_pos_iff.mpr hw) |>.mpr h
  exact ⟨w⁻¹,⟨hi.trans h',(x_inside h' (by rwa [x_inv,he])).trans (by linarith)⟩,
    (x_inv w).trans he⟩

theorem annular_max (ht : 32 ≤ t) (h : ∀ w : ℂ, ‖w‖ = t → ‖P.eval (x w)‖ ≤ B)
    (hu : ‖u‖ ≤ 2) : ‖P.eval u‖ ≤ B := by
  let U := {w : ℂ | ‖w‖ ∈ Icc t⁻¹ t}
  have hc : IsClosed U := isClosed_Icc.preimage continuous_norm
  have hb : Bornology.IsBounded U := by
    apply (Metric.isBounded_closedBall (x:=(0:ℂ)) (r:=t)).subset
    intro w hw
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hw.2
  have hd : DiffContOnCl ℂ (fun w => P.eval (x w)) U := by
    apply DifferentiableOn.diffContOnCl
    rw [hc.closure_eq]
    intro w hw
    have hn : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith : 0 < t)) hw.1)
    apply DifferentiableAt.differentiableWithinAt
    apply (P.hasDerivAt (x w)).differentiableAt.comp w (f:=x)
    unfold x
    fun_prop
  obtain ⟨w,hw,rfl⟩ := x_onto ht hu
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hb hd _ (subset_closure hw)
  intro y hy
  have hy' := hc.frontier_subset hy
  change ‖y‖ ∈ Icc t⁻¹ t at hy'
  rcases hy'.1.eq_or_lt with he | h₁
  · simpa only [x_inv] using h y⁻¹ (by rw [norm_inv,←he,inv_inv])
  rcases hy'.2.eq_or_lt with he | h₂
  · exact h y he
  apply False.elim
  apply hy.2
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (continuous_norm.continuousAt (Ioo_mem_nhds h₁ h₂))
      (fun _ hz => Ioo_subset_Icc_self hz))

end XXZ.Step65.Orbits.Annulus
