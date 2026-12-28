import StringsIX.SeamIXFactor

noncomputable section
namespace XXZ.StringsIX.EndSpin
open Complex Matrix Finset
open Filter hiding join
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Product
open XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n k : ℕ} {b z Δ : ℝ}


theorem exp_diff {x y : ℝ} (_h : y ≤ x) :
    Real.exp x - Real.exp y ≤ (x-y)*Real.exp x := by
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, sub_add_cancel] at e
  linarith

theorem exp_quad {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    let u := c * Real.exp x
    let v := c * Real.exp y
    (u-v)^2 ≤ (u+v)*((u-v)*(x-y)) := by
  have h {x y : ℝ} (hxy : y ≤ x) :
      (c * Real.exp x - c * Real.exp y)^2 ≤ (c * Real.exp x + c * Real.exp y) *
        ((c * Real.exp x - c * Real.exp y)*(x-y)) := by
    have p := mul_le_mul_of_nonneg_left (exp_diff hxy) hc.le
    have q := mul_le_mul_of_nonneg_right
      (show c*Real.exp x ≤ c*Real.exp x + c*Real.exp y by exact le_add_of_nonneg_right (by positivity)) (sub_nonneg.mpr hxy)
    have r := sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) hc.le)
    rw [pow_two, mul_left_comm (c*Real.exp x + _) _ _]
    exact mul_le_mul_of_nonneg_left (by linarith) r
  dsimp
  rcases le_total y x with e|e
  · exact h e
  nlinarith only [h e]

theorem term {c t : ℝ} (hc : 0 < c) (_ht : 0 ≤ t) (x y : ℝ) (p q : ℂ) :
    let u := c * Real.exp x
    let v := c * Real.exp y
    2*t*‖((u:ℂ)-v)*p*q‖ ≤ t^2*((u-v)*(x-y)*‖p‖^2)+(u+v)*‖q‖^2 := by
  intro u v
  have hs : 0 < u+v := by unfold u v; positivity
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have a := sq_nonneg (t*|u-v| *‖p‖-(u+v)*‖q‖)
  have b : |u-v|^2 ≤ (u+v)*((u-v)*(x-y)) := by
    rw [sq_abs]
    exact exp_quad hc x y
  have f := mul_le_mul_of_nonneg_right b (sq_nonneg (t*‖p‖))
  apply le_of_mul_le_mul_left _ hs
  nlinarith only [a,f]

#print axioms term
end XXZ.StringsIX.EndSpin
end
