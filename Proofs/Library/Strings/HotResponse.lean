import StringsIX.HotSingle
import StringsIX.HotDiagonal

/-! Evaluate the actual field-dependent means in the nonzero-source
check following Proposition 5.6. The ratio is valid for every real z. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix Finset Product Bond Returns
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1350000
variable (c : Model) {n : ℕ}

theorem hot_sum (f : Bits 1 → ℂ) :
    ∑ x, f x = f (fun _ => true) + f (fun _ => false) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm f,Fintype.sum_bool]
  rfl

theorem hot_mean (a : Bool) (z Δ : ℝ) :
    c.mu a 0 z Δ = (if a then c.hotFactor else -c.hotFactor) * (Real.tanh (z/2):ℂ) := by
  rw [c.mu_one,hot_diagonal,hot_sum,hot_sum,c.hot_matrix,c.hot_matrix,Real.tanh_eq]
  simp only [Bethe.numberDown,Fin.sum_univ_one,ite_true,Bool.false_eq_true,ite_false,
    Nat.cast_zero,Nat.cast_one,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_add]
  rw [show z * (1-1/2) = z/2 by ring,show z * (0-1/2) = -(z/2) by ring]
  cases a <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,
    div_eq_mul_inv] <;> ring

theorem hot_factor_real {X : ℝ} (hw : c.w = (X:ℂ) + Real.pi*I) :
    c.hotFactor = (Real.tanh (X/2):ℂ) / 4 := by
  rw [hotFactor,hw,show ((X:ℂ)+Real.pi*I)/2 = ↑(X/2:ℝ)+↑Real.pi/2*I by push_cast; ring,
    cosh_add,sinh_add,cosh_mul_I,sinh_mul_I,Complex.cos_pi_div_two,
    Complex.sin_pi_div_two,Complex.ofReal_tanh,tanh_eq_sinh_div_cosh]
  simp only [mul_zero,zero_add,one_mul]
  rw [← mul_assoc, mul_div_mul_right _ _ I_ne_zero]
  ring

theorem hot_response {X : ℝ} (hw : c.w = (X:ℂ)+Real.pi*I) (z Δ : ℝ) :
    c.mu false 0 z Δ - c.mu true 0 z Δ =
      -1/2*(Real.tanh (z/2):ℂ)*(Real.tanh (X/2):ℂ) := by
  rw [c.hot_mean,c.hot_mean,c.hot_factor_real hw]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  ring

#print axioms hot_mean
#print axioms hot_factor_real
#print axioms hot_response
end XXZ.StringsIX.Resonance.Model
end
