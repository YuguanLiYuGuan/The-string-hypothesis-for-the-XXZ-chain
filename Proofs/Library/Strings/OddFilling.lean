import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The terminal species in (endtheta) and the variation in Prop. 5.6.
The two expressions below have different signs of l and the same γ. -/
noncomputable section
namespace XXZ.StringsIX.Odd
open Real
set_option maxHeartbeats 1250000

def f (l γ : ℝ) := (1+exp (l-γ))⁻¹
def D (l γ : ℝ) := 1+2*cosh γ*exp l+exp (2*l)
def h (l γ : ℝ) := log (D l γ)
def W (T l γ : ℝ) := T - T*f l γ - T*f (-l) γ

theorem pos (l γ : ℝ) : 0 < D l γ := by
  unfold D
  have := cosh_pos γ
  positivity

theorem filling (l γ : ℝ) : 0 < f l γ ∧ f l γ < 1 :=
  ⟨inv_pos.mpr (by positivity),inv_lt_one_of_one_lt₀ (by linarith [exp_pos (l-γ)])⟩

theorem factor (l γ : ℝ) :
    D l γ = (1+exp (l-γ)) * (1+exp (l+γ)) := by
  rw [D,cosh_eq,exp_sub,exp_add,exp_neg,two_mul l,exp_add]
  have hg := exp_pos γ
  field_simp
  ring

theorem complement (l γ : ℝ) : f (-l) γ = exp (l+γ)/(1+exp (l+γ)) := by
  rw [f,show -l-γ = -(l+γ) by ring,exp_neg]
  have h := exp_pos (l+γ)
  field_simp
  ring

theorem coefficient (l γ : ℝ) :
    (-2*sinh γ*exp l)/D l γ = 1-f l γ-f (-l) γ := by
  rw [complement,factor]
  unfold f
  field_simp
  rw [sinh_eq,exp_neg,exp_add,exp_sub]
  have hg := exp_pos γ
  field_simp
  ring

theorem l_deriv (l γ : ℝ) :
    HasDerivAt (fun y => h y γ) (1-f l γ+f (-l) γ) l := by
  have a := (((hasDerivAt_id' l).sub_const γ).exp.const_add 1)
  have b := (((hasDerivAt_id' l).add_const γ).exp.const_add 1)
  simp only [h,factor]
  apply ((a.mul b).log (by dsimp only [Pi.mul_apply]; positivity)).congr_deriv
  dsimp only [Pi.mul_apply]
  rw [complement,f]
  field_simp
  ring

theorem gamma_deriv (l γ : ℝ) :
    HasDerivAt (h l) (f l γ+f (-l) γ-1) γ := by
  have hd : HasDerivAt (D l) (2*sinh γ*exp l) γ :=
    ((((hasDerivAt_cosh γ).const_mul 2).mul_const (exp l)).const_add 1).add_const _
  apply (hd.log (pos _ _).ne').congr_deriv
  linear_combination -1 * coefficient l γ

theorem zero (T l : ℝ) : W T l 0 = 0 := by
  have hc := coefficient l 0
  rw [sinh_zero,mul_zero,zero_mul,zero_div] at hc
  unfold W
  linear_combination -T * hc

#print axioms coefficient
#print axioms l_deriv
#print axioms gamma_deriv
#print axioms zero
end XXZ.StringsIX.Odd
end
