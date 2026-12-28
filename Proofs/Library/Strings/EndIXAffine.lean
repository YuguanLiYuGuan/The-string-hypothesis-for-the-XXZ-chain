import StringsIX.EndIXLinear
import StringsIX.SpinImpSupport

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Pass
namespace Charge
open Matrix
theorem good_real (r : ℝ) (m : ℕ) : Good Q.rational (m+1) r := by
  constructor <;> intro h
  all_goals
    have hh := congrArg Complex.im h
    simp [phi,Q.rational] at hh
    linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem linear_factor (m : ℕ) (y : ℂ) : gFactor Q.rational (m+1) y =
    (-y/2)^2 + (((m:ℂ)+1)/2)^2 := by
  simp only [gFactor,phi,Q.rational,id_eq,Nat.cast_add,Nat.cast_one]
  linear_combination (norm := ring) -(((m:ℂ)+1)/2)^2 * Complex.I_sq

theorem scale_B (m j k : ℕ) (x u : Pair) (y a : ℂ) (h : Good Q.rational (m+1) y) :
    let s := -((m+1:ℕ):ℂ)*I/2 + I/2
    gFactor Q.rational (m+1) y * B Q.rational m y j k x u a =
      quadratic m s (I/2+a/4) (-y/2) (slot k (Pi.single u 1)) j x := by
  have hg : gFactor Q.rational (m+1) y ≠ 0 := mul_ne_zero h.1 h.2
  rw [B]
  dsimp only
  rw [mul_div_cancel₀ _ hg]
  simp only [ordered,List.foldr_cons,List.foldr_nil,Bool.false_eq_true,↓reduceIte]
  unfold quadratic linearGate
  change localAction id _ I _ _ (localAction id _ I _ _ _) _ _ = _
  simp only [show Q.rational.η = I from rfl]
  congr 1
  · ring
  congr 1
  ring

theorem affine_B (m j k : ℕ) (x u : Pair) (a : ℂ) :
    ∃ A C : ℂ, ∀ y : ℂ, Good Q.rational (m+1) y →
      gFactor Q.rational (m+1) y *
        (B Q.rational m y j k x u a - slot k (Pi.single u (1:ℂ)) j x) = A+y*C := by
  let s := -((m+1:ℕ):ℂ)*I/2 + I/2
  let X := slot k (Pi.single u (1:ℂ))
  refine ⟨quadratic m s (I/2+a/4) 0 X j x - (((m:ℂ)+1)/2)^2 * X j x,
    -(linearGate m false s X j x + linearGate m true s X j x)/2,fun y h => ?_⟩
  rw [mul_sub,scale_B m j k x u y a h,gate_shift,linear_factor]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,s,X]
  ring

#print axioms good_real
#print axioms linear_factor
#print axioms scale_B
#print axioms affine_B
end Charge
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
