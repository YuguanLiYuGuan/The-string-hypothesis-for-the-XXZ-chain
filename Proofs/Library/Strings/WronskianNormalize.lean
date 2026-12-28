import StringsIX.WronskianConst
import StringsIX.WronskianSpan
import StringsIX.WronskianShift
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The identity of Wronskians on both ends, including the case
exp(2η) = -1, by polynomial division in exp(2u). -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open Polynomial Complex
variable {η c : ℂ} {n : ℕ} {p d : ℂ[X]} {f g : ℂ → ℂ}
set_option maxHeartbeats 1400000

theorem cover {x : ℂ} (hx : x ≠ 0) : ∃ u : ℂ, exp (2*u) = x :=
  ⟨Complex.log x / 2,by rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0),exp_log hx]⟩

theorem to_poly (he : ∀ u : ℂ, p.eval (exp (2*u)) = exp u ^ n * f u)
    (hd : ∀ u : ℂ, d.eval (exp (2*u)) = c * exp u ^ n * g u)
    (hs : Shift f g η) :
    p * scale (exp (2*η)) d = scale (exp (2*η)) p * d := by
  apply eq_scale
  intro x hx
  obtain ⟨u,rfl⟩ := cover hx
  rw [mul_comm (exp (2*η)) (exp (2*u)),← exp_add,← mul_add,he,hd,he,hd]
  linear_combination (c*exp u^n*exp (u+η)^n) * (hs u)

theorem from_poly (he : ∀ u : ℂ, p.eval (exp (2*u)) = exp u ^ n * f u)
    (hd : ∀ u : ℂ, d.eval (exp (2*u)) = c * exp u ^ n * g u)
    (hc : ∃ r, p = d * C r) :
    ∃ a, ∀ u, f u = a * g u := by
  obtain ⟨r,h⟩ := hc
  refine ⟨r*c,fun u => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero n (exp_ne_zero u))
  rw [← he,h,eval_mul,eval_C,hd]
  ring

theorem exp_sinh (u : ℂ) : exp (2*u)-1 = 2*exp u*sinh u := by
  rw [two_mul,exp_add,sinh]
  have h : exp u * exp (-u) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linear_combination h

theorem base_eval (n : ℕ) (u : ℂ) :
    (base n).eval (exp (2*u)) = 2^n * exp u^n * sinh u^n := by
  simp only [base,eval_pow,eval_sub,eval_X,eval_C,exp_sinh,mul_pow]

theorem reflect_eval (u : ℂ) :
    reflect.eval (exp (2*u)) = 2 * exp u^2 * sinh (2*u) := by
  rw [reflect,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C]
  calc
    _ = exp (2*(2*u))-1 := by rw [two_mul (2*u),exp_add]; ring
    _ = _ := by rw [exp_sinh, two_mul u, exp_add, sq]

theorem both_eval (n : ℕ) (u : ℂ) :
    (reflect * base n).eval (exp (2*u)) =
      (2*2^n) * exp u^(n+2) * (sinh (2*u)*sinh u^n) := by
  rw [eval_mul,reflect_eval,base_eval,pow_add]
  ring

theorem vanish (he : ∀ u : ℂ, p.eval (exp (2*u)) = exp u ^ n * f u)
    (hv : ∀ u, sinh (2*u) = 0 → f u = 0) {x : ℂ} (hx : x ≠ 0)
    (hr : reflect.eval x = 0) : p.eval x = 0 := by
  obtain ⟨u,rfl⟩ := cover hx
  rw [reflect_eval] at hr
  have hn := (mul_eq_zero.mp hr).resolve_left
    (mul_ne_zero two_ne_zero (pow_ne_zero _ (exp_ne_zero u)))
  rw [he,hv u hn,mul_zero]

theorem periodic_constant (hη : exp (2*η) ≠ 1) (hf : Span n f)
    (hs : Shift f (fun u => sinh u ^ n) η) :
    ∃ a, ∀ u, f u = a * sinh u ^ n := by
  obtain ⟨p,hp,he⟩ := hf
  exact from_poly (g := fun u => sinh u ^ n) he (base_eval n)
    (of_shift hη hp (to_poly he (base_eval n) hs))

theorem open_constant (hη : exp (2*η) ≠ 1) (hf : Span (n+2) f)
    (hs : Shift f (fun u => sinh (2*u)*sinh u ^ n) η)
    (hv : ∀ u, sinh (2*u) = 0 → f u = 0) :
    ∃ a, ∀ u, f u = a * (sinh (2*u)*sinh u ^ n) := by
  obtain ⟨p,hp,he⟩ := hf
  have h₁ := vanish he hv (x:=1) one_ne_zero (by simp [reflect])
  have h₂ := vanish he hv (x:=-1) (by norm_num) (by simp [reflect])
  exact from_poly (g := fun u => sinh (2*u)*sinh u ^ n) he (both_eval n)
    (cancel_reflect hη hp h₁ h₂ (to_poly he (both_eval n) hs))

#print axioms to_poly
#print axioms from_poly
#print axioms periodic_constant
#print axioms open_constant
end XXZ.StringsIX.Wronskian
end
