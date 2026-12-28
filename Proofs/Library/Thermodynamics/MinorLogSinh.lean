import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Step 68, (7). Express each logarithmic derivative of the two
hyperbolic factors as a Cauchy kernel. -/
noncomputable section
open Complex
namespace XXZ.Step70.Volume.Series

def pole (b t u : ℂ) := exp (-(b*u+t))
def numerator (w b t : ℂ) (u : ℂ) := sinh ((w+b*u+t)/2)

lemma regular (w b t u : ℂ) (h : pole b t u ≠ exp w) :
    numerator w b t u ≠ 0 ∧ logDeriv (numerator w b t) u =
      b/2 + (-b*pole b t u)/(pole b t u-exp w) := by
  let z := (w+b*u+t)/2
  have hx : exp z*exp z * pole b t u = exp w := by
    rw [pole,←exp_add,←exp_add]
    congr 1
    unfold z
    ring
  have h₁ : exp z - (exp z)⁻¹ ≠ 0 := by
    intro he
    have hh := congrArg (fun a : ℂ => a*exp z) (sub_eq_zero.mp he)
    rw [inv_mul_cancel₀ (exp_ne_zero _)] at hh
    exact h (by rwa [hh,one_mul] at hx)
  have he : numerator w b t u ≠ 0 := by
    change sinh z ≠ 0
    rw [sinh,exp_neg]
    exact div_ne_zero h₁ two_ne_zero
  refine ⟨he,?_⟩
  have hd : HasDerivAt (fun a => (w+b*a+t)/2) (b/2) u := by
    simpa using ((((hasDerivAt_id' u).const_mul b).const_add w).add_const t).div_const (2:ℂ)
  rw [logDeriv_apply,show deriv (numerator w b t) u = cosh z * (b/2) from hd.csinh.deriv]
  change _ / sinh z = _
  rw [sinh,cosh,exp_neg]
  have h₂ := sub_ne_zero.mpr h
  have hz := exp_ne_zero z
  rw [add_div_eq_mul_add_div _ _ h₂,div_eq_div_iff (div_ne_zero h₁ two_ne_zero) h₂,←hx]
  field_simp
  ring

def factor (w b t s : ℂ) := numerator w b t / numerator w b s

theorem derivative (w b t s u : ℂ) (ht : pole b t u ≠ exp w) (hs : pole b s u ≠ exp w) :
    logDeriv (factor w b t s) u =
      (-b*pole b t u)/(pole b t u-exp w) + (b*pole b s u)/(pole b s u-exp w) := by
  obtain ⟨ht₀,he⟩ := regular w b t u ht
  obtain ⟨hs₀,hf⟩ := regular w b s u hs
  have hd (p) : DifferentiableAt ℂ (numerator w b p) u := by unfold numerator;fun_prop
  rw [factor,logDeriv_div u ht₀ hs₀ (hd _) (hd _),he,hf]
  ring

end XXZ.Step70.Volume.Series
end

