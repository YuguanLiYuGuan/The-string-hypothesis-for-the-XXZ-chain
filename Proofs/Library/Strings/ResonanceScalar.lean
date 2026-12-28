import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Lemma 5.4, scalar part. Use the two separated-summand equations and
differentiate their consequence after elimination. The only denominators
are the edge and the unshifted q. No cancellation of A or of 1-m. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open Filter
set_option maxHeartbeats 1200000
open scoped Topology
variable {ω A C D H Hs q Y : ℂ}

theorem period (hq : q ≠ 0) (ha : A * Y = ω*H*q + C*q)
    (hd : D*q = ω*Hs*q + A*Y) : D-C = ω*(H+Hs) := by
  apply mul_right_cancel₀ hq
  linear_combination hd + ha

theorem eliminate {Am Cm qm qp r M : ℂ} (ho : ω^2 = 1)
    (hq : q ≠ 0) (hh : H ≠ 0)
    (ha : A*Y = ω*H*qp + C*q)
    (hd : D*q = ω*Hs*qm + Am*Y)
    (hm : M*r = ω*(D-Cm)/H) :
    A*M*r = A*(Hs/H)*(qm/q) + Am*(qp/q) + (ω/H)*(Am*C - A*Cm) := by
  rw [mul_assoc A M r,hm]
  field_simp
  linear_combination ω*A*hd + ω*Am*ha + (A*Hs*qm + Am*H*qp)*ho

section
variable {f g : ℂ → ℂ} {u v : ℂ}
theorem shifted (hf : HasDerivAt f (u+v) 0) (hg : HasDerivAt g u 0)
    (he : f 0 = g 0) (hne : g 0 ≠ 0) :
    HasDerivAt (f/g) (v / g 0) 0 := by
  apply (hf.div hg hne).congr_deriv
  rw [he]; field_simp; ring

theorem root (hr : HasDerivAt f u 0) (hf : f 0 = 1)
    (hh : HasDerivAt g (-v) 0) (he : f * f =ᶠ[𝓝 0] g) :
    HasDerivAt f (-v / 2) 0 := by
  have h := ((hr.mul hr).congr_of_eventuallyEq he.symm).unique hh
  rw [hf,one_mul,mul_one] at h
  exact hr.congr_deriv (by rw [← h]; ring)
end

section
variable {A Am C Cm M r U V W H : ℂ → ℂ} {m a c μ P J ν A' C' h' : ℂ}
theorem coefficient (ha : HasDerivAt A a 0) (ham : HasDerivAt Am (a-A') 0)
    (hc : HasDerivAt C c 0) (hcm : HasDerivAt Cm (c-C') 0)
    (h₁ : Am 0 = A 0) (h₂ : Cm 0 = C 0)
    (hm : HasDerivAt M μ 0) (hm0 : M 0 = 1+m)
    (hr : HasDerivAt r (-J/2) 0) (hr0 : r 0 = 1)
    (hu : HasDerivAt U ν 0) (hu0 : U 0 = m)
    (hv : HasDerivAt V (-P) 0) (hv0 : V 0 = 1)
    (hw : HasDerivAt W P 0) (hw0 : W 0 = 1)
    (hh : HasDerivAt H h' 0) (hn : H 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝 0, A z*M z*r z = A z*U z*V z + Am z*W z +
      (ω/H z)*(Am z*C z - A z*Cm z)) :
    A 0 * (μ - ((1+m)*J/2 + ν) - ω*C'/H 0) =
      (1-m)*A 0*P - A'*(1 + ω*C 0/H 0) := by
  have hl := (ha.mul hm).mul hr
  have hd := (((ha.mul hu).mul hv).add (ham.mul hw)).add
    (((hasDerivAt_const (0:ℂ) ω).div hh hn).mul ((ham.mul hc).sub (ha.mul hcm)))
  have heq := (hl.congr_of_eventuallyEq
    (show A*U*V + Am*W + (fun _ => ω)/H*(Am*C-A*Cm) =ᶠ[𝓝 0] A*M*r from he.mono fun z hz => hz.symm)).unique hd
  simp only [Pi.mul_apply,Pi.div_apply,Pi.sub_apply,hm0,hr0,hu0,hv0,hw0,
    h₁,h₂,sub_self,mul_zero,zero_mul,zero_add] at heq
  linear_combination heq
end

theorem combine {m μ J ν P A' C' : ℂ}
    (h : A * (μ - ((1+m)*J/2 + ν) - ω*C'/H) = (1-m)*A*P - A'*(1 + ω*C/H))
    (B : ℂ) :
    A*B/(H*Hs) * (μ - ((1+m)*J/2 + ν) - ω*C'/H) +
      B*A'/(H*Hs)*(1 + ω*C/H) = (1-m)*(A*B/(H*Hs))*P := by
  linear_combination B/(H*Hs) * h

#print axioms period
#print axioms eliminate
#print axioms shifted
#print axioms root
#print axioms coefficient
#print axioms combine
end XXZ.StringsIX.Resonance
end
