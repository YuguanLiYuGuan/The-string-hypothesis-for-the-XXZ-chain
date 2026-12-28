import XXZ.PhaseFourIntRay

/-! Coefficientwise integral families on the physical lines. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

def itp (p : Line n → ℂ[X]) : Prop := ∀ i, represented (fun a => (p a).coeff i)

namespace itp

variable {p q : Line n → ℂ[X]} {a : Line n → ℂ}

theorem add (hp : itp p) (hq : itp q) : itp (fun r => p r + q r) := by
  intro i
  simp only [coeff_add]
  exact (hp i).add (hq i)

theorem sub (hp : itp p) (hq : itp q) : itp (fun r => p r - q r) := by
  intro i
  simp only [coeff_sub]
  exact (hp i).sub (hq i)

theorem mul (hp : itp p) (hq : itp q) : itp (fun r => p r * q r) := by
  intro i
  simp only [coeff_mul]
  exact represented.sum _ fun _ _ => (hp _).mul (hq _)

theorem c (ha : represented a) : itp (fun r => C (a r)) := by
  intro i
  by_cases h : i=0
  · simpa [h] using ha
  simp [coeff_C_of_ne_zero h,represented.zero]

theorem num (d : ℤ) : itp (n:=n) (fun _ => C (d:ℂ)) := c (represented.const _)
theorem zero : itp (n:=n) (fun _ => 0) := by simpa using num (n:=n) 0
theorem x : itp (n:=n) (fun _ => X) := by
  intro i
  by_cases h : i=1 <;> simp [coeff_X,h,eq_comm (a := (1:ℕ)),represented.one,represented.zero]

theorem sq (hp : itp p) : itp (fun r => (p r)^2) := by simpa [pow_two] using hp.mul hp

theorem two_cosh : represented (n:=n) (fun r => 2*cosh r.η) := by
  have h : frac (fun z => 2*cosh z) := by simp only [Complex.two_cosh];exact frac.q_inv.add frac.q
  exact represented.scalar (fun z => (show AnalyticAt ℂ (fun z => 2*cosh z) z by fun_prop).meromorphicAt) h

def aSum (η : ℂ) := C (2*cosh η) * X + C (2*(2*cosh η)-4)
def aProd (η : ℂ) := (X - C (2*cosh η-2))^2

theorem asum : itp (n:=n) (fun p => aSum p.η) := by
  have h2 : represented (n:=n) (fun _ => (2:ℂ)) := by simpa using represented.const (n:=n) 2
  have h4 : represented (n:=n) (fun _ => (4:ℂ)) := by simpa using represented.const (n:=n) 4
  exact ((c two_cosh).mul x).add (c ((h2.mul two_cosh).sub h4))

theorem aprod : itp (n:=n) (fun p => aProd p.η) := by
  have h2 : represented (n:=n) (fun _ => (2:ℂ)) := by simpa using represented.const (n:=n) 2
  exact (x.sub (c (two_cosh.sub h2))).sq

end itp

def changeY (p : ℂ[X]) := p.comp (C (4:ℂ)⁻¹ * X)

theorem change_coeff (p : ℂ[X]) (i : ℕ) :
    (changeY p).coeff i = ((4:ℂ)^i)⁻¹*p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [changeY,add_comp,coeff_add,←changeY,←changeY,ha,hb,coeff_add,mul_add]
  | monomial k a =>
    rw [←C_mul_X_pow_eq_monomial,changeY,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ←map_pow,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_C_mul_X_pow,inv_pow]
    by_cases h : k=i
    · subst k
      simp [mul_comm]
    simp [h,Ne.symm h]

def Y (d : ℕ) (p : ℂ[X]) := C ((4:ℂ)^d) * changeY p
def Y₁ (d : ℕ) (p : ℂ[X]) := C ((4:ℂ)⁻¹) * Y d p

theorem Ycoeff (d : ℕ) (p : ℂ[X]) (i : ℕ) :
    (Y d p).coeff i = 4^d*(4^i:ℂ)⁻¹*p.coeff i := by
  rw [Y,coeff_C_mul,change_coeff,mul_assoc]

theorem Yeval (d : ℕ) (p : ℂ[X]) (y : ℂ) :
    (Y d p).eval y = 4^d*p.eval (y/4) := by
  rw [Y,changeY,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,mul_comm _ y,div_eq_mul_inv]

theorem Y₁eval (d : ℕ) (p : ℂ[X]) (y : ℂ) :
    (Y₁ d p).eval y = (4:ℂ)⁻¹* (4^d*p.eval (y/4)) := by rw [Y₁,eval_mul,eval_C,Yeval]

end XXZ.Step65.Integral
end
