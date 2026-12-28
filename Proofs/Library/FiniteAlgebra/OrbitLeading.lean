import XXZ.PhaseThreeOrbitTraceLimit
import XXZ.PhaseThreeLimitMap

/-! The actual polynomial equation (5) and its change of representative (7).
D = n − r m, with m the order in the angular coordinate, so the degree
of T for r > 0 is D+2rm. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology Real
namespace XXZ.Step61.Orbit
open Step37 FcWronskian Step60.Fusion Auxiliary

variable {m d r D : ℕ} {Q T P : ℂ[X]} {a η c : ℂ} {e : ℕ → ℂ}

structure Equation (D m r : ℕ) (η a : ℂ) (P Q T : ℂ[X]) : Prop where
  monic : Q.Monic
  degree : Q.natDegree = D
  upper : T.natDegree ≤ D + 2*r*m
  repr : T.coeff D = 0
  scalar : r = 0 → a = 1
  lead : 0 < r → δ (2*r*m) η * T.coeff (D+2*r*m) = 1
  eqn : P = C a * Limit.prodForm (cosh η) D Q + W η T Q

theorem Equation.scaled (h : Equation D m r η a P Q T) :
    Scaled m η a P Q (C (δ m η) * T) := by
  intro v
  rw [h.eqn,eval_add,eval_mul,eval_C,Limit.prod_eval (argSum_eval v η) (argProd_eval v η) _ h.degree,
    eval_mul,eval_C,eval_mul,eval_C]
  linear_combination δ m η * W_eval η T Q v

theorem Scaled.change (h : Scaled m η a P Q T) (hc : c ≠ 0) (b : ℂ) :
    Scaled m η (a/c^2) P (C c * Q) (C c⁻¹ * (T - C b * Q)) := by
  intro v
  simp only [eval_mul,eval_C,eval_sub]
  have hs := h v
  generalize s (v+η/2) = x, s (v-η/2) = y at hs ⊢
  field_simp
  linear_combination hs

def U (r : ℕ) := Chebyshev.U ℂ (2*(r:ℤ)-1)
def factor (m d r : ℕ) (η : ℂ) := (U r).eval (cosh (m*η - d*π*I))

theorem factor_value (r : ℕ) (z : ℂ) :
    (U r).eval (cosh z) * sinh z = sinh (2*r*z) := by
  simp only [U,Chebyshev.U_complex_cosh,Int.cast_sub,Int.cast_one,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast,sub_add_cancel]

theorem factor_mul (m d r : ℕ) (η : ℂ) :
    factor m d r η * δ m η = (-1:ℂ)^d * δ (2*r*m) η := by
  let z := (m:ℂ)*η-d*π*I
  have ha : sinh ((m:ℂ)*η) = (-1:ℂ)^d * sinh z := by
    simpa only [z,sub_add_cancel] using alternate z d
  have hb : sinh (((2*r*m:ℕ):ℂ)*η) = sinh (2*r*z) := by
    rw [show ((2*r*m:ℕ):ℂ)*η = 2*r*z+2*(((r*d:ℕ):ℂ)*π*I) by
      unfold z; push_cast;ring,sinh_period]
  rw [factor,δ,δ,ha,hb,←factor_value]
  unfold z;ring

theorem factor_limit (hm : 0 < m) (r : ℕ) (he : Tendsto e atTop (𝓝 (angle d m))) :
    Tendsto (fun i => factor m d r (e i)) atTop (𝓝 (2*r)) := by
  have hx : Tendsto (fun i => cosh (m * e i - d * π * I)) atTop (𝓝 (1:ℂ)) := by
    simpa only [Function.comp_def,angle_eq hm d,sub_self,cosh_zero] using!
      (continuous_cosh.tendsto _).comp ((he.const_mul (m:ℂ)).sub_const ((d:ℂ)*π*I))
  have hh := (Converges.const (U r)).value hx
  simpa [U,Chebyshev.U_eval_one,factor] using! hh

theorem Equation.normalized_lead (h : Equation D m r η a P Q T) (hr : 0 < r) (d : ℕ) :
    factor m d r η * (C (δ m η) * T).coeff (D+2*r*m) = (-1:ℂ)^d := by
  rw [coeff_C_mul,←mul_assoc,factor_mul,mul_assoc,h.lead hr,mul_one]

end XXZ.Step61.Orbit

