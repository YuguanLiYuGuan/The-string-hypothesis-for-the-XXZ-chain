import XXZ.PhaseThreeOrbitRatio
import XXZ.PhaseThreeLowBaxter

/-! Step 61 count, before (1). W includes the polynomial factor 1+y.
We keep this factor in the statement, including at y = −1. -/
noncomputable section
open Polynomial Complex
open scoped Real
namespace XXZ.Step60.Fusion
open Step37 FcWronskian

def orbitB (m : ℕ) : ℂ[X] :=
  C (4/(4:ℂ)^m) * (Chebyshev.U ℂ ((m:ℤ)-1)).comp (1 + C 2 * X)

theorem orbit_derivative (m : ℕ) : derivative (orbitZ m) = C (m:ℂ) * orbitB m := by
  simp only [orbitZ,orbitB,derivative_C_mul,derivative_comp,Chebyshev.T_derivative_eq_U,
    derivative_add,derivative_one,derivative_X,zero_add,mul_one,mul_comp,Int.cast_natCast,
    natCast_comp]
  rw [show (4/(4:ℂ)^m) = (2/(4:ℂ)^m) * 2 by ring, map_mul,map_ofNat,map_natCast]
  ring

theorem orbitB_eval (m : ℕ) (u : ℂ) : (orbitB m).eval (s u) * sinh (2*u) =
    (4/(4:ℂ)^m) * sinh (m*(2*u)) := by
  have hs : 1+2*s u = cosh (2*u) := by
    rw [cosh_two_mul,s]
    linear_combination -(cosh_sq_sub_sinh_sq u)
  simp only [orbitB,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_one,hs,
    mul_assoc,Chebyshev.U_complex_cosh, Int.cast_sub,Int.cast_natCast,Int.cast_one,
    sub_add_cancel]

theorem orbit_difference (m : ℕ) (v η : ℂ) :
    (orbitZ m).eval (s (v+η/2)) - (orbitZ m).eval (s (v-η/2)) =
      (orbitB m).eval (s v) * sinh (2*v) * sinh (m*η) := by
  rw [orbitB_eval,orbitZ_eval,orbitZ_eval,
    show (m:ℂ)*(2*(v+η/2))=m*(2*v)+m*η by ring,
    show (m:ℂ)*(2*(v-η/2))=m*(2*v)-m*η by ring,cosh_add,cosh_sub]
  ring

theorem W_orbit (m : ℕ) (z η : ℂ) (hn : sinh η ≠ 0) :
    W η (orbitZ m - C z) 1 =
      C (sinh (m * η)/sinh η) * ((1+X) * orbitB m) := by
  apply positive_ext
  intro v hv
  have hv' := sinh_right (v := 2*v) (by simp; linarith)
  apply mul_left_cancel₀ (mul_ne_zero hv' hn)
  have e := W_eval η (orbitZ m - C z) 1 v
  rw [two_shifts,← sinh_two_mul,eval_one,eval_one,mul_one,mul_one,eval_sub,eval_sub,
    eval_C,eval_C,sub_sub_sub_cancel_right,orbit_difference] at e
  rw [e,eval_mul,eval_C,eval_mul,eval_add,eval_one,eval_X]
  field_simp

def orbitLambda (m r : ℕ) : ℂ[X] := orbitZ m - C ((-1:ℂ)^r * (orbitZ m).eval (-1))
def orbitEll (m r : ℕ) : ℂ[X] := C ((-1:ℂ)^r) * (orbitZ m - C ((orbitZ m).eval (-1)))

theorem orbit_values {m r : ℕ} {η : ℂ} (hp : (m:ℂ)*η=(r:ℂ)*π*I) (v : ℂ) :
    (orbitLambda m r).eval (s (v+η/2)) = (orbitEll m r).eval (s v) ∧
    (orbitLambda m r).eval (s (v-η/2)) = (orbitEll m r).eval (s v) := by
  have h : (orbitZ m).eval (s (v-η/2)) = (orbitZ m).eval (s (v+η/2)) := by
    have hg := orbitZ_shift hp (v-η/2) 1
    rw [show v-η/2 + ((1:ℕ):ℂ)*η = v+η/2 by push_cast;ring] at hg
    exact hg.symm
  simp only [orbitLambda,orbitEll,eval_mul,eval_sub,eval_C,h,orbitZ_plus hp,mul_sub,and_self]

end XXZ.Step60.Fusion

