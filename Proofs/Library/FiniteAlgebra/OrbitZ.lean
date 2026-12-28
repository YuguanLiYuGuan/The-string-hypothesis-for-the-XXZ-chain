import XXZ.PhaseThreePairs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! Step 60 finitebranch §1, polynomial Z in the convention y = sinh²(v). -/
noncomputable section
open Polynomial Complex
open scoped Real
namespace XXZ.Step60.Fusion
open Step37 FcWronskian

def orbitZ (m : ℕ) : ℂ[X] :=
  C (2/(4:ℂ)^m) * (Chebyshev.T ℂ (m : ℤ)).comp (1 + C 2 * X)

theorem orbitZ_eval (m : ℕ) (v : ℂ) :
    (orbitZ m).eval (s v) = 2/(4:ℂ)^m * cosh (m*(2*v)) := by
  have h : 1+2*s v = cosh (2*v) := by
    rw [cosh_two_mul,s]
    linear_combination -(cosh_sq_sub_sinh_sq v)
  simp only [orbitZ,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_one,h,
    Chebyshev.T_complex_cosh,Int.cast_natCast]

theorem orbitZ_monic {m : ℕ} (hm : 0 < m) :
    (orbitZ m).Monic ∧ (orbitZ m).natDegree = m := by
  have hx := degree_C_lt_degree_C_mul_X (R := ℂ) (b := 1) (a := 2) (by norm_num)
  have hd : (1+C 2 * X : ℂ[X]).natDegree = 1 := by
    rw [← C_1, natDegree_add_eq_right_of_degree_lt hx,natDegree_C_mul (by norm_num),natDegree_X]
  have hl : (1+C 2 * X : ℂ[X]).leadingCoeff = 2 := by
    rw [← C_1,leadingCoeff_add_of_degree_lt hx,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one]
  unfold orbitZ
  constructor
  · change leadingCoeff _ = 1
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp (by omega),
      Chebyshev.leadingCoeff_T,Chebyshev.natDegree_T,hl,Int.natAbs_natCast]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_sub_one,show (4:ℂ)=2*2 by norm_num,mul_pow,pow_succ]
    field_simp
  · rw [natDegree_C_mul (div_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))),natDegree_comp,hd,
      Chebyshev.natDegree_T,Int.natAbs_natCast,mul_one]

theorem orbitZ_plus {m r : ℕ} {η : ℂ} (hp : (m:ℂ)*η = (r:ℂ)*π*I) (v : ℂ) :
    (orbitZ m).eval (s (v+η/2)) = (-1:ℂ)^r * (orbitZ m).eval (s v) := by
  have h (i : ℕ) (z : ℂ) : cosh (z+(i:ℂ)*π*I) = (-1:ℂ)^i*cosh z := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show z+((i+1:ℕ):ℂ)*π*I=z+(i:ℂ)*π*I+π*I by push_cast;ring,
        cosh_add_pi_mul_I,ih,pow_succ]
      ring
  rw [orbitZ_eval,orbitZ_eval,show (m:ℂ)*(2*(v+η/2)) = m*(2*v)+(r:ℂ)*π*I by
    rw [← hp]; ring,h]
  ring

theorem orbitZ_shift {m r : ℕ} {η : ℂ} (hp : (m:ℂ)*η = (r:ℂ)*π*I)
    (v : ℂ) (i : ℕ) :
    (orbitZ m).eval (s (v+(i:ℂ)*η)) = (orbitZ m).eval (s v) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show v+((i+1:ℕ):ℂ)*η=v+(i:ℂ)*η+η/2+η/2 by push_cast;ring,
      orbitZ_plus hp,orbitZ_plus hp,ih,← mul_assoc,← sq,← pow_mul,mul_comm r 2,pow_mul]
    norm_num

end XXZ.Step60.Fusion

