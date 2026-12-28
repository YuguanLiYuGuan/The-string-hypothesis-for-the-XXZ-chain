import XXZ.PhaseThreeOrbitLocal
import XXZ.PhaseThreeCenterPolynomial

/-! Step 61, §3. A rational derivative cannot have just the required simple
pole. We compare highest coefficients after subtracting a constant. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Orbit
variable {A B : ℂ[X]} {c t : ℂ}

theorem xder_degree (A : ℂ[X]) : (X * derivative A).natDegree ≤ A.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [Auxiliary.log_deriv_coeff,coeff_eq_zero_of_natDegree_lt hi,zero_mul]

theorem xwronskian_coeff (A B : ℂ[X]) :
    (X * wronskian B A).coeff (A.natDegree + B.natDegree) =
    (↑A.natDegree - ↑B.natDegree : ℂ) * A.leadingCoeff * B.leadingCoeff := by
  rw [show X * wronskian B A = (X * derivative A) * B - A * (X * derivative B) by
      unfold wronskian; ring,coeff_sub,
      coeff_mul_add_eq_of_natDegree_le (xder_degree A) le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl (xder_degree B),
      Auxiliary.log_deriv_coeff,Auxiliary.log_deriv_coeff,coeff_natDegree,coeff_natDegree]
  ring

theorem wronskian_degrees (ha : A ≠ 0) (hb : B ≠ 0)
    (h : (X - C c) * wronskian B A = C t * B^2) : A.natDegree = B.natDegree := by
  by_contra hne
  have hw : wronskian B A ≠ 0 := by
    intro hw
    have hf := xwronskian_coeff A B
    rw [hw,mul_zero,coeff_zero] at hf
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne))
      (leadingCoeff_ne_zero.mpr ha)) (leadingCoeff_ne_zero.mpr hb)) hf.symm
  have hd : (wronskian B A).natDegree + 1 = A.natDegree + B.natDegree := by
    have hx : (X * wronskian B A).coeff (A.natDegree + B.natDegree) ≠ 0 := by
      rw [xwronskian_coeff]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne))
        (leadingCoeff_ne_zero.mpr ha)) (leadingCoeff_ne_zero.mpr hb)
    have hhi := natDegree_wronskian_lt_add hw
    have hlo := le_natDegree_of_ne_zero hx
    rw [natDegree_X_mul hw] at hlo
    omega
  have ht : t ≠ 0 := by
    intro ht
    rw [ht,map_zero,zero_mul] at h
    exact mul_ne_zero (X_sub_C_ne_zero _) hw h
  have he := congrArg natDegree h
  rw [natDegree_mul (X_sub_C_ne_zero _) hw,natDegree_X_sub_C,natDegree_C_mul ht,
    natDegree_pow] at he
  omega

theorem simple_pole (hb : B ≠ 0)
    (h : (X - C c) * wronskian B A = C t * B^2) :
    t = 0 ∧ ∃ w : ℂ, A = C w * B := by
  let w := A.coeff B.natDegree / B.leadingCoeff
  let F := A - C w * B
  have hF : wronskian B F = wronskian B A := by
    simp only [wronskian,F,map_sub,derivative_C_mul]
    ring
  have hz : F = 0 := by
    by_contra hf
    rw [← hF] at h
    have he := wronskian_degrees hf hb h
    apply leadingCoeff_ne_zero.mpr hf
    rw [← coeff_natDegree,he]
    unfold F w
    rw [coeff_sub,coeff_C_mul,coeff_natDegree,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hb),sub_self]
  refine ⟨?_,w,sub_eq_zero.mp hz⟩
  rw [← hF,hz,wronskian_zero_right,mul_zero] at h
  exact C_injective ((mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ hb) |>.trans
    (map_zero (C : ℂ →+* ℂ[X])).symm)

end XXZ.Step61.Orbit

