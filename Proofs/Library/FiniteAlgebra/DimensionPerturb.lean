import XXZ.PhaseThreeDimensionField
import XXZ.PhaseThreeDimensionRank
import XXZ.PhaseThreePeriodDense

/-! Step 61 §4.1. Perturbations in the monic coefficient space of C. -/
noncomputable section
open Polynomial Complex Finset Module
namespace XXZ.Step61.Dimension
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k : ℕ} {R P : ℂ[X]} {u a : ℂ}

theorem Φ_mono (m d : ℕ) (u : ℂ) (R : ℂ[X]) (h : P.natDegree < n) :
    Φ m d R P u = ∑ i : Fin n, P.coeff i.val * Φ m d R (X^i.val) u := by
  simp only [Φ,avg,eval_eq_sum_range' h,eval_pow,eval_X,Finset.sum_div,mul_sum]
  rw [sum_comm,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

theorem den_degree (m d : ℕ) (hm : R.Monic) :
    (den m d R).natDegree = 1+2*R.natDegree := by
  have h := Limit.prod_degree (angle d m) hm rfl
  have e : (1+X : ℂ[X]).natDegree = 1 := by
    rw [add_comm,← C_1,natDegree_X_add_C]
  rw [den,natDegree_mul (by intro h';rw [h',natDegree_zero] at e;omega) h.1.ne_zero,e,h.2]

theorem ell_degree (hm : 0 < m) (d : ℕ) : (orbitEll m d).natDegree = m := by
  rw [orbitEll,natDegree_C_mul (by simp),natDegree_sub_C,(orbitZ_monic hm).2]

def shiftPoly (m d : ℕ) (R : ℂ[X]) (i : ℕ) :=
  C ((-1:ℂ)^d) * den m d R * orbitB m * orbitEll m d ^ i

theorem shift_degree (hm : 0 < m) (hR : R.Monic) (h : R.natDegree + k*m = n)
    (i : ℕ) (hi : i+1 < 2*k) : (shiftPoly m d R i).natDegree < 2*n := by
  have hb := natDegree_derivative_le (orbitZ m)
  rw [orbit_derivative,natDegree_C_mul (by exact_mod_cast hm.ne'),(orbitZ_monic hm).2] at hb
  have hh := Nat.mul_le_mul_right m (show i+2 ≤ 2*k by omega)
  rw [Nat.add_mul, Nat.mul_assoc] at hh
  unfold shiftPoly
  apply lt_of_le_of_lt (natDegree_mul_le)
  rw [natDegree_pow,ell_degree hm]
  apply lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le (i*m))
  rw [natDegree_C_mul (by simp),den_degree _ _ hR]
  omega

theorem shift_eval (hm : 0 < m) (hd : d.Coprime m) (h : Good m d R u) (i : ℕ) :
    Φ m d R (shiftPoly m d R i) u = (orbitEll m d).eval (s u) ^ (i+1) := by
  have hl : ∀ j : Fin m, (orbitZ m).eval (s (u+(j.val:ℂ)*angle d m)) =
      (orbitZ m).eval (s u) := fun _ => orbitZ_shift (angle_eq hm d) u _
  have hj := orbit_nodes (angle_re d m) (angle_regular hm hd) h.1
  have he := orbit_slope hm hj hl
  have ht : avg m (angle d m) u (shiftPoly m d R i) R =
      (-1:ℂ)^d * (orbitEll m d).eval (s u)^i := by
    have hf := congrArg (fun t : ℂ => ((-1:ℂ)^d * (orbitEll m d).eval (s u)^i)*t) he
    rw [mul_one] at hf
    rw [avg_den,←hf,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hn := den_ne h j
    simp only [shiftPoly,eval_mul,eval_C,eval_pow,shifted_ell (angle_eq hm d)]
    rw [← mul_div_assoc]
    generalize (den m d R).eval (s (u+(j.val:ℂ)*angle d m)) = b at *
    simp only [div_eq_mul_inv,mul_inv]
    field_simp
  rw [Φ,ht,pow_succ]
  simp only [orbitEll,eval_mul,eval_C,eval_sub]
  ring

end XXZ.Step61.Dimension

