import XXZ.PhaseThreePrimitiveRealLine
import XXZ.PhaseThreePrimitiveLift

/-! Change of variable on a Baxter line. In the convention of the
homogeneous minors the polynomial is in sinh²(v), so for w = exp(2v)
the substitution is (w+w⁻¹−2)/4. Pad by w^n before imposing the
constant-one normalization. Compare PhysicalHalfFillingBaxter.lean
in the earlier project, where the input variable was cosh(2v). -/

noncomputable section
open Polynomial Complex Finset Filter
namespace XXZ.Step61.Fixed.Comparison
open Step37.FcWronskian

variable {n : ℕ} {P : ℂ[X]} {w : ℂ}

private def translateS : ℂ[X] := C (4:ℂ)⁻¹ * (X - C 2)

private theorem translateS_degree : translateS.natDegree = 1 := by
  rw [translateS, natDegree_C_mul (by norm_num : (4 : ℂ)⁻¹ ≠ 0), natDegree_X_sub_C]

private theorem comp_degree (h : P.natDegree ≤ n) :
    (P.comp translateS).natDegree ≤ n := by
  rwa [natDegree_comp, translateS_degree, mul_one]

def centered (n : ℕ) (P : ℂ[X]) := Comparison.lift n (P.comp translateS)

theorem centered_ne (hp : P ≠ 0) (h : P.natDegree ≤ n) : centered n P ≠ 0 := by
  apply lift_ne_zero (comp_degree h)
  intro hz
  have he := ((comp_eq_zero_iff.mp hz).resolve_left hp).2
  have hd := congrArg Polynomial.natDegree he
  rw [translateS_degree, natDegree_C] at hd
  contradiction

theorem centered_degree (n : ℕ) (P : ℂ[X]) : (centered n P).natDegree ≤ 2*n := by
  unfold centered lift
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have h2 : (1 + X^2 : ℂ[X]).natDegree ≤ 2 :=
    (natDegree_add_le ..).trans (max_le (by simp) (natDegree_X_pow_le _))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_X_pow_le _) ((natDegree_mul_C_le _ _).trans
    (natDegree_pow_le_of_le _ h2))).trans
  omega

theorem lift_eval_complex (h : P.natDegree ≤ n) (hw : w ≠ 0) :
    (Comparison.lift n P).eval w = w^n * P.eval (w+w⁻¹) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), Finset.mul_sum, lift, eval_finsetSum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : 1+w^2 = w*(w+w⁻¹) := by field_simp; ring
  simp only [eval_mul, eval_pow, eval_X, eval_add, eval_one, eval_C, he, mul_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hj', pow_add]
  ring

theorem centered_eval (h : P.natDegree ≤ n) (hw : w ≠ 0) :
    (centered n P).eval w = w^n * P.eval ((w+w⁻¹-2)/4) := by
  rw [centered, lift_eval_complex (comp_degree h) hw, eval_comp, translateS,
    eval_mul, eval_sub, eval_X, eval_C, eval_C, div_eq_mul_inv, mul_comm (4:ℂ)⁻¹]

theorem centered_reciprocal (h : P.natDegree ≤ n) (hw : w ≠ 0) :
    (centered n P).eval w = w^(2*n) * (centered n P).eval w⁻¹ := by
  rw [centered_eval h hw, centered_eval h (inv_ne_zero hw), inv_inv, add_comm w⁻¹,
    ← mul_assoc, pow_mul, ← mul_pow, show w^2*w⁻¹ = w by field_simp]

theorem centered_coeff (h : P.natDegree ≤ n) {i : ℕ} (hi : i ≤ 2*n) :
    (centered n P).coeff (2*n-i) = (centered n P).coeff i := by
  have hr : reflect (2*n) (centered n P) = centered n P := by
    apply eq_of_infinite_eval_eq
    apply frequently_cofinite_iff_infinite.mp
    apply Filter.Eventually.frequently
    filter_upwards [eventually_cofinite_ne (0:ℂ)] with z hz
    let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
    have he := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ (2*n) _ (centered_degree n P)
    simp only [invOf_eq_inv, inv_inv, eval₂_id] at he
    rw [centered_reciprocal h (inv_ne_zero hz), inv_inv, mul_comm (z⁻¹ ^ (2*n))] at he
    exact mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero hz)) he
  rw [← revAt_le hi, ← coeff_reflect, hr]

theorem centered_exp (h : P.natDegree ≤ n) (v : ℂ) :
    (centered n P).eval (exp (2*v)) = (exp (2*v))^n * P.eval (s v) := by
  have he : (exp (2*v)+(exp (2*v))⁻¹-2)/4 = s v := by
    rw [two_mul,exp_add,s,Complex.sinh,exp_neg]
    field_simp [exp_ne_zero]
    ring
  rw [centered_eval h (exp_ne_zero _), he]

end XXZ.Step61.Fixed.Comparison
