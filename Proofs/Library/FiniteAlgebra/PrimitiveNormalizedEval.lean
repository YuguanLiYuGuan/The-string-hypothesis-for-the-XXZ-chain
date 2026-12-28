import XXZ.PhaseThreePrimitiveNormalized
import XXZ.PhaseThreePrimitiveCentered

/-! The normalized transfer entries at complex q. The specialization
is made directly on the integral numerators from the arithmetic proof. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 Step60.Free

variable {n : ℕ} {q : ℂ}

def opC (n j : ℕ) (q : ℂ) : Sq n ℂ :=
  (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) (q+q⁻¹))

theorem integralOp_mapC (hq : q ≠ 0) {j : ℕ} (hj : j ≤ 2*(2*n)) :
    specializeC q (integralOp n j) = q^(2*(2*n)) • opC n j q := by
  apply Matrix.ext
  intro s t
  have h := congrArg (fun P : ℚ[X][X] => P.coeff j)
    (transferOver_map (Int.castRingHom ℚ) s t)
  simp only [coeff_map, coe_mapRingHom] at h
  let P := (transferOver n ℤ s t).coeff j
  change P.map (Int.castRingHom ℚ) = transferCoeff n j s t at h
  have hd : P.natDegree ≤ 2*(2*n) := by
    have hh := (transferCoeff_natDegree_le n j s t).trans hj
    rwa [← h,natDegree_map_eq_of_injective (by exact Int.cast_injective)] at hh
  change (Comparison.lift (2*(2*n)) P).eval₂ (Int.castRingHom ℂ) q =
    q^(2*(2*n)) * (transferCoeff n j s t).eval₂ (algebraMap ℚ ℂ) (q+q⁻¹)
  rw [← eval_map, map_lift, lift_eval_complex (natDegree_map_le.trans hd) hq,
    eval_map, ← h, eval₂_map]
  rw [show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
    Subsingleton.elim _ _]

theorem opC_sum (n : ℕ) (q z : ℂ) :
    (∑ j ∈ range (2*(2*n)+1), z^j • opC n j q) =
      (transferPoly n).map (tr_ev (q+q⁻¹) z) := by
  apply Matrix.ext
  intro s t
  rw [Matrix.map_apply, tr_ev_apply,
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (transfer_degree s t)), Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem normalizedCharge_eq (n k : ℕ) (hq : q ≠ 0) :
    normalizedCharge n q k = (q^(3*(2*n)))⁻¹ • ∑ j ∈ range (2*(2*n)+1),
      (weight (2*n) j q).coeff k • opC n j q := by
  have hp : q^(5*(2*n)) * (q^(3*(2*n)))⁻¹ = q^(2*(2*n)) := by
    rw [show 5*(2*n) = 2*(2*n)+3*(2*n) by omega, pow_add,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]
  apply smul_right_injective _ (pow_ne_zero (5*(2*n)) hq)
  dsimp only
  rw [← normalizedCharge_map n k hq, numerator, map_sum, smul_smul, hp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hw : numericC q ((weight (2*n) j (X : ℤ[X])).coeff k) =
      (weight (2*n) j q).coeff k := by
    rw [← coeff_map]
    simp [weight]
  rw [specializeC_smul, hw, integralOp_mapC hq (Nat.le_of_lt_succ (mem_range.mp hj)), smul_comm]

theorem eval_weightC (L j : ℕ) {q y : ℂ} (h : q^3*y-q^2 ≠ 0) (hj : j ≤ 2*L) :
    (weight L j q).eval y =
      ((1-q^4*y^2)*(q^3*y-q^2)^(2*L)) * (q*(q^3*y-1)/(q^3*y-q^2))^j := by
  simp only [weight, eval_mul, eval_sub, eval_one, eval_C, eval_pow, eval_X, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hj, pow_add]
  simp only [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j h)]

theorem sum_weightC (n : ℕ) {q y : ℂ} (h : q^3*y-q^2 ≠ 0) :
    (∑ j ∈ range (2*(2*n)+1), (weight (2*n) j q).eval y • opC n j q) =
      ((1-q^4*y^2)*(q^3*y-q^2)^(2*(2*n))) •
        (transferPoly n).map (tr_ev (q+q⁻¹) (q*(q^3*y-1)/(q^3*y-q^2))) := by
  rw [← opC_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [eval_weightC _ _ h (Nat.le_of_lt_succ (mem_range.mp hj)), smul_smul]

theorem weight_degreeC {L j : ℕ} (hj : j ≤ 2*L) (q : ℂ) :
    (weight L j q).natDegree ≤ 2*L+2 := by
  have h1 : (1 - C (q^4)*X^2).natDegree ≤ 2 := by
    exact (natDegree_sub_le ..).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)))
  have h2 : (C (q^3)*X - C (q^2)).natDegree ≤ 1 := by
    exact (natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le _ _).trans_eq natDegree_X) (by simp))
  have h3 : (C q * (C (q^3)*X-1)).natDegree ≤ 1 := by
    exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le _ _).trans_eq natDegree_X) (by simp)))
  unfold weight
  exact natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add h1 (natDegree_pow_le_of_le _ h2)))
    (natDegree_pow_le_of_le _ h3)).trans (by omega))

theorem S_eval (n : ℕ) {q y : ℂ} (hq : q ≠ 0) (h : q^3*y-q^2 ≠ 0) :
    S n q y =
      ((q^(3*(2*n)))⁻¹ * ((1-q^4*y^2)*(q^3*y-q^2)^(2*(2*n)))) •
        (transferPoly n).map (tr_ev (q+q⁻¹) (q*(q^3*y-1)/(q^3*y-q^2))) := by
  rw [← smul_smul, ← sum_weightC n h, Finset.smul_sum]
  simp only [S, normalizedCharge_eq _ _ hq, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le
    (weight_degreeC (Nat.le_of_lt_succ (mem_range.mp hj)) q)), Finset.sum_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_smul]
  congr 1
  ring

theorem normalizedCharge_zero (n : ℕ) (hq : q ≠ 0) :
    normalizedCharge n q 0 = (2 : ℂ) • (1 : Sq n ℂ) := by
  have h : q^3 * 0 - q^2 ≠ 0 := by simp [hq]
  have hx : (0 : ℂ)^2 = 1 - (q+q⁻¹)*q⁻¹ + (q⁻¹)^2 := by field_simp; ring
  have hz : q*(q^3*0-1)/(q^3*0-q^2) = q⁻¹ := by field_simp; ring
  have hp : (-(q^2))^(2*(2*n)) = q^(4*(2*n)) := by
    rw [pow_mul, neg_sq, pow_mul q 4, show (q^2)^2 = q^4 by ring]
  rw [normalizedCharge_eq n 0 hq]
  simp_rw [coeff_zero_eq_eval_zero]
  rw [sum_weightC n h, hz, tr_transferPoly_ev _ _ _ hx, Reduce.transfer_no_flip,
    smul_smul, smul_smul]
  simp only [mul_zero, zero_sub, hp, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul]
  congr 1
  rw [show 4*(2*n) = 3*(2*n)+(2*n) by omega, pow_add, inv_pow]
  field_simp

end XXZ.Step61.Fixed.Comparison
