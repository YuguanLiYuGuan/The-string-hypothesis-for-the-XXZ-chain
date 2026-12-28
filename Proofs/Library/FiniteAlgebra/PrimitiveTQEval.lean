import XXZ.PhaseThreePrimitiveTQCharge

/-! Cusp24, matrix integrality. Evaluation of the cleared coefficients
recovers the actual transfer polynomial with the physical normalization
S(Y) of physical_baxter_necessity_from_site_inversion. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37

theorem weight_degree {L j : ℕ} (hj : j ≤ 2*L) (q : ℚ) :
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

theorem charge_degree (n : ℕ) (q : ℚ) {k : ℕ} (hk : 2*(2*n)+2 < k) :
    charge n k q = 0 := by
  unfold charge
  rw [Finset.sum_eq_zero, smul_zero]
  intro j hj
  rw [coeff_eq_zero_of_natDegree_lt
    ((weight_degree (Nat.le_of_lt_succ (mem_range.mp hj)) q).trans_lt hk), zero_smul]

theorem charge_eval (n : ℕ) {q y : ℚ} (h : q^3*y-q^2 ≠ 0) :
    (∑ k ∈ range (2*(2*n)+2+1), y^k • charge n k q) =
      ((q^(3*(2*n)))⁻¹ * ((1-q^4*y^2)*(q^3*y-q^2)^(2*(2*n)))) •
        (transferPoly n).map (tr_ev (q+q⁻¹) (q*(q^3*y-1)/(q^3*y-q^2))) := by
  rw [← smul_smul, ← sum_weight n h, Finset.smul_sum]
  simp only [charge, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le
    (weight_degree (Nat.le_of_lt_succ (mem_range.mp hj)) q)), Finset.sum_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_smul]
  congr 1
  ring

end XXZ.Step61.Fixed.Comparison
