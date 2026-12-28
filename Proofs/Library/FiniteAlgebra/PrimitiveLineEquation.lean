import XXZ.PhaseThreePrimitiveNormalizedEval

/-! Coefficients of the equation on a single line. Compare the
coefficient products in the earlier PhysicalBaxterResidual.lean.
We keep the unnormalized constant coefficient of Q until uniqueness
has been established. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Comparison
open Step33

variable {n : ℕ} {q : ℂ} {Q : ℂ[X]} {v : Word n → ℂ}

def action (q : ℂ) (v : Word n → ℂ) (s : Word n) : ℂ[X] :=
  ∑ k ∈ range (2*(2*n)+2+1), C ((normalizedCharge n q k *ᵥ v) s) * X^k

theorem action_eval (q y : ℂ) (v : Word n → ℂ) (s : Word n) :
    (action q v s).eval y = (S n q y *ᵥ v) s := by
  rw [action,eval_finsetSum,S,sum_mulVec,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,smul_mulVec,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem action_coeff (q : ℂ) (v : Word n → ℂ) (s : Word n) {k : ℕ} (hk : k ≤ 2*n) :
    (action q v s).coeff k = (normalizedCharge n q k *ᵥ v) s := by
  rw [action, finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hj), mul_zero]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

def residual (q : ℂ) (v : Word n → ℂ) (Q : ℂ[X]) (s : Word n) : ℂ[X] :=
  Q.comp (C (q^2)*X) * action q v s -
    (Q * leftFactor (2*n) q + Q.comp (C (q^4)*X) * rightFactor (2*n) q) * C (v s)

theorem residual_eval (q y : ℂ) (v : Word n → ℂ) (Q : ℂ[X]) (s : Word n) :
    (residual q v Q s).eval y =
      Q.eval (q^2*y) * (S n q y *ᵥ v) s -
      ((leftFactor (2*n) q).eval y * Q.eval y +
        (rightFactor (2*n) q).eval y * Q.eval (q^4*y)) * v s := by
  simp only [residual,eval_sub,eval_mul,eval_add,eval_C,eval_comp,eval_X,action_eval]
  ring

private theorem coeff_product (P Q : ℂ[X]) (k : ℕ) :
    (P*Q).coeff k = ∑ i : Fin (k+1), P.coeff i.val * Q.coeff (k-i.val) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * Q.coeff j), Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.mem_range.mp hj]

theorem residual_coeff (q : ℂ) (v : Word n → ℂ) (Q : ℂ[X]) (s : Word n)
    {k : ℕ} (hk : k ≤ 2*n) :
    (residual q v Q s).coeff k =
      (∑ i : Fin (k+1), Q.coeff i.val • (normalizedTerm n q k i *ᵥ v)) s := by
  rw [residual,coeff_sub,coeff_mul_C,coeff_add,coeff_product,coeff_product,coeff_product,
    ← Finset.sum_add_distrib,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_C_mul_X_coeff,comp_C_mul_X_coeff,action_coeff _ _ _ (by omega)]
  simp only [normalizedTerm,scalar,sub_mulVec,smul_mulVec,one_mulVec,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul]
  ring

theorem normalizedTerm_diagonal (n : ℕ) (hq : q ≠ 0) (k : ℕ) :
    normalizedTerm n q k k = -(pivot q k) • 1 := by
  have hp : (q^4)^k = ((q^2)^k)^2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    omega
  simp only [normalizedTerm,Nat.sub_self,normalizedCharge_zero n hq,smul_smul,
    scalar,leftFactor,rightFactor,coeff_zero_eq_eval_zero,eval_mul,eval_pow,
    eval_add,eval_sub,eval_one,eval_C,eval_X,mul_zero,one_pow,add_zero,sub_zero,mul_one,
    ← sub_smul,hp]
  congr 1
  unfold pivot
  ring

theorem residual_rec (hq : q ≠ 0) (he : ∀ s, residual q v Q s = 0)
    {k : ℕ} (hk : k ≤ 2*n) :
    ∑ i : Fin k, Q.coeff i.val • (normalizedTerm n q k i *ᵥ v) =
      pivot q k • Q.coeff k • v := by
  have hz : ∑ i : Fin (k+1), Q.coeff i.val • (normalizedTerm n q k i *ᵥ v) = 0 := by
    funext s
    rw [← residual_coeff _ _ _ _ hk,he,coeff_zero]
    rfl
  rw [Fin.sum_univ_castSucc] at hz
  simp only [Fin.val_last, Fin.val_castSucc,normalizedTerm_diagonal n hq] at hz
  rw [smul_mulVec,one_mulVec,neg_smul,smul_neg,← sub_eq_add_neg] at hz
  rw [smul_comm (pivot q k)]
  exact sub_eq_zero.mp hz

theorem reconstructed_eigen (hq : q ≠ 0) (h : ‖q‖ < 1)
    (he : ∀ s, residual q v Q s = 0) {k : ℕ} (hk : k ≤ 2*n) :
    Q.coeff 0 • (normalizedBaxter n q k *ᵥ v) = Q.coeff k • v := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [normalizedBaxter_zero,one_mulVec]
    | succ j =>
      apply smul_right_injective _ (pivot_ne_complex h (Nat.succ_pos j))
      dsimp only
      rw [smul_comm (pivot _ _),← smul_mulVec,normalizedBaxter_rec _ _ hq h,
        sum_mulVec,Finset.smul_sum,← residual_rec hq he hk]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mulVec_mulVec,← mulVec_smul,ih i.val i.isLt (by omega),mulVec_smul]

theorem residual_constant_ne (hq : q ≠ 0) (h : ‖q‖ < 1)
    (he : ∀ s, residual q v Q s = 0) (hv : v ≠ 0)
    (hQ : Q ≠ 0) (hd : Q.natDegree ≤ 2*n) : Q.coeff 0 ≠ 0 := by
  intro hz
  have hm := reconstructed_eigen hq h he hd
  rw [hz,zero_smul,coeff_natDegree] at hm
  exact leadingCoeff_ne_zero.mpr hQ ((smul_eq_zero.mp hm.symm).resolve_right hv)

end XXZ.Step61.Fixed.Comparison
