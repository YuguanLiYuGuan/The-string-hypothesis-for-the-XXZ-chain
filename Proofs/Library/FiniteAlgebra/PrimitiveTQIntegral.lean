import XXZ.PhaseThreePrimitiveTQCoefficient

/-! Step 26 §3 and cusp24, matrix integrality. At step k the denominator
is the product of q^(5L) (1-q^(2h))² over 1 ≤ h ≤ k. The numerator
recursion only adds and multiplies integral polynomial matrices. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Comparison

variable {q : ℚ} {n : ℕ}

def denStep (n j : ℕ) : ℤ[X] :=
  X^(5*(2*n)) * pivot (X : ℤ[X]) (j+1)

def denominator (n k : ℕ) : ℤ[X] := ∏ j ∈ range k, denStep n j

def cofactor (n i k : ℕ) : ℤ[X] := ∏ j ∈ Ico i k, denStep n j

theorem cofactor_mul {i k : ℕ} (hik : i ≤ k) :
    cofactor n i k * denominator n i = denominator n k := by
  rw [mul_comm]
  exact prod_range_mul_prod_Ico (denStep n) hik

theorem denominator_succ (n k : ℕ) :
    denominator n (k+1) = denominator n k * denStep n k :=
  prod_range_succ _ _

theorem denominator_trailing (n k : ℕ) :
    (denominator n k).trailingCoeff = 1 := by
  induction k with
  | zero => simpa only [denominator, range_zero, prod_empty, pow_zero] using
      (trailingCoeff_X_pow (R := ℤ) 0)
  | succ k ih =>
    have hv : (pivot (X : ℤ[X]) (k+1)).coeff 0 = 1 := by
      simp [pivot,coeff_zero_eq_eval_zero]
    rw [denominator_succ, trailingCoeff_mul, ih, one_mul, denStep, trailingCoeff_mul,
      trailingCoeff_X_pow, one_mul, trailingCoeff_eq_coeff_zero (hv ▸ one_ne_zero), hv]

@[simp] theorem numeric_denStep (n j : ℕ) (q : ℚ) :
    numeric q (denStep n j) = q^(5*(2*n)) * pivot q (j+1) := by
  simp [denStep, pivot]

theorem Regular.denominator_ne (h : Regular q) (n k : ℕ) :
    numeric q (denominator n k) ≠ 0 := by
  rw [denominator, map_prod]
  apply prod_ne_zero_iff.mpr
  intro j _
  rw [numeric_denStep]
  exact mul_ne_zero (pow_ne_zero _ h.1) (h.pivot_ne (Nat.succ_pos j))

theorem numeric_scalar (L k i : ℕ) (q : ℚ) :
    numeric q (scalar L X k i) = scalar L q k i := by
  simp only [scalar, map_add, map_mul, map_pow, numeric_X, ← coeff_map]
  simp [leftFactor,rightFactor]

def integralTerm (n k i : ℕ) : Sq n ℤ[X] :=
  ((X^2 : ℤ[X])^i) • numerator n (k-i) -
    ((X : ℤ[X])^(5*(2*n)) * scalar (2*n) X k i) • 1

theorem integralTerm_map (n k i : ℕ) (hq : q ≠ 0) :
    atQ q (integralTerm n k i) = q^(5*(2*n)) • term n q k i := by
  rw [integralTerm, map_sub, atQ_smul, atQ_smul, map_one, numerator_map n _ hq, map_mul,
    map_pow, map_pow, map_pow, numeric_X, numeric_scalar, term, smul_sub,
    smul_smul, smul_smul, smul_smul, mul_comm ((q^2)^i)]

def cleared (n k : ℕ) : Sq n ℤ[X] :=
  match k with
  | 0 => 1
  | j+1 => ∑ i : Fin (j+1), cofactor n i j •
      (integralTerm n (j+1) i * cleared n i)
termination_by k
decreasing_by exact i.isLt

theorem cleared_map (n k : ℕ) (h : Regular q) :
    atQ q (cleared n k) = numeric q (denominator n k) • coefficient n q k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [cleared, coefficient]; simp [denominator]
    | succ j =>
      rw [cleared, coefficient, map_sum, denominator_succ, map_mul, numeric_denStep, smul_smul,
        ← mul_assoc, mul_assoc _ (pivot q (j+1)), mul_inv_cancel₀ (h.pivot_ne (Nat.succ_pos j)),
        mul_one, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [atQ_smul, map_mul, ih i i.isLt, integralTerm_map _ _ _ h.1,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      have he := congrArg (numeric q) (cofactor_mul (n := n) (Nat.le_of_lt_succ i.isLt))
      rw [map_mul] at he
      rw [mul_assoc, mul_comm (q^(5*(2*n))), ← mul_assoc, he]

theorem cleared_mem (n k : ℕ) (h : Regular q) :
    atQ q (cleared n k) ∈ transferAlgebra n (q+q⁻¹) := by
  rw [cleared_map n k h]
  exact Subalgebra.smul_mem _ (coefficient_mem _ _ _) _

theorem cleared_matches {N : ℕ} (h : Regular q) {B : ℕ → Sq n ℚ}
    (rows : MatchesThrough q B N) {k : ℕ} (hk : k ≤ N) :
    atQ q (cleared n k) = numeric q (denominator n k) • B k := by
  rw [cleared_map n k h, rows.eq h k hk]

end XXZ.Step61.Fixed.Comparison
