import XXZ.PhaseThreePrimitiveTQIntegral

/-! Step 26 §3, the signed evaluations of the Baxter polynomial.
At j = 0 use the unnormalized sign q^(-n) A(-q), as in step 60 §1.
This is a finite sum of the first L+1 coefficients reconstructed by
the TQ recursion. No assertion about the higher coefficients is needed
for the denominator calculation. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Comparison

variable {n : ℕ} {q : ℚ}

def endpoint (n j : ℕ) : Sq n ℤ[X] :=
  ∑ i ∈ range (2*n+1), (cofactor n i (2*n) * (-(X^(j+1)))^i) • cleared n i

theorem endpoint_map (n j : ℕ) (h : Regular q) :
    atQ q (endpoint n j) = numeric q (denominator n (2*n)) •
      ∑ i ∈ range (2*n+1), (-(q^(j+1)))^i • coefficient n q i := by
  rw [endpoint, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he := congrArg (numeric q) (cofactor_mul (n := n) (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [map_mul] at he
  rw [atQ_smul, cleared_map _ _ h, map_mul, map_pow, map_neg, map_pow, numeric_X,
    smul_smul, smul_smul, mul_right_comm, he]

theorem endpoint_matches (j : ℕ) (h : Regular q) {B : ℕ → Sq n ℚ}
    (rows : MatchesThrough q B (2*n)) :
    atQ q (endpoint n j) = numeric q (denominator n (2*n)) •
      ∑ i ∈ range (2*n+1), (-(q^(j+1)))^i • B i := by
  rw [endpoint_map _ _ h]
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro i hi
  rw [rows.eq h i (Nat.le_of_lt_succ (mem_range.mp hi))]

def globalDen (n : ℕ) : ℤ[X] := X^n * denominator n (2*n)

theorem globalDen_trailing (n : ℕ) : (globalDen n).trailingCoeff = 1 := by
  rw [globalDen, trailingCoeff_mul, trailingCoeff_X_pow, one_mul, denominator_trailing]

theorem globalSign_matches (h : Regular q) {B : ℕ → Sq n ℚ} (rows : MatchesThrough q B (2*n)) :
    atQ q (endpoint n 0) = numeric q (globalDen n) •
      ((q^n)⁻¹ • ∑ i ∈ range (2*n+1), (-q)^i • B i) := by
  rw [endpoint_matches 0 h rows, globalDen, map_mul, map_pow, numeric_X, smul_smul,
    mul_comm (q^n), mul_assoc, mul_inv_cancel₀ (pow_ne_zero n h.1), mul_one]
  simp

/-- Products and integral polynomial linear combinations can be checked
inside this subalgebra before choosing the comparison family. -/
def integralTests (n : ℕ) : Subalgebra ℤ[X] (Sq n ℤ[X]) where
  carrier := {A | ∀ q : ℚ, Regular q → atQ q A ∈ transferAlgebra n (q+q⁻¹)}
  add_mem' := by
    intro A B hA hB q hq
    rw [map_add]
    exact add_mem (hA q hq) (hB q hq)
  mul_mem' := by
    intro A B hA hB q hq
    rw [map_mul]
    exact mul_mem (hA q hq) (hB q hq)
  algebraMap_mem' := by
    intro p q _
    rw [Algebra.algebraMap_eq_smul_one, atQ_smul, map_one]
    exact Subalgebra.smul_mem _ (one_mem _) _

theorem numerator_test (n k : ℕ) : numerator n k ∈ integralTests n := by
  intro q hq
  rw [numerator_map _ _ hq.1]
  exact Subalgebra.smul_mem _ (charge_mem _ _ _) _

theorem cleared_test (n k : ℕ) : cleared n k ∈ integralTests n :=
  fun _ h => cleared_mem _ _ h

theorem endpoint_test (n j : ℕ) : endpoint n j ∈ integralTests n := by
  apply Subalgebra.sum_mem
  exact fun i _ => Subalgebra.smul_mem _ (cleared_test n i) _

theorem tests_of_mem {B : Family n} (h : ∀ j, B j ∈ integralTests n) : Tests B := by
  filter_upwards [eventually_regular] with q hq j
  exact h j q hq

end XXZ.Step61.Fixed.Comparison
