import XXZ.PhaseThreePrimitiveTQTransfer

/-! Cusp24, matrix integrality. Match the normalization of
PhysicalTransferCoefficientOperators.normalizedMatrix in Lean 4.19.
For e^(2u) = q³Y the two weights have common denominator
e^u (1-q²), with numerators a = q³Y-q² and b = q(q³Y-1).
Use homogeneity of the double row directly in the t-polynomial. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37

variable {n : ℕ}

def atQ (q : ℚ) : Sq n ℤ[X] →+* Sq n ℚ :=
  (numeric q).mapMatrix

theorem atQ_smul (q : ℚ) (r : ℤ[X]) (A : Sq n ℤ[X]) :
    atQ q (r • A) = (numeric q r) • atQ q A := by
  apply Matrix.ext
  intro i j
  exact map_mul (numeric q) r (A i j)

@[simp] theorem numeric_X (q : ℚ) : numeric q X = q := by simp [numeric]

def weight {R : Type} [CommRing R] (L j : ℕ) (q : R) : R[X] :=
  (1 - C (q^4) * X^2) * (C (q^3)*X - C (q^2))^(2*L-j) *
    (C q * (C (q^3)*X-1))^j

theorem numeric_weight (L j k : ℕ) (q : ℚ) :
    numeric q ((weight L j (X : ℤ[X])).coeff k) = (weight L j q).coeff k := by
  rw [← coeff_map]
  simp [weight]

def charge (n k : ℕ) (q : ℚ) : Sq n ℚ :=
  (q^(3*(2*n)))⁻¹ • ∑ j ∈ range (2*(2*n)+1),
    (weight (2*n) j q).coeff k • op n j q

def numerator (n k : ℕ) : Sq n ℤ[X] :=
  ∑ j ∈ range (2*(2*n)+1),
    (weight (2*n) j (X : ℤ[X])).coeff k • integralOp n j

theorem charge_mem (n k : ℕ) (q : ℚ) :
    charge n k q ∈ transferAlgebra n (q+q⁻¹) := by
  apply Subalgebra.smul_mem
  apply Subalgebra.sum_mem
  intro j _
  apply Subalgebra.smul_mem
  exact Algebra.subset_adjoin (Set.mem_range_self j)

theorem numerator_map (n k : ℕ) {q : ℚ} (hq : q ≠ 0) :
    atQ q (numerator n k) = q^(5*(2*n)) • charge n k q := by
  have hp : q^(5*(2*n)) * (q^(3*(2*n)))⁻¹ = q^(2*(2*n)) := by
    rw [show 5*(2*n) = 2*(2*n)+3*(2*n) by omega, pow_add,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]
  rw [numerator, map_sum, charge, smul_smul, hp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [atQ_smul, numeric_weight]
  have h : atQ q (integralOp n j) = q^(2*(2*n)) • op n j q :=
    integralOp_map hq (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [h, smul_comm]

theorem eval_weight (L j : ℕ) {q y : ℚ} (h : q^3*y-q^2 ≠ 0) (hj : j ≤ 2*L) :
    (weight L j q).eval y =
      ((1-q^4*y^2)*(q^3*y-q^2)^(2*L)) * (q*(q^3*y-1)/(q^3*y-q^2))^j := by
  simp only [weight, eval_mul, eval_sub, eval_one, eval_C, eval_pow, eval_X, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hj, pow_add]
  simp only [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j h)]

theorem sum_weight (n : ℕ) {q y : ℚ} (h : q^3*y-q^2 ≠ 0) :
    (∑ j ∈ range (2*(2*n)+1), (weight (2*n) j q).eval y • op n j q) =
      ((1-q^4*y^2)*(q^3*y-q^2)^(2*(2*n))) •
        (transferPoly n).map (tr_ev (q+q⁻¹) (q*(q^3*y-1)/(q^3*y-q^2))) := by
  rw [← op_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [eval_weight _ _ h (Nat.le_of_lt_succ (mem_range.mp hj)), smul_smul]

theorem charge_zero (n : ℕ) {q : ℚ} (hq : q ≠ 0) :
    charge n 0 q = (2 : ℚ) • (1 : Sq n ℚ) := by
  have h : q^3 * 0 - q^2 ≠ 0 := by simp [hq]
  have hz : q*(q^3*0-1)/(q^3*0-q^2) = q⁻¹ := by field_simp; ring
  have hp : (-(q^2))^(2*(2*n)) = q^(4*(2*n)) := by
    rw [pow_mul, neg_sq, pow_mul q 4, show (q^2)^2 = q^4 by ring]
  unfold charge
  simp_rw [coeff_zero_eq_eval_zero]
  rw [sum_weight n h, hz, ← op_sum, op_sum_endpoint _ hq, smul_smul, smul_smul]
  simp only [mul_zero, zero_sub, hp, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul]
  congr 1
  rw [show 4*(2*n) = 3*(2*n)+(2*n) by omega, pow_add, inv_pow]
  field_simp

end XXZ.Step61.Fixed.Comparison
