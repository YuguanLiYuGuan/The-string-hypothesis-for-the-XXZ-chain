import XXZ.PhaseThreePrimitiveTQEndpoint
import XXZ.PhaseThreePrimitiveTQEval

/-! The reciprocal operator equation in the real regime. This uses
the same integral polynomial numerators as the arithmetic comparison
and the normalization of PhysicalBaxterOperatorRecursion. -/

noncomputable section
open Polynomial Matrix Complex Finset
namespace XXZ.Step61.Fixed.Comparison
open Step33

variable {n : ℕ} {q : ℂ}

def numericC (q : ℂ) : ℤ[X] →+* ℂ :=
  eval₂RingHom (Int.castRingHom ℂ) q

def specializeC (q : ℂ) : Sq n ℤ[X] →+* Sq n ℂ :=
  (numericC q).mapMatrix

theorem specializeC_smul (q : ℂ) (r : ℤ[X]) (A : Sq n ℤ[X]) :
    specializeC q (r • A) = (numericC q r) • specializeC q A := by
  apply Matrix.ext
  intro i j
  exact map_mul (numericC q) r (A i j)

@[simp] theorem numericC_X (q : ℂ) : numericC q X = q := by simp [numericC]

def normalizedCharge (n : ℕ) (q : ℂ) (k : ℕ) : Sq n ℂ :=
  (q^(5*(2*n)))⁻¹ • specializeC q (numerator n k)

def normalizedBaxter (n : ℕ) (q : ℂ) (k : ℕ) : Sq n ℂ :=
  (numericC q (denominator n k))⁻¹ • specializeC q (cleared n k)

def S (n : ℕ) (q Y : ℂ) : Sq n ℂ :=
  ∑ k ∈ range (2*(2*n)+2+1), Y^k • normalizedCharge n q k

def A (n : ℕ) (q Y : ℂ) : Sq n ℂ :=
  ∑ k ∈ range (2*n+1), Y^k • normalizedBaxter n q k

def FullEquation (n : ℕ) (q : ℂ) : Prop :=
  normalizedBaxter n q 0 = 1 ∧
    (∀ i ≤ 2*n, normalizedBaxter n q (2*n-i) = normalizedBaxter n q i) ∧
    ∀ Y : ℂ, S n q Y * A n q (q^2*Y) =
      (leftFactor (2*n) q).eval Y • A n q Y +
      (rightFactor (2*n) q).eval Y • A n q (q^4*Y)

theorem normalizedBaxter_zero (n : ℕ) (q : ℂ) : normalizedBaxter n q 0 = 1 := by
  rw [normalizedBaxter, cleared]
  simp [denominator]

theorem pivot_ne_complex (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    pivot q k ≠ 0 := by
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  intro he
  have hz := congrArg norm he
  rw [norm_one, ← pow_mul, norm_pow] at hz
  exact (pow_lt_one₀ (norm_nonneg q) hq (show 2*k ≠ 0 by omega)).ne hz.symm

@[simp] theorem numericC_denStep (n j : ℕ) (q : ℂ) :
    numericC q (denStep n j) = q^(5*(2*n)) * pivot q (j+1) := by
  simp [denStep, pivot]

theorem denominator_ne_complex (n k : ℕ) (hq : q ≠ 0) (h : ‖q‖ < 1) :
    numericC q (denominator n k) ≠ 0 := by
  rw [denominator, map_prod]
  apply prod_ne_zero_iff.mpr
  intro j _
  rw [numericC_denStep]
  exact mul_ne_zero (pow_ne_zero _ hq) (pivot_ne_complex h (Nat.succ_pos j))

theorem normalizedBaxter_map (n k : ℕ) (hq : q ≠ 0) (h : ‖q‖ < 1) :
    specializeC q (cleared n k) = numericC q (denominator n k) • normalizedBaxter n q k := by
  rw [normalizedBaxter, smul_inv_smul₀ (denominator_ne_complex n k hq h)]

theorem normalizedCharge_map (n k : ℕ) (hq : q ≠ 0) :
    specializeC q (numerator n k) = q^(5*(2*n)) • normalizedCharge n q k := by
  rw [normalizedCharge, smul_inv_smul₀ (pow_ne_zero _ hq)]

def normalizedTerm (n : ℕ) (q : ℂ) (k i : ℕ) : Sq n ℂ :=
  ((q^2)^i) • normalizedCharge n q (k-i) - scalar (2*n) q k i • 1

theorem normalizedTerm_map (n k i : ℕ) (hq : q ≠ 0) :
    specializeC q (integralTerm n k i) = q^(5*(2*n)) • normalizedTerm n q k i := by
  have hs : numericC q (scalar (2*n) X k i) = scalar (2*n) q k i := by
    simp only [scalar, map_add, map_mul, map_pow, numericC_X, ← coeff_map]
    simp [leftFactor,rightFactor]
  rw [integralTerm, map_sub, specializeC_smul, specializeC_smul, map_one,
    normalizedCharge_map n _ hq, map_mul, map_pow, map_pow, map_pow, numericC_X,
    hs, normalizedTerm, smul_sub, smul_smul, smul_smul, smul_smul, mul_comm ((q^2)^i)]

theorem normalizedBaxter_rec (n j : ℕ) (hq : q ≠ 0) (h : ‖q‖ < 1) :
    pivot q (j+1) • normalizedBaxter n q (j+1) =
      ∑ i : Fin (j+1), normalizedTerm n q (j+1) i * normalizedBaxter n q i := by
  have e := normalizedBaxter_map n (j+1) hq h
  rw [cleared, map_sum, denominator_succ, map_mul, numericC_denStep, ← mul_assoc] at e
  apply smul_right_injective _ (mul_ne_zero (denominator_ne_complex n j hq h)
    (pow_ne_zero (5*(2*n)) hq))
  dsimp only
  rw [smul_smul, ← e, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [specializeC_smul, map_mul, normalizedBaxter_map n _ hq h, normalizedTerm_map _ _ _ hq,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  have he := congrArg (numericC q) (cofactor_mul (n := n) (Nat.le_of_lt_succ i.isLt))
  rw [map_mul] at he
  rw [mul_assoc, mul_comm (q^(5*(2*n))), ← mul_assoc, he]

end XXZ.Step61.Fixed.Comparison
