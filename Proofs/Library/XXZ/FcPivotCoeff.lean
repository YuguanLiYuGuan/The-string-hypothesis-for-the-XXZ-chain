import XXZ.FcPivots
import XXZ.FcLeading
import Mathlib.Analysis.Complex.Trigonometric

/-! In the descending comparison in (F), the coefficient of T at degree j
contributes at degree n+j. Evaluation at the two shifted leading arguments
computes the determinant and its sign. -/
noncomputable section
open Polynomial
namespace XXZ.Step37.FcWronskian

private theorem divided_head_coeff {n j : ℕ} {z a : ℂ} {p q : ℂ[X] × ℂ[X]}
    (hp : Head z p j a) (hq : Head z q n 1) :
    ((1+X) * divided p q).coeff (n+j) =
      (X*p.1).coeff j * q.2.coeff n - p.2.coeff j * (X*q.1).coeff n := by
  have he : X * divided p q = X * p.1 * q.2 - p.2 * (X * q.1) := by
    unfold divided
    ring
  have hb : (X * divided p q).natDegree ≤ j+n := by
    rw [he]
    exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le hp.1 hq.2.1)
      (natDegree_mul_le_of_le hp.2.1 hq.1)).trans (le_of_eq (max_self _))
  have hl : (divided p q).coeff (j+n) = 0 := by
    rw [← coeff_X_mul]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hb)
  rw [add_mul, one_mul, coeff_add, Nat.add_comm n j, hl, zero_add, he, coeff_sub,
    coeff_mul_add_eq_of_natDegree_le hp.1 hq.2.1,
    coeff_mul_add_eq_of_natDegree_le hp.2.1 hq.1]

private theorem fc_pivot_eval {n : ℕ} (j : Fin n) {η : ℝ} (hη : 0 < η)
    (a A B C D : ℂ)
    (hp : ∀ k : ℂ, k^2 - 2*Complex.cosh η*k + 1 = 0 → k*A + B = a*k^j.val)
    (hq : ∀ k : ℂ, k^2 - 2*Complex.cosh η*k + 1 = 0 → k*C + D = 1*k^n) :
    A*D - B*C = (fcTPivot (Real.exp η) j : ℂ) * a := by
  let k : ℂ := Real.exp η
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hk₁ := Real.one_lt_exp_iff.mpr hη
  have hden : k - k⁻¹ ≠ 0 := by
    simpa only [k, Complex.ofReal_sub, Complex.ofReal_inv] using
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ((inv_lt_one_of_one_lt₀ hk₁).trans hk₁).ne')
  have hsum : 2*Complex.cosh η = k + k⁻¹ := by
    rw [Complex.two_cosh, Complex.exp_neg]
    simp only [k, Complex.ofReal_exp]
  have hplus : k^2 - 2*Complex.cosh η*k + 1 = 0 := by
    rw [hsum, add_mul, inv_mul_cancel₀ hk]
    ring
  have hminus : (k⁻¹)^2 - 2*Complex.cosh η*k⁻¹ + 1 = 0 := by
    rw [hsum, add_mul, mul_inv_cancel₀ hk]
    ring
  have piv : (fcTPivot (Real.exp η) j : ℂ) =
      ((k^(n-j.val))⁻¹ - k^(n-j.val))/(k - k⁻¹) := by
    simp only [fcTPivot, k, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_inv]
  apply mul_left_cancel₀ hden
  calc
    _ = (k*A+B) * (k⁻¹*C+D) - (k⁻¹*A+B) * (k*C+D) := by ring
    _ = _ := by
      rw [hp k hplus, hp _ hminus, hq k hplus, hq _ hminus, piv, ← mul_assoc (k-k⁻¹),
        mul_div_cancel₀ _ hden, pow_sub₀ k hk j.isLt.le, mul_inv_rev, inv_inv, inv_pow, inv_pow]
      ring

/-- The T comparison pivot for the actual divided expression in (F). -/
theorem divided_pivot {n : ℕ} (j : Fin n) {η : ℝ} (hη : 0 < η)
    (p q : ℂ[X] × ℂ[X]) (a : ℂ)
    (hp : Head (Complex.cosh η) p j.val a) (hq : Head (Complex.cosh η) q n 1) :
    ((1+X) * divided p q).coeff (n+j.val) = (fcTPivot (Real.exp η) j : ℂ) * a := by
  rw [divided_head_coeff hp hq]
  exact fc_pivot_eval j hη a _ _ _ _ hp.2.2 hq.2.2

end XXZ.Step37.FcWronskian

