import XXZ.FcPivots
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The lowest term of the top-weight output of (F), finite.tex §Degree.
The identification of the top-weight part by scaling, and the later
regular-sequence argument, are separate from this polynomial calculation. -/
noncomputable section
open Polynomial
namespace XXZ.Step37

/-- (F) with arguments κs and κ⁻¹s and prefactor (κ−κ⁻¹)⁻¹. -/
def fcTop (κ : ℝ) (Q T : ℂ[X]) : ℂ[X] :=
  let a := (κ : ℂ)
  let P := Q.comp (C a * X)
  let R := Q.comp (C a⁻¹ * X)
  P * R + C (a - a⁻¹)⁻¹ * (T.comp (C a * X) * R - T.comp (C a⁻¹ * X) * P)

private theorem fc_coeff_scale (p : ℂ[X]) (a : ℂ) (i : ℕ) :
    (p.comp (C a * X)).coeff i = p.coeff i * a ^ i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial j r =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
    by_cases h : i = j
    · subst i
      simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one]
    · simp only [coeff_C_mul, coeff_X_pow, ite_eq_right h, mul_zero, zero_mul]

private theorem fc_low_prod (p q : ℂ[X]) (a b : ℂ) (i j : ℕ)
    (hi : ∀ k < i, p.coeff k = 0) (hj : ∀ k < j, q.coeff k = 0) :
    (p.comp (C a * X) * q.comp (C b * X)).coeff (i+j) =
      p.coeff i * a ^ i * (q.coeff j * b ^ j) := by
  rw [coeff_mul, Finset.sum_eq_single (i,j)]
  · rw [fc_coeff_scale, fc_coeff_scale]
  · rintro ⟨u,v⟩ huv h
    rw [Finset.mem_antidiagonal] at huv
    change u + v = i + j at huv
    rw [fc_coeff_scale, fc_coeff_scale]
    by_cases hu : u < i
    · rw [hi u hu, zero_mul, zero_mul]
    by_cases hv : v < j
    · rw [hj v hv, zero_mul, mul_zero]
    exact (h (Prod.ext (by dsimp; omega) (by dsimp; omega))).elim
  · exact fun h => (h (Finset.mem_antidiagonal.mpr rfl)).elim

private theorem fc_top_coeff (κ : ℝ) (Q T : ℂ[X]) (i j : ℕ)
    (hi : ∀ k < i, Q.coeff k = 0) (hj : ∀ k < j, Q.coeff k = 0)
    (ht : ∀ k < i, T.coeff k = 0) :
    (fcTop κ Q T).coeff (i+j) =
      Q.coeff i * (κ : ℂ)^i * (Q.coeff j * (κ : ℂ)⁻¹^j) +
      ((κ : ℂ) - (κ : ℂ)⁻¹)⁻¹ * (T.coeff i * (κ : ℂ)^i * (Q.coeff j * (κ : ℂ)⁻¹^j) -
        T.coeff i * (κ : ℂ)⁻¹^i * (Q.coeff j * (κ : ℂ)^j)) := by
  simp only [fcTop, coeff_add, coeff_C_mul, coeff_sub, fc_low_prod Q Q _ _ i j hi hj,
    fc_low_prod T Q _ _ i j ht hj]

private theorem fc_scale_diff {κ : ℝ} (hκ : 1 < κ) {i j : ℕ} (hij : i < j) :
    (κ : ℂ)^i * (κ : ℂ)⁻¹^j - (κ : ℂ)⁻¹^i * (κ : ℂ)^j ≠ 0 := by
  have hp := pow_lt_pow_right₀ hκ hij
  have h0 := zero_lt_one.trans hκ
  have h : κ^i * κ⁻¹^j < κ⁻¹^i * κ^j := by
    rw [inv_pow, inv_pow, mul_comm ((κ^i)⁻¹), ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact lt_trans ((div_lt_one (pow_pos h0 j)).mpr hp) ((one_lt_div (pow_pos h0 i)).mpr hp)
  simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    using Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h.ne)

/-- If the top-weight output of (F) is s^(2n), its inputs are s^n and 0.
The degree restriction on T includes the zero polynomial even for n = 0. -/
theorem fcTop_fiber {n : ℕ} {κ : ℝ} (hκ : 1 < κ) {Q T : ℂ[X]}
    (hQ : Q.Monic) (hd : Q.natDegree = n) (hT : T = 0 ∨ T.natDegree < n)
    (hout : fcTop κ Q T = X ^ (2*n)) : Q = X ^ n ∧ T = 0 := by
  let k := Q.natTrailingDegree
  have hk : k ≤ n := Q.natTrailingDegree_le_natDegree.trans_eq hd
  have hq0 : ∀ i < k, Q.coeff i = 0 := fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have hqk : Q.coeff k ≠ 0 := trailingCoeff_ne_zero.mpr hQ.ne_zero
  have ht0 : ∀ i < k, T.coeff i = 0 := by
    by_cases ht : T = 0
    · simp [ht]
    let l := T.natTrailingDegree
    have hlk : k ≤ l := by
      by_contra! hl
      have hlt : ∀ i < l, T.coeff i = 0 := fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi
      have htl : T.coeff l ≠ 0 := trailingCoeff_ne_zero.mpr ht
      have hden : (κ : ℂ) - (κ : ℂ)⁻¹ ≠ 0 := by
        simpa only [Complex.ofReal_sub, Complex.ofReal_inv] using
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ((inv_lt_one_of_one_lt₀ hκ).trans hκ).ne')
      have hcoeff : (fcTop κ Q T).coeff (l+k) =
          ((κ : ℂ) - (κ : ℂ)⁻¹)⁻¹ * (T.coeff l * Q.coeff k) *
            ((κ : ℂ)^l * (κ : ℂ)⁻¹^k - (κ : ℂ)⁻¹^l * (κ : ℂ)^k) := by
        rw [fc_top_coeff κ Q T l k (fun i hi => hq0 i (hi.trans hl)) hq0 hlt, hq0 l hl]
        ring
      rw [hout, coeff_X_pow, ite_eq_right (show l+k ≠ 2*n by omega)] at hcoeff
      exact (mul_ne_zero (mul_ne_zero (inv_ne_zero hden) (mul_ne_zero htl hqk))
        (fc_scale_diff hκ hl)) hcoeff.symm
    exact fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le hlk)
  have hkn : k = n := by
    by_contra hne
    have ha : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hκ).ne'
    have hinv : (κ : ℂ)^k * (κ : ℂ)⁻¹^k = 1 := by
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero k ha)]
    have hcoeff : (fcTop κ Q T).coeff (k+k) = (Q.coeff k)^2 := by
      rw [fc_top_coeff κ Q T k k hq0 hq0 ht0]
      calc
        _ = (Q.coeff k)^2 * ((κ : ℂ)^k * (κ : ℂ)⁻¹^k) := by ring
        _ = _ := by rw [hinv, mul_one]
    rw [hout, coeff_X_pow, ite_eq_right (show k+k ≠ 2*n by omega)] at hcoeff
    exact (pow_ne_zero 2 hqk) hcoeff.symm
  constructor
  · rw [← hd]
    exact hQ.eq_X_pow_iff_natTrailingDegree_eq_natDegree.mpr (hkn.trans hd.symm)
  · by_contra ht
    have hl : T.natTrailingDegree < k := by
      rw [hkn]
      exact T.natTrailingDegree_le_natDegree.trans_lt (hT.resolve_left ht)
    exact (trailingCoeff_ne_zero.mpr ht) (ht0 _ hl)

end XXZ.Step37

