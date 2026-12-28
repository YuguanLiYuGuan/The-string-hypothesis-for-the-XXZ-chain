import XXZ.FcWeightTopCoeff

/-! Lemma 2.1, the lowest nonzero coefficient. Adapted from XXZ.FcTop.
Here q is complex, and only the differences for j ≤ n are required. -/
noncomputable section
open Polynomial
namespace XXZ.Paper93B.Flat

structure Allowed (n : ℕ) (q : ℂ) : Prop where
  nz : q ≠ 0
  distinct : q - q⁻¹ ≠ 0
  pivot : ∀ j, 0 < j → j ≤ n → q ^ j - q⁻¹ ^ j ≠ 0

theorem Allowed.diff {q : ℂ} {n i j : ℕ} (h : Allowed n q) (hi : i < j) (hj : j ≤ n) :
    q^i * q⁻¹^j - q⁻¹^i * q^j ≠ 0 := by
  have h₁ : q^i * q⁻¹^i = 1 := by rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ h.nz)]
  have he : q^i * q⁻¹^j - q⁻¹^i * q^j = -(q^(j-i) - q⁻¹^(j-i)) := by
    calc
      _ = q^i * q⁻¹^i * (q⁻¹^(j-i) - q^(j-i)) := by
        rw [mul_sub,mul_assoc,← pow_add,Nat.add_sub_of_le hi.le,
          mul_comm (q^i) (q⁻¹^i),mul_assoc,←pow_add,Nat.add_sub_of_le hi.le]
      _ = _ := by rw [h₁,one_mul,neg_sub]
  exact ne_of_eq_of_ne he (neg_ne_zero.mpr (h.pivot _ (by omega) (by omega)))

/-- (F) with arguments κs and κ⁻¹s and prefactor (κ−κ⁻¹)⁻¹. -/
def topForm (κ : ℂ) (Q T : ℂ[X]) : ℂ[X] :=
  let a := κ
  let P := Q.comp (C a * X)
  let R := Q.comp (C a⁻¹ * X)
  P * R + C (a - a⁻¹)⁻¹ * (T.comp (C a * X) * R - T.comp (C a⁻¹ * X) * P)

private theorem fc_low_prod (p q : ℂ[X]) (a b : ℂ) (i j : ℕ)
    (hi : ∀ k < i, p.coeff k = 0) (hj : ∀ k < j, q.coeff k = 0) :
    (p.comp (C a * X) * q.comp (C b * X)).coeff (i+j) =
      p.coeff i * a ^ i * (q.coeff j * b ^ j) := by
  rw [coeff_mul, Finset.sum_eq_single (i,j)]
  · rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff]
  · rintro ⟨u,v⟩ huv h
    rw [Finset.mem_antidiagonal] at huv
    change u + v = i + j at huv
    rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff]
    by_cases hu : u < i
    · rw [hi u hu, zero_mul, zero_mul]
    by_cases hv : v < j
    · rw [hj v hv, zero_mul, mul_zero]
    exact (h (Prod.ext (by dsimp; omega) (by dsimp; omega))).elim
  · exact fun h => (h (Finset.mem_antidiagonal.mpr rfl)).elim

private theorem fc_top_coeff (κ : ℂ) (Q T : ℂ[X]) (i j : ℕ)
    (hi : ∀ k < i, Q.coeff k = 0) (hj : ∀ k < j, Q.coeff k = 0)
    (ht : ∀ k < i, T.coeff k = 0) :
    (topForm κ Q T).coeff (i+j) =
      Q.coeff i * κ^i * (Q.coeff j * κ⁻¹^j) +
      (κ - κ⁻¹)⁻¹ * (T.coeff i * κ^i * (Q.coeff j * κ⁻¹^j) -
        T.coeff i * κ⁻¹^i * (Q.coeff j * κ^j)) := by
  simp only [topForm, coeff_add, coeff_C_mul, coeff_sub, fc_low_prod Q Q _ _ i j hi hj,
    fc_low_prod T Q _ _ i j ht hj]

/-- If the top-weight output of (F) is s^(2n), its inputs are s^n and 0.
The degree restriction on T includes the zero polynomial even for n = 0. -/
theorem topForm_fiber {n : ℕ} {κ : ℂ} (hκ : Allowed n κ) {Q T : ℂ[X]}
    (hQ : Q.Monic) (hd : Q.natDegree = n) (hT : T = 0 ∨ T.natDegree < n)
    (hout : topForm κ Q T = X ^ (2*n)) : Q = X ^ n ∧ T = 0 := by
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
      have hden := hκ.distinct
      have hcoeff : (topForm κ Q T).coeff (l+k) =
          (κ - κ⁻¹)⁻¹ * (T.coeff l * Q.coeff k) *
            (κ^l * κ⁻¹^k - κ⁻¹^l * κ^k) := by
        rw [fc_top_coeff κ Q T l k (fun i hi => hq0 i (hi.trans hl)) hq0 hlt, hq0 l hl]
        ring
      rw [hout, coeff_X_pow, ite_eq_right (show l+k ≠ 2*n by omega)] at hcoeff
      exact (mul_ne_zero (mul_ne_zero (inv_ne_zero hden) (mul_ne_zero htl hqk))
        (hκ.diff hl hk)) hcoeff.symm
    exact fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le hlk)
  have hkn : k = n := by
    by_contra hne
    have ha := hκ.nz
    have hinv : κ^k * κ⁻¹^k = 1 := by
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero k ha)]
    have hcoeff : (topForm κ Q T).coeff (k+k) = (Q.coeff k)^2 := by
      rw [fc_top_coeff κ Q T k k hq0 hq0 ht0]
      calc
        _ = (Q.coeff k)^2 * (κ^k * κ⁻¹^k) := by ring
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

end XXZ.Paper93B.Flat
end
