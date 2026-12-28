import AnnalsGibbs.ClaudeTBASoft
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The characters χ_D = sinh(D z/2) / sinh(z/2), with χ_D = D at z = 0, and the
constant solution l⁰_j = log(χ_j χ_{j+2}) at b = 0.
-/

noncomputable section
open Real

namespace XXZ.AnnalsGibbs.TBA

/-- The character χ_D of Section 3.3 with its value at zero field. -/
def chi (z : ℝ) (D : ℕ) : ℝ := if z = 0 then D else sinh (D * z / 2) / sinh (z / 2)

theorem chi_zero_field (D : ℕ) : chi 0 D = D := ite_eq_left rfl

theorem chi_zero (z : ℝ) : chi z 0 = 0 := by
  unfold chi; split_ifs <;> simp

theorem sinh_half_ne {z : ℝ} (hz : z ≠ 0) : sinh (z / 2) ≠ 0 := by
  rw [Ne, sinh_eq_zero]
  exact div_ne_zero hz two_ne_zero

theorem chi_one (z : ℝ) : chi z 1 = 1 := by
  unfold chi
  split_ifs with h
  · simp
  · simpa using div_self (sinh_half_ne h)

theorem chi_neg (z : ℝ) (D : ℕ) : chi (-z) D = chi z D := by
  unfold chi
  by_cases h : z = 0
  · simp [h]
  · rw [ite_eq_right (by simpa using h), ite_eq_right h, mul_neg, neg_div, neg_div, sinh_neg, sinh_neg,
      neg_div_neg_eq]

theorem chi_abs (z : ℝ) (D : ℕ) : chi |z| D = chi z D := by
  rcases abs_choice z with h | h <;> rw [h]
  exact chi_neg z D

/-- 1 + χ_j χ_{j+2} = χ_{j+1}². -/
theorem one_add_chi (z : ℝ) (j : ℕ) : 1 + chi z j * chi z (j+2) = chi z (j+1) ^ 2 := by
  unfold chi
  split_ifs with h
  · push_cast; ring
  · have hs := sinh_half_ne h
    have h1 : sinh ((j:ℝ) * z / 2) * sinh (((j+2 : ℕ):ℝ) * z / 2) =
        sinh (((j+1 : ℕ):ℝ) * z / 2) ^ 2 - sinh (z / 2) ^ 2 := by
      have e1 : (j:ℝ) * z / 2 = ((j+1 : ℕ):ℝ) * z / 2 - z / 2 := by push_cast; ring
      have e2 : ((j+2 : ℕ):ℝ) * z / 2 = ((j+1 : ℕ):ℝ) * z / 2 + z / 2 := by push_cast; ring
      rw [e1, e2, sinh_sub, sinh_add]
      have c1 := cosh_sq (((j+1 : ℕ):ℝ) * z / 2)
      have c2 := cosh_sq (z / 2)
      linear_combination (sinh (((j+1 : ℕ):ℝ) * z / 2))^2 * c2 - (sinh (z/2))^2 * c1
    rw [div_mul_div_comm, h1]
    field_simp
    ring

/-- χ_{D+2} = 2 cosh(z/2) χ_{D+1} - χ_D. -/
theorem chi_rec (z : ℝ) (D : ℕ) : chi z (D+2) = 2 * cosh (z/2) * chi z (D+1) - chi z D := by
  unfold chi
  split_ifs with h
  · subst h; push_cast; simp; ring
  · have hs := sinh_half_ne h
    have e1 : (D:ℝ) * z / 2 = ((D+1 : ℕ):ℝ) * z / 2 - z / 2 := by push_cast; ring
    have e2 : ((D+2 : ℕ):ℝ) * z / 2 = ((D+1 : ℕ):ℝ) * z / 2 + z / 2 := by push_cast; ring
    rw [e1, e2, sinh_sub, sinh_add]
    field_simp
    ring

theorem nat_mul_sinh_le {y : ℝ} (hy : 0 ≤ y) (D : ℕ) : (D:ℝ) * sinh y ≤ sinh (D * y) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h1 : sinh (((D+1 : ℕ):ℝ) * y) = sinh (D * y) * cosh y + cosh (D * y) * sinh y := by
      rw [← sinh_add]; push_cast; ring_nf
    have hs : 0 ≤ sinh y := sinh_nonneg_iff.2 hy
    have hd : 0 ≤ sinh (D * y) := sinh_nonneg_iff.2 (by positivity)
    rw [h1]
    push_cast
    nlinarith [one_le_cosh y, one_le_cosh (D * y), mul_nonneg hd (sub_nonneg.2 (one_le_cosh y)),
      mul_nonneg hs (sub_nonneg.2 (one_le_cosh (D * y)))]

/-- χ_D ≥ D for every real field. -/
theorem le_chi (z : ℝ) (D : ℕ) : (D:ℝ) ≤ chi z D := by
  rw [← chi_abs]
  rcases (abs_nonneg z).eq_or_lt with h | h
  · rw [← h, chi_zero_field]
  · have hs : 0 < sinh (|z| / 2) := sinh_pos_iff.2 (by positivity)
    unfold chi
    rw [ite_eq_right h.ne', le_div_iff₀ hs, mul_div_assoc]
    exact nat_mul_sinh_le (by positivity) D

theorem chi_pos (z : ℝ) {D : ℕ} (hD : 1 ≤ D) : 0 < chi z D :=
  lt_of_lt_of_le (by exact_mod_cast hD) (le_chi z D)

/-- l⁰_j = log(χ_j χ_{j+2}). -/
def lref (z : ℝ) (j : ℕ) : ℝ := log (chi z j * chi z (j+2))

theorem lref_neg (z : ℝ) (j : ℕ) : lref (-z) j = lref z j := by
  unfold lref; rw [chi_neg, chi_neg]

/-- h⁰_j = 2 log χ_{j+1}. -/
theorem soft_lref (z : ℝ) {j : ℕ} (hj : 1 ≤ j) : soft (lref z j) = 2 * log (chi z (j+1)) := by
  have hp : 0 < chi z j * chi z (j+2) := mul_pos (chi_pos z hj) (chi_pos z (by omega))
  unfold soft lref
  rw [exp_log hp, one_add_chi, log_pow]
  norm_num

theorem lref_split (z : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    lref z j = log (chi z j) + log (chi z (j+2)) :=
  log_mul (chi_pos z hj).ne' (chi_pos z (by omega)).ne'

/-- The reference solution solves the constant equation; at j = 1 the missing
term is 2 log χ_1 = 0. -/
theorem lref_one (z : ℝ) : lref z 1 = soft (lref z 2) / 2 := by
  rw [lref_split z le_rfl, soft_lref z (by norm_num), chi_one, log_one]
  ring

theorem lref_succ (z : ℝ) (n : ℕ) :
    lref z (n+2) = (soft (lref z (n+1)) + soft (lref z (n+3))) / 2 := by
  rw [lref_split z (by omega), soft_lref z (by omega), soft_lref z (by omega)]
  ring

/-- q⁰_j = 1 - χ_{j+1}^{-2}. -/
theorem fill_lref (z : ℝ) {j : ℕ} (hj : 1 ≤ j) : fill (lref z j) = 1 - (chi z (j+1) ^ 2)⁻¹ := by
  have hp : 0 < chi z j * chi z (j+2) := mul_pos (chi_pos z hj) (chi_pos z (by omega))
  have h := one_sub_fill (lref z j)
  rw [lref, exp_log hp, one_add_chi] at h
  rw [lref]
  linarith

#print axioms one_add_chi
#print axioms le_chi
#print axioms lref_succ
#print axioms fill_lref
end XXZ.AnnalsGibbs.TBA
end
