import XXZ.PhaseFourDetOrbitWeights

/-! Step 65 orbit §2. Elementary comparisons for the prescribed
weight, including the case N=m when k=0. -/
noncomputable section
open Complex Polynomial
open scoped Real ComplexConjugate
namespace XXZ.Step65.Orbits.Annulus
variable {z : ℂ} {s a m N : ℕ}

def b (s : ℕ) (z : ℂ) := (1+‖z‖^2)^(1/(2*(s:ℝ)))

theorem one_b (s : ℕ) (z : ℂ) : 1 ≤ b s z :=
  Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

theorem b_pos (s : ℕ) (z : ℂ) : 0 < b s z := zero_lt_one.trans_le (one_b _ _)

theorem b_pow (hs : 0<s) (z : ℂ) :
    b s z ^ s = Real.sqrt (1+‖z‖^2) := by
  rw [b,← Real.rpow_mul_natCast (by positivity),Real.sqrt_eq_rpow]
  congr 1
  field_simp

theorem weight_norm (i : Fin s) (z : ℂ) :
    ‖weight ((i.val:ℝ)/s) z‖ = (b s z ^ i.val)^2 := by
  have hs : 0 < s := Nat.zero_lt_of_lt i.isLt
  rw [weight,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),b,←pow_mul,
    ←Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  field_simp

theorem b_ratio_main (hs : 0<s) (hN : N+1 = m+a*s) (z : ℂ) :
    b s z^N * b s z = b s z^m * Real.sqrt (1+‖z‖^2)^a := by
  rw [←pow_succ,hN,pow_add,Nat.mul_comm a s,pow_mul,b_pow hs]

theorem b_ratio_small (hs : 0<s) (hN : N+1 = m+a*s) (hz : ‖z‖ ≤ 1) :
    b s z^N ≤ b s z^m * 2^a := by
  have he : Real.sqrt (1+‖z‖^2) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by nlinarith [norm_nonneg z]⟩
  apply (le_mul_of_one_le_right (pow_nonneg (b_pos _ _).le N) (one_b _ _)).trans
  rw [b_ratio_main hs hN]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) he _)
    (pow_nonneg (b_pos _ _).le _)

theorem b_ratio_large (hs : 0<s) (hN : N+1 = m+a*s) (hz : 1 ≤ ‖z‖) :
    b s z^N ≤ b s z^m * 2^a * ‖z‖^((a:ℝ)-1/s) := by
  have hz' : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
  have he : Real.sqrt (1+‖z‖^2) ≤ 2*‖z‖ := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have ht : ‖z‖^(1/(s:ℝ)) ≤ b s z := by
    have ht : ‖z‖ ≤ Real.sqrt (1+‖z‖^2) :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
    rw [← b_pow hs z] at ht
    apply (Real.rpow_le_rpow (norm_nonneg _) ht (by positivity : 0 ≤ 1/(s:ℝ))).trans
    rw [←Real.rpow_natCast_mul (b_pos s z).le,show (s:ℝ)*(1/(s:ℝ))=1 by field_simp,
      Real.rpow_one]
  rw [Real.rpow_sub hz',Real.rpow_natCast,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_of_nonneg_left ht (pow_nonneg (b_pos _ _).le N)).trans
  rw [b_ratio_main hs hN,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) he _)
    (pow_nonneg (b_pos _ _).le _)

end XXZ.Step65.Orbits.Annulus
