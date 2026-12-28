import XXZ.PhaseFourDetOrbitSelector

/-! Step 65 orbit §2 (5). Compare the selected y with b and control
all shifted arguments by a constant times b. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion
variable {m d : ℕ} {v y z η : ℂ}

theorem ell_norm (m d : ℕ) (y : ℂ) :
    ‖(orbitEll m d).eval y‖ = ‖(orbitLambda m 0).eval y‖ := by
  simp only [orbitEll,orbitLambda,eval_mul,eval_C,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
    pow_zero,one_mul]

theorem ell_upper (hm : 0 < m) (he : (orbitEll m d).eval y = z) :
    ‖y‖ ≤ 2*b m z := by
  have hb := one_b m z
  rcases le_total ‖y‖ 1 with hy | hy
  · linarith
  have ht := (disc hm 0).lower hy
  rw [←ell_norm m d,he] at ht
  have hx := le_of_pow_le_pow_left₀ hm.ne' (b_pos m z).le (ht.trans (norm_le_power hm z))
  linarith

theorem ell_lower (hm : 0 < m) (he : (orbitEll m d).eval y = z)
    (hy : 1/2 ≤ ‖y‖) : b m z ≤ 6*‖y‖ := by
  have ht := (disc hm 0).upper y
  rw [←ell_norm m d,he] at ht
  have hb : b m z ^ m ≤ 1+‖z‖ := by
    rw [b_pow hm,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [norm_nonneg z]⟩
  have hc := one_le_pow₀ (show 1 ≤ ‖y‖+1 by simp) (n:=m)
  have hx : b m z ^ m ≤ (2*(‖y‖+1))^m := by
    rw [mul_pow]
    apply le_trans (b:=2*(‖y‖+1)^m)
    · linarith
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hm.ne') (by positivity)
  linarith [le_of_pow_le_pow_left₀ hm.ne' (by positivity) hx]

theorem imaginary_hyp (h : η.re = 0) : ‖sinh η‖ ≤ 1 ∧ ‖cosh η‖ ≤ 1 := by
  have hp : ‖exp η‖ = 1 := by rw [norm_exp,h,Real.exp_zero]
  have hn : ‖exp (-η)‖ = 1 := by rw [norm_exp,neg_re,h,neg_zero,Real.exp_zero]
  constructor
  · rw [sinh,norm_div,Complex.norm_ofNat]
    linarith [norm_sub_le (exp η) (exp (-η))]
  rw [cosh,norm_div,Complex.norm_ofNat]
  linarith [norm_add_le (exp η) (exp (-η))]

theorem shift_upper (hη : η.re = 0) (hv : ‖s v‖ ≤ 2*b m z) :
    ‖s (v+η)‖ ≤ 10*b m z := by
  obtain ⟨hs,hc⟩ := imaginary_hyp hη
  have ha : ‖sinh (v+η)‖ ≤ ‖sinh v‖+‖cosh v‖ := by
    rw [sinh_add]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hc)
      (mul_le_of_le_one_right (norm_nonneg _) hs)
  have ht : ‖cosh v‖^2 ≤ 1+‖s v‖ := by
    rw [←norm_pow,←cosh_shift]
    simpa only [norm_one] using norm_add_le (1:ℂ) (s v)
  rw [s,norm_pow] at hv ⊢
  rw [s,norm_pow] at ht
  nlinarith [one_b m z,sq_nonneg (‖sinh v‖-‖cosh v‖),norm_nonneg (sinh (v+η))]

end XXZ.Step65.Orbits.Annulus
