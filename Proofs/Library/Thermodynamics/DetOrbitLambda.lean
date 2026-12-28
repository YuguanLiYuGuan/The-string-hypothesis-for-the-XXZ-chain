import XXZ.PhaseFourDetOrbitPath
import XXZ.PhaseThreeOrbitFinal
import XXZ.PhaseThreeOrbitRoots

/-! Step 65 orbit §2. The actual orbit polynomial, the unit disk
bound for its roots, and the line Re v = (log t)/2. -/
noncomputable section
open Complex Polynomial
open scoped Real
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion
variable {m d : ℕ} {v w : ℂ} {t : ℝ}

theorem x_exp (v : ℂ) : x (exp (2*v)) = s v := by
  rw [x,two_mul,exp_add,s,Complex.sinh,exp_neg]
  field_simp [exp_ne_zero]
  ring

theorem as_exp (hw : w ≠ 0) : ∃ v, exp (2*v) = w :=
  ⟨log w/2,by rw [mul_div_cancel₀ _ two_ne_zero,exp_log hw]⟩

theorem orbitZ_negative (m : ℕ) :
    (orbitZ m).eval (-1) = 2/(4:ℂ)^m * (-1:ℂ)^m := by
  rw [orbitZ,eval_mul,eval_C,eval_comp,eval_add,eval_one,eval_mul,eval_C,eval_X,
    show (1:ℂ)+2*(-1) = -1 by norm_num,Chebyshev.T_eval_neg_one,Int.cast_negOnePow_natCast]

theorem lambda_root (hm : 0 < m) (h : (orbitLambda m d).eval (s v) = 0) :
    ‖exp (2*v)‖ = 1 := by
  rw [orbitLambda,eval_sub,eval_C,orbitZ_negative,orbitZ_eval] at h
  have hc : cosh ((m:ℂ)*(2*v)) = (-1:ℂ)^(d+m) := by
    apply mul_left_cancel₀ (div_ne_zero (by norm_num : (2:ℂ)≠0)
      (pow_ne_zero m (by norm_num : (4:ℂ) ≠ 0)))
    rw [pow_add]
    linear_combination h
  have he := cosh_sq_sub_sinh_sq ((m:ℂ)*(2*v))
  rw [hc,←pow_mul,Nat.mul_comm _ 2,pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow] at he
  have hs : sinh ((m:ℂ)*(2*v)) = 0 := sq_eq_zero_iff.mp (by linear_combination -he)
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp
  rw [←norm_pow,←exp_nat_mul,←cosh_add_sinh,hc,hs,add_zero,norm_pow,norm_neg,norm_one,one_pow]

theorem disc (hm : 0 < m) (d : ℕ) : Disc (orbitLambda m d) m := by
  obtain ⟨hl,hd⟩ := Step61.Orbit.lambda_lead hm d
  refine ⟨hl,hd,fun u hu => ?_⟩
  obtain ⟨w,hw,rfl⟩ := x_preimage u
  obtain ⟨v,rfl⟩ := as_exp hw
  rw [x_exp] at hu
  have he := lambda_root hm hu
  have hi : ‖(exp (2*v))⁻¹‖ = 1 := by rw [norm_inv,he,inv_one]
  rw [x,norm_div]
  norm_num
  linarith [norm_sub_le (exp (2*v)+(exp (2*v))⁻¹) (2:ℂ),
    norm_add_le (exp (2*v)) (exp (2*v))⁻¹,show ‖(2:ℂ)‖=2 by norm_num]

theorem line_pos (hv : 32 ≤ ‖exp (2*v)‖) : 0 < v.re := by
  rw [norm_exp] at hv
  have hh := Real.one_lt_exp_iff.mp (show 1 < Real.exp (2*v).re by linarith)
  simp at hh
  exact hh

theorem line_shift {u : ℂ} (hu : u.re = 0) (v : ℂ) :
    ‖exp (2*(v+u))‖ = ‖exp (2*v)‖ := by simp [norm_exp,hu]

theorem line_upper (hv : 32 ≤ ‖exp (2*v)‖) (hv' : ‖exp (2*v)‖ ≤ 40) : ‖s v‖ ≤ 11 := by
  rw [←x_exp]
  exact x_circle _ (by linarith) hv'

theorem line_lower (hv : 32 ≤ ‖exp (2*v)‖) : 1 ≤ ‖1+s v‖ := by
  have h : 2 < ‖s v‖ := by
    by_contra! he
    rw [←x_exp] at he
    linarith [x_inside (by linarith) he]
  have hi := norm_sub_norm_le (s v) (-1)
  rw [sub_neg_eq_add,add_comm,norm_neg,norm_one] at hi
  linarith

end XXZ.Step65.Orbits.Annulus
