import XXZ.PhaseFourGAngleScatteringIntegral

/-! Step 68, step68_exact.md §3. Split the logarithm of a distance
on the X-plane into the sum and difference terms on the cylinder.
The identities are stated away from the logarithmic singularities. -/
noncomputable section
open Real
namespace XXZ.Step70.Angles

def cylinderLog (x θ : ℝ) := log (2*cosh x - 2*cos θ) / 2

theorem cylinderLog_neg (x θ : ℝ) : cylinderLog (-x) θ = cylinderLog x θ := by
  rw [cylinderLog,cylinderLog,cosh_neg]

theorem cylinderLog_abs (x θ : ℝ) : cylinderLog |x| θ = cylinderLog x θ := by
  rw [cylinderLog,cylinderLog,cosh_abs]

theorem cylinderLog_periodic (x θ : ℝ) (n : ℤ) :
    cylinderLog x (θ+n*(2*π)) = cylinderLog x θ := by
  rw [cylinderLog,cylinderLog,cos_add_int_mul_two_pi]

theorem cylinderLog_origin {a : ℝ} (ha : 0 < sin a) :
    -2*log (sin a) = log 4 - 2*cylinderLog 0 (2*a) := by
  have h : 2*cosh 0 - 2*cos (2*a) = 4*sin a^2 := by
    rw [cosh_zero,cos_two_mul_eq_one_sub]
    ring
  rw [cylinderLog,h,log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
  ring

def cylinderSinh (x θ : ℝ) := Complex.sinh (((x:ℂ)+θ*Complex.I)/2)

private theorem cylinderSinh_norm_aux (u v : ℝ) :
    ‖Complex.sinh ((u:ℂ)+v*Complex.I)‖^2 = sinh u ^ 2 + sin v ^ 2 := by
  rw [Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,
    ← Complex.ofReal_sinh,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_cos,
    Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    sub_zero,mul_one,zero_add,add_zero]
  linear_combination sinh u^2 * sin_sq_add_cos_sq v + sin v^2 * cosh_sq_sub_sinh_sq u

theorem cylinderSinh_norm (x θ : ℝ) :
    2*cosh x - 2*cos θ = 4*‖cylinderSinh x θ‖^2 := by
  have h : ((x:ℂ)+θ*Complex.I)/2 = ((x/2:ℝ):ℂ)+((θ/2:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  have hx := cosh_two_mul (x/2)
  have hθ := cos_two_mul_eq_one_sub (θ/2)
  rw [mul_div_cancel₀ _ two_ne_zero,cosh_sq] at hx
  rw [mul_div_cancel₀ _ two_ne_zero] at hθ
  rw [cylinderSinh,h,cylinderSinh_norm_aux,hx,hθ]
  ring

theorem cylinderSinh_pos {x : ℝ} (hx : x ≠ 0) (θ : ℝ) : 0 < ‖cylinderSinh x θ‖ := by
  have h := sinh_norm_ge (((x:ℂ)+θ*Complex.I)/2)
  have h0 : (((x:ℂ)+θ*Complex.I)/2).re ≠ 0 := by
    simp [hx]
  exact (abs_pos.mpr h0).trans_le h

theorem cylinderLog_eq {x : ℝ} (hx : x ≠ 0) (θ : ℝ) :
    cylinderLog x θ = log 4/2 + log ‖cylinderSinh x θ‖ := by
  have hn := cylinderSinh_pos hx θ
  rw [cylinderLog,cylinderSinh_norm,log_mul (by norm_num) (by positivity),
    log_pow,Nat.cast_ofNat]
  ring

theorem logDetX_eq_cylinderLog {x : ℝ} (hx : x ≠ 0) (θ : ℝ) :
    log ‖detX x θ‖ = 2*cylinderLog x θ - log 4 := by
  change log ‖cylinderSinh x θ ^ 2‖ = _
  rw [norm_pow,log_pow,Nat.cast_ofNat,cylinderLog_eq hx]
  ring

theorem logPair_eq_cylinderLog {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (θ ψ : ℝ) :
    logPair θ ψ x y = cylinderLog (x-y) (θ-ψ) + cylinderLog (x+y) (θ+ψ) - log 4 := by
  have hd : x-y ≠ 0 := sub_ne_zero.mpr hne
  have hs := (add_pos hx hy).ne'
  have he : detX x θ - detX y ψ = cylinderSinh (x-y) (θ-ψ) * cylinderSinh (x+y) (θ+ψ) := by
    rw [detX,detX,diff_sinh_sq,cylinderSinh,cylinderSinh]
    push_cast
    congr 2 <;> ring
  rw [logPair,he,norm_mul,log_mul (cylinderSinh_pos hd _).ne' (cylinderSinh_pos hs _).ne',
    cylinderLog_eq hd,cylinderLog_eq hs]
  ring

theorem logCenter_eq_cylinderLog (p : ℕ) {s : ℕ} (hs : 0 < s)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    log |centerImage p s x - centerImage p s y| =
      cylinderLog (s*(x-y)) 0 + cylinderLog (s*(x+y)) 0 - s*log 4 := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have ht : s*x ≠ s*y := fun h => hne (mul_left_cancel₀ hs'.ne' h)
  have hx' := mul_pos hs' hx
  have hy' := mul_pos hs' hy
  have hn := norm_pos_iff.mpr (detX_ne hx'.le hy'.le ht 0 0)
  have h4 : log 4 = 2 * log 2 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num,Nat.cast_ofNat] using (log_pow 2 2)
  have hl := logPair_eq_cylinderLog hx' hy' ht 0 0
  rw [logPair,sub_zero,add_zero,← mul_sub,← mul_add] at hl
  rw [centerImage_dist,log_mul (by positivity) (by positivity),log_rpow (by norm_num),
    log_mul (by norm_num) hn.ne',hl,h4]
  ring

/-- The scale is 1 for ordinary rows and s for the center term. -/
theorem cylinderLog_bound {x y c : ℝ} (hc : 1 ≤ c) (h : x-y ≠ 0) (θ : ℝ) :
    |cylinderLog (c*(x-y)) θ| ≤ c*pairBound x y := by
  have hc0 := one_pos.trans_le hc
  have hu := abs_pos.mpr (mul_ne_zero hc0.ne' h)
  have hd := logDetX_bound hu θ
  have hm : logMinus |c*(x-y)| = logMinus (c*(x-y)) := by simp [logMinus]
  rw [logDetX_eq_cylinderLog hu.ne',cylinderLog_abs,pairBound,abs_abs,abs_zero,
    sub_zero,hm,abs_mul,abs_of_pos hc0] at hd
  have h1 : |x-y| ≤ |x|+|y| := abs_sub _ _
  have h2 := logMinus_scale hc h
  have h3 := mul_le_mul_of_nonneg_left h1 hc0.le
  have h4 := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have h5 := logMinus_nonneg (x-y)
  rw [abs_le] at hd ⊢
  rw [pairBound]
  constructor <;> nlinarith [hd.1,hd.2,mul_nonneg (sub_nonneg.mpr hc) h4,
    mul_nonneg (sub_nonneg.mpr hc) h5,abs_nonneg (x-y)]

end XXZ.Step70.Angles
