import XXZ.PhaseFourGAngleDensity
import XXZ.PhaseFourGAngleFourier

/-! The first absolute moment of the kernel in Step 70 (1) is a
Clausen value. This gives a density integral for the H in Step 69 (2). -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

private theorem geometric_im {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    HasSum (fun n : ℕ => r^n * sin (n*y)) (r*sin y / (1 - 2*r*cos y + r^2)) := by
  have hz : ‖(r:ℂ)*Complex.exp (y*Complex.I)‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1,
      Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hr.2
  have ht := Complex.hasSum_im (hasSum_geometric_of_norm_lt_one hz)
  have he : Complex.normSq (1-(r:ℂ)*Complex.exp (y*Complex.I)) = 1-2*r*cos y+r^2 := by
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linear_combination r^2 * sin_sq_add_cos_sq y
  rw [Complex.inv_im,he,Complex.sub_im,Complex.one_im,zero_sub,neg_neg,
    Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im] at ht
  apply ht.congr_fun
  intro n
  rw [mul_pow,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast n,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]

def kernelMode (y : ℝ) (n : ℕ) (x : ℝ) :=
  sin (n*y) * (x*exp (-((n:ℝ)*x)))

theorem densityKernel_series (A : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n => kernelMode (π-π*A) n x) (π*(x*densityKernel A x)) := by
  have hr : exp (-x) ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩
  have ht := (geometric_im hr (π-π*A)).mul_left x
  have he : 1-2*exp (-x)*cos (π-π*A)+exp (-x)^2 =
      exp (-x) * (2 * (cosh x + cos (π*A))) := by
    rw [cos_pi_sub,cosh_eq,exp_neg]
    field_simp
    ring
  rw [he,sin_pi_sub,mul_div_mul_left _ _ (exp_pos _).ne'] at ht
  have ha : π*(x*densityKernel A x) = x*(sin (π*A)/(2*(cosh x+cos (π*A)))) := by
    rw [densityKernel,show 2*π*(cosh x+cos (π*A)) = π*(2*(cosh x+cos (π*A))) by ring,
      ← div_div, mul_left_comm π, ← mul_div_assoc, mul_div_cancel₀ _ pi_ne_zero]
  rw [ha]
  apply ht.congr_fun
  intro n
  rw [kernelMode,← exp_nat_mul,mul_neg]
  ring

private theorem kernelMode_data (y : ℝ) (n : ℕ) :
    IntegrableOn (kernelMode y n) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), kernelMode y n x) = sin (n*y)/(n:ℝ)^2 ∧
    (∫ x in Ioi (0:ℝ), ‖kernelMode y n x‖) = |sin (n*y)|/(n:ℝ)^2 := by
  by_cases hn : n = 0
  · subst n
    simp [IntegrableOn,show kernelMode y 0 = 0 by ext x; simp [kernelMode]]
  have h : (∫ x in Ioi (0:ℝ), x*exp (-((n:ℝ)*x))) = 1/(n:ℝ)^2 := by
    have he := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := n) (by norm_num) (by positivity)
    rw [show (2:ℝ)-1 = 1 by norm_num,rpow_two,Gamma_two,mul_one,div_pow,one_pow] at he
    simpa using he
  have hi : IntegrableOn (fun x => x*exp (-((n:ℝ)*x))) (Ioi 0) := by
    by_contra hi
    rw [integral_undef hi] at h
    exact (show 0 < 1/(n:ℝ)^2 by positivity).ne h
  refine ⟨hi.const_mul _,?_,?_⟩
  · unfold kernelMode
    rw [integral_const_mul,h,mul_one_div]
  · have he : (fun x => ‖kernelMode y n x‖) =ᵐ[volume.restrict (Ioi (0:ℝ))]
        (fun x => |sin (n*y)| * (x*exp (-((n:ℝ)*x)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs,kernelMode,abs_mul,abs_of_nonneg (mul_nonneg
        (show 0 < x from hx).le (exp_pos _).le)]
    rw [integral_congr_ae he,integral_const_mul,h,mul_one_div]

theorem densityKernel_half_moment (A : ℝ) :
    (∫ x in Ioi (0:ℝ), x*densityKernel A x) = clausen (π-π*A)/π := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let y := π-π*A
  have hi (n : ℕ) : Integrable (kernelMode y n) μ := (kernelMode_data y n).1
  have hn : Summable (fun n => ∫ x, ‖kernelMode y n x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _
      (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))
    intro n
    rw [(kernelMode_data y n).2.2]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (sq_nonneg _)
  rw [eq_div_iff pi_ne_zero,mul_comm,← integral_const_mul]
  calc
    _ = ∫ x, ∑' n, kernelMode y n x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (densityKernel_series A hx).tsum_eq.symm
    _ = _ := (hasSum_integral_of_summable_integral_norm hi hn).tsum_eq.symm.trans
      (tsum_congr fun n => (kernelMode_data y n).2.1)

theorem densityKernel_moment (A : ℝ) :
    (∫ x, |x| * densityKernel A x) = 2 * (clausen (π-π*A)/π) := by
  have he (x : ℝ) : |x| * densityKernel A x = |x| * densityKernel A |x| := by
    simp [densityKernel]
  rw [← densityKernel_half_moment,← integral_comp_abs (f := fun x => x*densityKernel A x)]
  exact integral_congr_ae (Eventually.of_forall he)

theorem H_densityKernel {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    H t = -2*t*log (2*sin (π*t)) - (∫ x, |x| * densityKernel (1-2*t) x)/2 := by
  rw [H_eq_clausen ht,densityKernel_moment,show π-π*(1-2*t) = 2*π*t by ring]
  ring

end XXZ.Step70.Angles
