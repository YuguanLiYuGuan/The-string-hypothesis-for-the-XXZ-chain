import XXZ.PhaseFourGAnglePotentialSeries

/-! Step 68, step68_exact.md §3. Cosine transform convention  ∫ f(x) cos(a x) dx.
We compute the transform of |x|/2 − K(x,θ) from its L¹ expansion. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped FourierTransform
namespace XXZ.Step70.Angles

def cosineTransform (f : ℝ → ℝ) (a : ℝ) := ∫ x, f x * cos (a*x)

theorem cosineTransform_even_half (f : ℝ → ℝ) (he : ∀ x, f (-x) = f x) (a : ℝ) :
    cosineTransform f a = 2 * ∫ x in Ioi (0:ℝ), f x * cos (a*x) := by
  have h (x : ℝ) : f (-x) * cos (a*(-x)) = f x * cos (a*x) := by
    rw [he,mul_neg,cos_neg]
  have ht := integral_even_half (f:=fun x => f x * cos (a*x)) h
  rw [positiveAxis] at ht
  rw [cosineTransform,ht]
  ring

theorem cosineTransform_fourier {f : ℝ → ℝ} (hf : Integrable f) (he : ∀ x, f (-x) = f x)
    (w : ℝ) :
    𝓕 (fun x => (f x:ℂ)) w = (cosineTransform f (2*π*w) : ℂ) := by
  let F (x : ℝ) := Complex.exp (((-2*π*x*w:ℝ):ℂ) * Complex.I) * f x
  have hi : Integrable F := by
    refine hf.norm.mono' ?_ ?_
    · unfold F
      exact AEStronglyMeasurable.mul (by fun_prop) hf.ofReal.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simp only [F,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,one_mul,le_refl]
  have hj : Integrable (fun x => F (-x)) := by
    exact hi.comp_neg
  have hs (x : ℝ) : F x + F (-x) = 2 * ((f x * cos (2*π*w*x):ℝ):ℂ) := by
    unfold F
    rw [he,show -2*π*x*w = -(2*π*w*x) by ring,show -2*π*(-x)*w = 2*π*w*x by ring,
      ← add_mul,Complex.ofReal_neg,add_comm,Complex.ofReal_mul (f x),Complex.ofReal_cos,
      Complex.cos]
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, F x) = _
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul]
  have hsum := integral_add hi hj
  simp_rw [hs] at hsum
  rw [integral_neg_eq_self,integral_const_mul,integral_complex_ofReal] at hsum
  exact hsum.symm

theorem integral_exp_cos_half {b : ℝ} (hb : 0 < b) (a : ℝ) :
    (∫ x in Ioi (0:ℝ), exp (-b*x) * cos (a*x)) = b/(b^2+a^2) := by
  let z := -(b:ℂ) + a*Complex.I
  have hz : z.re < 0 := by simpa [z] using hb
  have he (x : ℝ) : exp (-b*x) * cos (a*x) = RCLike.re (Complex.exp (z*x)) := by
    rw [RCLike.re_to_complex,Complex.exp_re]
    simp [z]
  simp_rw [he]
  rw [integral_re (integrableOn_exp_mul_complex_Ioi hz 0),integral_exp_mul_complex_Ioi hz,
    RCLike.re_to_complex]
  simp [Complex.div_re,Complex.normSq_apply,z,sq]

theorem expAbs_integrable {b : ℝ} (hb : 0 < b) : Integrable (fun x : ℝ => exp (-b*|x|)) := by
  have h : (∫ x : ℝ, exp (-b*|x|)) = 2/b := by
    rw [integral_comp_abs (f:=fun x => exp (-b*x)),integral_exp_mul_Ioi (neg_neg_of_pos hb),
      mul_zero,exp_zero]
    ring
  by_contra hh
  rw [integral_undef hh] at h
  exact (show 0 < 2/b by positivity).ne h

theorem expAbs_cosineTransform {b : ℝ} (hb : 0 < b) (a : ℝ) :
    cosineTransform (fun x : ℝ => exp (-b*|x|)) a = 2 * (b/(b^2+a^2)) := by
  rw [cosineTransform_even_half _ (by simp) a,← integral_exp_cos_half hb a]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [abs_of_pos (show 0 < x from hx)]

theorem logCosineMode_transform (θ a : ℝ) (n : ℕ) :
    cosineTransform (logCosineMode θ n) a =
      2 * (cos (((n+1:ℕ):ℝ)*θ)/(((n+1:ℕ):ℝ)^2+a^2)) := by
  have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
  have h := expAbs_cosineTransform hn a
  rw [cosineTransform] at h ⊢
  simp only [logCosineMode,mul_assoc]
  rw [integral_const_mul,h]
  field_simp

theorem logRemainder_transform (θ a : ℝ) :
    HasSum (fun n : ℕ => 2 * (cos (((n+1:ℕ):ℝ)*θ)/(((n+1:ℕ):ℝ)^2+a^2)))
      (cosineTransform (logRemainder θ) a) := by
  let F (n : ℕ) (x : ℝ) := logCosineMode θ n x * cos (a*x)
  have hb (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ logCosineMode 0 n x := by
    rw [show F n x = logCosineMode θ n x * cos (a*x) from rfl,norm_mul]
    have hc : ‖cos (a*x)‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using abs_cos_le_one (a*x)
    exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans (logCosineMode_bound θ n x)
  have hi (n : ℕ) : Integrable (F n) := by
    refine (logCosineMode_zero_integrable n).mono' ?_ (Eventually.of_forall (hb n))
    unfold F logCosineMode
    fun_prop
  have hn : Summable (fun n : ℕ => ∫ x, ‖F n x‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      ?_ logCosineMode_zero_summable
    exact fun n => integral_mono (hi n).norm (logCosineMode_zero_integrable n) (hb n)
  have hu : (∫ x, ∑' n, F n x) = cosineTransform (logRemainder θ) a := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    exact ((logRemainder_series θ hx).mul_right (cos (a*x))).tsum_eq
  rw [← hu]
  exact (hasSum_integral_of_summable_integral_norm hi hn).congr_fun
    (fun n => (logCosineMode_transform θ a n).symm)

end XXZ.Step70.Angles
end

/-! Step 68, step68_exact.md §3. Apply Mathlib's Poisson summation
formula to exp(-2π a |x|) on the real line. The Fourier coefficients
give precisely the denominators in the transform of |x|/2 − K(x,θ). -/
noncomputable section
open Real Set MeasureTheory Filter Asymptotics Topology
open scoped FourierTransform
namespace XXZ.Step70.Angles

def expProfile (a x : ℝ) : ℂ := (Real.exp (-(2*π*a) * |x|) : ℝ)

variable {a : ℝ}

theorem expProfile_fourier (ha : 0 < a) (w : ℝ) :
    𝓕 (expProfile a) w = ((a/π / (w^2+a^2) : ℝ) : ℂ) := by
  have hb : 0 < 2*π*a := by positivity
  unfold expProfile
  rw [cosineTransform_fourier (expAbs_integrable hb) (by simp),expAbs_cosineTransform hb]
  congr 1
  rw [show (2*π*a)^2 + (2*π*w)^2 = (2*π)^2*(w^2+a^2) by ring]
  field_simp

theorem expProfile_decay (ha : 0 < a) :
    expProfile a =O[cocompact ℝ] (fun x : ℝ => |x|^(-(2:ℝ))) := by
  have hb : 0 < 2*π*a := by positivity
  have h := ((isLittleO_exp_neg_mul_rpow_atTop hb (-2)).isBigO).comp_tendsto
    (tendsto_norm_cocompact_atTop (E:=ℝ))
  simpa only [Function.comp_def,Real.norm_eq_abs,expProfile,isBigO_iff,isBigOWith_iff,
    Complex.norm_real] using h

theorem expProfile_summable (ha : 0 < a) :
    Summable (fun n : ℤ => 𝓕 (expProfile a) n) := by
  have ht := ((logRemainder_transform 0 a).summable.mul_left (a/π/2))
  have hn : Summable (fun n : ℕ => a/π/((n:ℝ)^2+a^2)) := by
    refine (summable_nat_add_iff 1).mp (ht.congr ?_)
    intro n
    rw [mul_zero,cos_zero]
    ring
  simp_rw [expProfile_fourier ha]
  rw [Complex.summable_ofReal,summable_int_iff_summable_nat_and_neg]
  simpa only [Int.cast_natCast,Int.cast_neg,neg_sq] using And.intro hn hn

theorem expProfile_periodic (ha : 0 < a) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n : ℤ => expProfile a (x+n))
      ((cosh ((π - 2*π*x)*a) / sinh (π*a) : ℝ) : ℂ) := by
  let b := 2*π*a
  have hb : 0 < b := by unfold b; positivity
  have ht := hasSum_geometric_of_lt_one (exp_pos (-b)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  have h := ((ht.mul_left (exp (-b*x))).int_rec (ht.mul_left (exp (-b*(1-x)))))
  have hq : exp (-b*x) * (1-exp (-b))⁻¹ + exp (-b*(1-x)) * (1-exp (-b))⁻¹ =
      cosh ((π-2*π*x)*a)/sinh (π*a) := by
    have hk : cosh ((π-2*π*x)*a) =
        (exp (-b*x)+exp (-b*(1-x))) * (exp (π*a)/2) := by
      rw [cosh_eq,← mul_div_assoc,add_mul,← exp_add,← exp_add]
      unfold b
      rw [show -(2*π*a)*x+π*a = (π-2*π*x)*a by ring,
        show -(2*π*a)*(1-x)+π*a = -((π-2*π*x)*a) by ring]
    have hv : sinh (π*a) = (1-exp (-b)) * (exp (π*a)/2) := by
      rw [sinh_eq,← mul_div_assoc,sub_mul,one_mul,← exp_add]
      unfold b
      rw [show -(2*π*a)+π*a = -(π*a) by ring]
    rw [hk,hv,mul_div_mul_right _ _ (by positivity),← add_mul,div_eq_mul_inv]
  rw [← hq]
  apply (Complex.hasSum_ofReal.mpr h).congr_fun
  intro n
  symm
  cases n with
  | ofNat m =>
    have hp := add_nonneg hx.1 (Nat.cast_nonneg (α:=ℝ) m)
    change ((exp (-b*x)*exp (-b)^m:ℝ):ℂ) = _
    rw [expProfile,Int.ofNat_eq_natCast,Int.cast_natCast,abs_of_nonneg hp,← exp_nat_mul,
      ← exp_add,show -(2*π*a)* (x + m) = -b*x + m*(-b) by unfold b; ring]
  | negSucc m =>
    have hp : x + -((m:ℝ)+1) ≤ 0 := by linarith [hx.2,Nat.cast_nonneg (α:=ℝ) m]
    change ((exp (-b*(1-x))*exp (-b)^m:ℝ):ℂ) = _
    rw [expProfile,Int.cast_negSucc,Nat.cast_add,Nat.cast_one,abs_of_nonpos hp,← exp_nat_mul,← exp_add,
      show -(2*π*a)* -(x + -((m:ℝ)+1)) = -b*(1-x) + m*(-b) by unfold b; ring]

theorem expProfile_cosine_sum (ha : 0 < a) {θ : ℝ} (hθ : θ ∈ Icc 0 (2*π)) :
    HasSum (fun n : ℤ => a/π / ((n:ℝ)^2+a^2) * cos ((n:ℝ)*θ))
      (cosh ((π-θ)*a)/sinh (π*a)) := by
  let x := θ/(2*π)
  have hπ : 0 < 2*π := by positivity
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hθ.1 hπ.le,(div_le_one hπ).mpr hθ.2⟩
  have he : 2*π*x = θ := mul_div_cancel₀ _ hπ.ne'
  let F (n : ℤ) := 𝓕 (expProfile a) n * fourier n (x : UnitAddCircle)
  have hfourier (n : ℤ) : fourier n (x : UnitAddCircle) =
      Complex.exp (((n*θ:ℝ):ℂ)*Complex.I) := by
    rw [fourier_coe_apply,show θ = 2*π*x from he.symm]
    push_cast
    congr 1
    ring
  have hF : Summable F := by
    refine (expProfile_summable ha).norm.of_norm_bounded ?_
    intro n
    simp only [F,norm_mul,hfourier,Complex.norm_exp_ofReal_mul_I,mul_one,le_refl]
  have hv := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (f:=expProfile a) (by unfold expProfile; fun_prop) (by norm_num : 1 < (2:ℝ))
    (expProfile_decay ha) (expProfile_summable ha) x
  have hu := expProfile_periodic ha hx
  rw [he] at hu
  have ht := hF.hasSum
  have hsum : (∑' n, F n) = ((cosh ((π-θ)*a)/sinh (π*a):ℝ):ℂ) := hv.symm.trans hu.tsum_eq
  rw [hsum] at ht
  have hr := Complex.hasSum_re ht
  rw [Complex.ofReal_re] at hr
  refine hr.congr_fun fun n => ?_
  rw [show F n = 𝓕 (expProfile a) n * fourier n (x : UnitAddCircle) from rfl,
    expProfile_fourier ha,hfourier,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

end XXZ.Step70.Angles
end

/-! Step 68, step68_exact.md §3. The linear part |x|/2 contributes
one to the symbol of the second derivative. The remainder is integrable,
so its cosine transform is an ordinary integral. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

def cylinderSymbol (θ a : ℝ) :=
  1 + a^2 * cosineTransform (logRemainder θ) a

theorem cylinderSymbol_eq {a θ : ℝ} (ha : 0 < a) (hθ : θ ∈ Icc 0 (2*π)) :
    cylinderSymbol θ a = π*a*cosh ((π-θ)*a)/sinh (π*a) := by
  have h := (expProfile_cosine_sum ha hθ).nat_add_neg
  have h1 := ((hasSum_nat_add_iff' 1).mpr h).mul_left (π*a)
  have hm : a/π / (0^2+a^2) * cos (0*θ) = 1/(π*a) := by
    rw [zero_pow (by decide : 2 ≠ 0),zero_add,zero_mul,cos_zero,mul_one]
    field_simp
  simp only [Finset.sum_range_one,Int.cast_zero,Nat.cast_zero,Int.cast_neg,neg_zero,hm] at h1
  have hh := (logRemainder_transform θ a).mul_left (a^2)
  have he : a^2 * cosineTransform (logRemainder θ) a =
      (π*a) * (cosh ((π-θ)*a)/sinh (π*a) + 1/(π*a) - (1/(π*a)+1/(π*a))) := by
    refine hh.unique (h1.congr_fun ?_)
    intro n
    simp only [Int.cast_natCast,neg_sq,neg_mul,cos_neg]
    ring_nf
    field_simp
  rw [cylinderSymbol,he]
  have hp := sinh_pos_iff.mpr (mul_pos pi_pos ha)
  field_simp
  ring

theorem cylinderSymbol_center {a : ℝ} (ha : 0 < a) :
    cylinderSymbol 0 a = π*a*cosh (π*a)/sinh (π*a) := by
  rw [cylinderSymbol_eq ha ⟨le_rfl,by positivity⟩,sub_zero]

theorem cylinderSymbol_index {a : ℝ} (ha : 0 < a) {s i : ℕ} (hs : 0 < s) (hi : i ≤ 2*s) :
    cylinderSymbol (π*i/s) a =
      π*a*cosh (((s:ℝ)-i)*(π*a/s))/sinh (π*a) := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hθ : π*i/s ∈ Icc (0:ℝ) (2*π) := by
    refine ⟨by positivity,(div_le_iff₀ hs').mpr ?_⟩
    have h : (i:ℝ) ≤ 2*s := by exact_mod_cast hi
    nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  rw [cylinderSymbol_eq ha hθ,show (π - π*i/s)*a = ((s:ℝ)-i)*(π*a/s) by field_simp]

end XXZ.Step70.Angles
end

/-! Step 68, step68_exact.md §3. The linear part is recovered by
integrating (1 − cos(a x))/a². First evaluate the integral for x=1
using the elementary Laplace integral of t exp(−a t). -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

def linearFrequency (x a : ℝ) := (1-cos (a*x))/a^2

theorem linearFrequency_nonneg (x a : ℝ) : 0 ≤ linearFrequency x a :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)

private def laplaceDiff (t a : ℝ) := t * (exp (-t*a)-exp (-t*a)*cos (1*a))

private theorem laplaceDiff_data {t : ℝ} (ht : 0 < t) :
    Integrable (laplaceDiff t) positiveAxis ∧
    (∫ a, laplaceDiff t a ∂positiveAxis) = (1+t^2)⁻¹ := by
  have h1 : Integrable (fun a => exp (-t*a)) positiveAxis :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0
  have h2 : Integrable (fun a => exp (-t*a)*cos (1*a)) positiveAxis := by
    refine h1.mono' (by fun_prop) ?_
    refine Eventually.of_forall fun a => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  refine ⟨(h1.sub h2).const_mul _,?_⟩
  unfold laplaceDiff
  rw [integral_const_mul,integral_sub h1 h2,positiveAxis,integral_exp_mul_Ioi (neg_neg_of_pos ht),
    integral_exp_cos_half ht,mul_zero,exp_zero]
  field_simp
  ring

private theorem laplaceDiff_integrable :
    Integrable (Function.uncurry laplaceDiff) (positiveAxis.prod positiveAxis) := by
  refine (integrable_prod_iff (by unfold Function.uncurry laplaceDiff; fun_prop)).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (laplaceDiff_data ht).1
  refine integrable_inv_one_add_sq.restrict.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hp (a : ℝ) : 0 ≤ laplaceDiff t a := mul_nonneg ht'.le
    (sub_nonneg.mpr (mul_le_of_le_one_right (exp_pos _).le (cos_le_one _)))
  simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (hp _)]
  exact (laplaceDiff_data ht').2.symm

private theorem laplaceDiff_second {a : ℝ} (ha : 0 < a) :
    (∫ t, laplaceDiff t a ∂positiveAxis) = linearFrequency 1 a := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ha
  rw [show (2:ℝ)-1 = 1 by norm_num,rpow_two,Gamma_two,mul_one,div_pow,one_pow] at he
  have h (t : ℝ) : laplaceDiff t a = (1-cos a)*(t*exp (-(a*t))) := by
    rw [laplaceDiff,one_mul,show -t*a = -(a*t) by ring]
    ring
  simp_rw [h]
  rw [positiveAxis,integral_const_mul,linearFrequency,mul_one]
  have ht : (∫ t in Ioi (0:ℝ), t*exp (-(a*t))) = 1/a^2 := by simpa using he
  rw [ht,mul_one_div]

theorem linearFrequency_one :
    (∫ a, linearFrequency 1 a ∂positiveAxis) = π/2 := by
  have h := integral_integral_swap laplaceDiff_integrable
  have h1 : (∫ t, ∫ a, laplaceDiff t a ∂positiveAxis ∂positiveAxis) =
      ∫ t, (1+t^2)⁻¹ ∂positiveAxis := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (laplaceDiff_data ht).2
  have h2 : (∫ a, ∫ t, laplaceDiff t a ∂positiveAxis ∂positiveAxis) =
      ∫ a, linearFrequency 1 a ∂positiveAxis := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact laplaceDiff_second ha
  rw [← h2,← h,h1,positiveAxis,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero]

theorem linearFrequency_integral (x : ℝ) :
    (∫ a, linearFrequency x a ∂positiveAxis) = π * (|x|/2) := by
  by_cases hx : x = 0
  · simp [hx,linearFrequency]
  have hx' := abs_pos.mpr hx
  have hl (a : ℝ) : linearFrequency x a = |x|^2 * linearFrequency 1 (|x| * a) := by
    have hc : cos (|x| * a) = cos (a*x) := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h,mul_comm]
      · rw [abs_of_nonpos h,neg_mul,cos_neg,mul_comm]
    rw [linearFrequency,linearFrequency,mul_one,hc,mul_pow]
    by_cases ha : a = 0
    · simp [ha]
    field_simp
  simp_rw [hl]
  have ht := linearFrequency_one
  rw [positiveAxis] at ht ⊢
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ hx',mul_zero,ht,smul_eq_mul]
  field_simp

theorem linearFrequency_integrable (x : ℝ) :
    Integrable (linearFrequency x) positiveAxis := by
  by_cases hx : x = 0
  · simp [hx,show linearFrequency 0 = 0 by ext; simp [linearFrequency]]
  by_contra h
  have ht := linearFrequency_integral x
  rw [integral_undef h] at ht
  exact (show 0 < π * (|x|/2) by positivity).ne ht

end XXZ.Step70.Angles
end
