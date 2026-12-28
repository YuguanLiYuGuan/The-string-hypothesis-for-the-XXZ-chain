import XXZ.PhaseFourGAnglePotentialIntegrals

/-! Step 68, step68_exact.md §3. The linear part of each weighted
term gives an integrable difference of the mass and a cosine transform.
This is proved before combining terms at frequency zero. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

section General

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {w q : X → ℝ}

theorem linearFrequency_weighted (hw : Integrable w μ) (hq : Measurable q)
    (hi : Integrable (fun z => w z * |q z|) μ) :
    let H := fun a : ℝ => ((∫ z, w z ∂μ) - (∫ z, w z * cos (a*q z) ∂μ))/a^2
    Integrable H positiveAxis ∧ (∫ z, w z * (|q z|/2) ∂μ) = (∫ a, H a ∂positiveAxis)/π := by
  let F (z : X) (a : ℝ) := w z * linearFrequency (q z) a
  have hF : Integrable (Function.uncurry F) (μ.prod positiveAxis) := by
    have hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod positiveAxis) := by
      unfold Function.uncurry F linearFrequency
      exact hw.aestronglyMeasurable.comp_fst.mul ((show Measurable
        (fun p : X × ℝ => (1 - cos (p.2*q p.1))/p.2^2) by fun_prop).aestronglyMeasurable)
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun z =>
      (linearFrequency_integrable (q z)).const_mul (w z),?_⟩
    refine (hi.norm.mul_const (π/2)).congr (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry,F,norm_mul,Real.norm_eq_abs,abs_of_nonneg
      (linearFrequency_nonneg _ _),abs_abs,integral_const_mul,linearFrequency_integral]
    ring
  have h₁ (z : X) : (∫ a, F z a ∂positiveAxis) = π*(w z*(|q z|/2)) := by
    rw [show F z = fun a => w z * linearFrequency (q z) a from rfl,integral_const_mul,
      linearFrequency_integral]
    ring
  have h₂ (a : ℝ) : (∫ z, F z a ∂μ) =
      ((∫ z, w z ∂μ) - (∫ z, w z*cos (a*q z) ∂μ))/a^2 := by
    have hu : Integrable (fun z => w z*cos (a*q z)) μ := by
      refine hw.norm.mono' (hw.aestronglyMeasurable.mul (by fun_prop)) ?_
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_cos_le_one (a*q z))
    unfold F linearFrequency
    simp_rw [← mul_div_assoc,mul_sub,mul_one]
    rw [integral_div,integral_sub hw hu]
  have hI : Integrable (fun a => ∫ z, F z a ∂μ) positiveAxis := hF.integral_prod_right
  have h := integral_integral_swap hF
  simp_rw [h₂] at hI h
  simp_rw [h₁] at h
  rw [integral_const_mul] at h
  refine ⟨hI,?_⟩
  rw [eq_div_iff pi_ne_zero,mul_comm]
  exact h

end General

variable {f g : ℝ → ℝ}

theorem AxisDensity.absolute_moment (hf : AxisDensity f) :
    Integrable (fun x => f x * |x|) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine (integrable_abs_exp.const_mul C).mono'
    (hf.measurable.aestronglyMeasurable.mul (by fun_prop)) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_abs]
  exact (mul_le_mul_of_nonneg_right (hC x) (abs_nonneg x)).trans_eq (by ring)

theorem AxisDensity.pair_moment (hf : AxisDensity f) (hg : AxisDensity g) :
    Integrable (fun z : ℝ × ℝ => f z.1*g z.2*|z.1-z.2|) (volume.prod volume) := by
  have h₁ := hf.absolute_moment.norm.mul_prod hg.integrable.norm
  have h₂ := hf.integrable.norm.mul_prod hg.absolute_moment.norm
  refine (h₁.add h₂).mono' ?_ ?_
  · exact (((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)).mul
      (by fun_prop)).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_abs]
  exact (mul_le_mul_of_nonneg_left (abs_sub z.1 z.2)
    (mul_nonneg (abs_nonneg (f z.1)) (abs_nonneg (g z.2)))).trans_eq (by ring)

theorem cosineTransform_pair (hf : AxisDensity f) (hg : AxisDensity g) (a : ℝ) :
    (∫ z : ℝ × ℝ, f z.1 * g z.2 * cos (a*(z.1-z.2)) ∂(volume.prod volume)) =
      cosineTransform f a * cosineTransform g a := by
  have hi : Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 * cos (a*(z.1-z.2)))
      (volume.prod volume) := by
    refine (hf.integrable.mul_prod hg.integrable).norm.mono' ?_ ?_
    · exact (((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)).mul
        (by fun_prop)).aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_cos_le_one (a*(z.1-z.2)))
  have h (y : ℝ) : (∫ x, f x*g y*cos (a*(x-y))) = cosineTransform f a * (g y*cos (a*y)) := by
    simp_rw [mul_comm (f _) (g y),mul_assoc (g y),sub_eq_add_neg]
    rw [integral_const_mul,cosineTransform_shift hf.integrable hf.even,mul_neg,cos_neg]
    ring
  rw [integral_prod_symm _ hi]
  simp_rw [h]
  rw [integral_const_mul]
  rfl

theorem linearFrequency_single (hf : AxisDensity f) :
    let H := fun a : ℝ => ((∫ x, f x) - cosineTransform f a)/a^2
    Integrable H positiveAxis ∧ (∫ x, f x * (|x|/2)) = (∫ a, H a ∂positiveAxis)/π :=
  linearFrequency_weighted hf.integrable measurable_id hf.absolute_moment

theorem linearFrequency_pair (hf : AxisDensity f) (hg : AxisDensity g) :
    let H := fun a : ℝ => ((∫ x, f x)*(∫ x, g x) - cosineTransform f a*cosineTransform g a)/a^2
    Integrable H positiveAxis ∧
      (∫ z : ℝ × ℝ, f z.1*g z.2*(|z.1-z.2|/2) ∂(volume.prod volume)) =
        (∫ a, H a ∂positiveAxis)/π := by
  have h := linearFrequency_weighted (hf.integrable.mul_prod hg.integrable)
    (show Measurable (fun z : ℝ × ℝ => z.1-z.2) by fun_prop) (hf.pair_moment hg)
  simp only [integral_prod_mul,cosineTransform_pair hf hg] at h
  exact h

end XXZ.Step70.Angles
end

/-! Step 68, step68_exact.md §3. All formulas use the positive
frequency half-axis and the factor 1/π. The mass terms are still
present here, so each displayed integral converges separately. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

structure FrequencyIntegral (F : ℝ → ℝ) (value : ℝ) : Prop where
  integrable : Integrable F positiveAxis
  eq : value = (∫ a, F a ∂positiveAxis)/π

namespace FrequencyIntegral

variable {F G : ℝ → ℝ} {v w : ℝ}

theorem add (hf : FrequencyIntegral F v) (hg : FrequencyIntegral G w) :
    FrequencyIntegral (fun a => F a + G a) (v+w) := by
  refine ⟨hf.integrable.add hg.integrable,?_⟩
  rw [integral_add hf.integrable hg.integrable,hf.eq,hg.eq,add_div]

theorem sub (hf : FrequencyIntegral F v) (hg : FrequencyIntegral G w) :
    FrequencyIntegral (fun a => F a - G a) (v-w) := by
  refine ⟨hf.integrable.sub hg.integrable,?_⟩
  rw [integral_sub hf.integrable hg.integrable,hf.eq,hg.eq,sub_div]

theorem const_mul (hf : FrequencyIntegral F v) (d : ℝ) :
    FrequencyIntegral (fun a => d * F a) (d*v) := by
  refine ⟨hf.integrable.const_mul _,?_⟩
  rw [integral_const_mul,hf.eq,mul_div_assoc]

theorem sum {ι : Type*} {f : ι → ℝ → ℝ} {u : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, FrequencyIntegral (f i) (u i)) :
    FrequencyIntegral (fun a => ∑ i ∈ s, f i a) (∑ i ∈ s, u i) := by
  refine ⟨integrable_finsetSum s (fun i hi => (h i hi).integrable),?_⟩
  rw [integral_finsetSum s (fun i hi => (h i hi).integrable),Finset.sum_div]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).eq)

theorem congr (hf : FrequencyIntegral F v)
    (h : ∀ a : ℝ, 0 < a → F a = G a) (he : v = w) : FrequencyIntegral G w := by
  have hu : F =ᵐ[positiveAxis] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact h a ha
  exact ⟨hf.integrable.congr hu,he.symm.trans (hf.eq.trans
    (congrArg (fun z : ℝ => z/π) (integral_congr_ae hu)))⟩

end FrequencyIntegral

def kernelFrequency (M : ℝ) (T : ℝ → ℝ) (c θ a : ℝ) :=
  c*(M - T a * cylinderSymbol θ (a/c))/a^2

theorem kernelFrequency_eq (M : ℝ) (T : ℝ → ℝ) (θ : ℝ) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    c*((M-T a)/a^2) - T a * cosineTransform (fun x => logRemainder θ (c*x)) a =
      kernelFrequency M T c θ a := by
  rw [kernelFrequency,cylinderSymbol,cosineTransform_scale _ hc]
  field_simp
  ring

variable {f g : ℝ → ℝ}

theorem axisSingle_frequency (hf : AxisDensity f) (hF : InvertibleProfile f) (θ : ℝ) :
    FrequencyIntegral (kernelFrequency (∫ x, f x) (cosineTransform f) 1 θ) (axisSingle f θ) := by
  have hi := logRemainder_integrable θ
  have hL : FrequencyIntegral (fun a => ((∫ x, f x)-cosineTransform f a)/a^2)
      (∫ x, f x*(|x|/2)) := ⟨(linearFrequency_single hf).1,(linearFrequency_single hf).2⟩
  have hR : FrequencyIntegral
      (fun a => cosineTransform f a * cosineTransform (logRemainder θ) a)
      (∫ x, f x*logRemainder θ x) := by
    refine ⟨(transform_mul_integrable hF hi).restrict,?_⟩
    simpa only [sub_zero,mul_zero,cos_zero,mul_one] using
      hF.integral_shift hf.even hi (logRemainder_even θ) 0
  refine (hL.sub hR).congr ?_ ?_
  · intro a ha
    simpa only [one_mul] using kernelFrequency_eq (∫ x, f x) (cosineTransform f) θ one_pos ha
  · have hl : Integrable (fun x => f x*(|x|/2)) := by
      simpa only [mul_div_assoc] using hf.absolute_moment.div_const 2
    have he (x : ℝ) : f x*logRemainder θ x = f x*(|x|/2) - f x*cylinderLog x θ := by
      rw [logRemainder,mul_sub]
    simp_rw [he]
    rw [integral_sub hl (hf.single_integrable θ),sub_sub_cancel,axisSingle]

theorem pair_frequency (hf : AxisDensity f) (hg : AxisDensity g)
    (hF : InvertibleProfile f) {k : ℝ → ℝ} (hk : Integrable k) (hk' : ∀ x, k (-x) = k x)
    (hi : Integrable (fun z : ℝ × ℝ => f z.1*g z.2*k (z.1-z.2)) (volume.prod volume)) :
    FrequencyIntegral (fun a => cosineTransform f a * cosineTransform g a * cosineTransform k a)
      (∫ z : ℝ × ℝ, f z.1*g z.2*k (z.1-z.2) ∂(volume.prod volume)) := by
  have ht := transform_mul_integrable hF hk
  refine ⟨Integrable.restrict ?_,hF.integral_pair hf.even hg.integrable hk hk' hi⟩
  refine (ht.norm.mul_const (∫ x, ‖g x‖)).mono' ?_ ?_
  · exact (((cosineTransform_continuous hf.integrable).mul
      (cosineTransform_continuous hg.integrable)).mul
      (cosineTransform_continuous hk)).aestronglyMeasurable
  refine Eventually.of_forall fun a => ?_
  rw [mul_right_comm,norm_mul]
  exact mul_le_mul_of_nonneg_left (cosineTransform_bound hg.integrable a) (norm_nonneg _)

theorem axisPair_frequency (hf : AxisDensity f) (hg : AxisDensity g)
    (hF : InvertibleProfile f) {c : ℝ} (hc : 1 ≤ c) (θ : ℝ) :
    FrequencyIntegral (kernelFrequency ((∫ x, f x)*(∫ y, g y))
      (fun a => cosineTransform f a * cosineTransform g a) c θ) (axisPair f g c θ) := by
  have hc' := one_pos.trans_le hc
  let k (x : ℝ) := logRemainder θ (c*x)
  have hk : Integrable k := (logRemainder_integrable θ).comp_mul_left' hc'.ne'
  have hk' (x : ℝ) : k (-x) = k x := by simp only [k,mul_neg,logRemainder_even]
  let L (z : ℝ × ℝ) := f z.1*g z.2*(|z.1-z.2|/2)
  have hL : FrequencyIntegral
      (fun a => ((∫ x, f x)*(∫ x, g x) - cosineTransform f a*cosineTransform g a)/a^2)
      (∫ z, L z ∂(volume.prod volume)) :=
    ⟨(linearFrequency_pair hf hg).1,(linearFrequency_pair hf hg).2⟩
  have hl : Integrable L (volume.prod volume) := by
    simpa only [mul_div_assoc,L] using (hf.pair_moment hg).div_const 2
  have he (z : ℝ × ℝ) :
      f z.1*g z.2*k (z.1-z.2) = c*L z - axisTerm f g c θ z := by
    unfold k L
    rw [logRemainder,abs_mul,abs_of_pos hc',axisTerm]
    ring
  have hi : Integrable (fun z : ℝ × ℝ => f z.1*g z.2*k (z.1-z.2)) (volume.prod volume) := by
    simp_rw [he]
    exact (hl.const_mul _).sub (hf.pair_integrable hg hc θ)
  have hR := pair_frequency hf hg hF hk hk' hi
  refine ((hL.const_mul c).sub hR).congr (fun a ha =>
    kernelFrequency_eq ((∫ x, f x)*(∫ y, g y))
      (fun t => cosineTransform f t * cosineTransform g t) θ hc' ha) ?_
  simp_rw [he]
  rw [integral_sub (hl.const_mul _) (hf.pair_integrable hg hc θ),integral_const_mul,
    sub_sub_cancel,axisPair]

theorem reference_frequency {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) :
    FrequencyIntegral (fun a => 2 * ((cylinderSymbol θ a - 1)/a^2)) (-2*cylinderLog 0 θ) := by
  have h : FrequencyIntegral (cosineTransform (logRemainder θ)) (-cylinderLog 0 θ) :=
    ⟨(logRemainder_transform_integrable hθ).restrict,cylinderLog_origin_fourier hθ⟩
  refine (h.const_mul 2).congr ?_ (by ring)
  intro a ha
  rw [cylinderSymbol,add_sub_cancel_left]
  field_simp

end XXZ.Step70.Angles
end
