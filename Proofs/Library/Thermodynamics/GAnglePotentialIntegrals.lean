import XXZ.PhaseFourGAnglePotentialTransform

/-! Step 68, step68_exact.md §3, formula (4). The derivative of
|x|/2 − K(x,π−πA) with respect to A is π² times the density kernel.
The same local bound for the Euclidean densities justifies
differentiation of the cosine integral. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

variable {A a : ℝ}

theorem logRemainder_deriv (hA : |A| < 1) (x : ℝ) :
    HasDerivAt (fun B => logRemainder (π-π*B) x) (π^2*densityKernel A x) A := by
  have he (B : ℝ) : logRemainder (π-π*B) x =
      |x|/2 - log (2*cosh x + 2*cos (π*B))/2 := by
    rw [logRemainder,cylinderLog,cos_pi_sub,mul_neg,sub_neg_eq_add]
  have hd : 0 < 2*cosh x + 2*cos (π*A) := by linarith [densityKernel_denom hA x]
  have h := ((((((hasDerivAt_id' A).const_mul π).cos.const_mul 2).const_add (2*cosh x)).log
    hd.ne').div_const 2).const_sub (|x|/2)
  simp_rw [he]
  convert h using 1
  rw [densityKernel,show 2*cosh x + 2*cos (π*A) = 2*(cosh x + cos (π*A)) by ring]
  have hn := densityKernel_denom hA x
  field_simp

theorem logRemainder_transform_deriv (hA : |A| < 1) (a : ℝ) :
    HasDerivAt (fun B => cosineTransform (logRemainder (π-π*B)) a)
      (π^2*cosineTransform (densityKernel A) a) A := by
  obtain ⟨R,hR,h1⟩ := exists_between hA
  have h0 : R ∈ Ico (0:ℝ) 1 := ⟨(abs_nonneg A).trans hR.le,h1⟩
  let F (B x : ℝ) := logRemainder (π-π*B) x * cos (a*x)
  let D (B x : ℝ) := π^2 * densityKernel B x * cos (a*x)
  let b (x : ℝ) := π^2 * (densityBound R * R) * exp (-|x|)
  have hf (B : ℝ) : Integrable (F B) := by
    refine (logRemainder_integrable (π-π*B)).norm.mono' ?_ ?_
    · unfold F logRemainder cylinderLog
      fun_prop
    exact Eventually.of_forall fun x => by
      rw [show F B x = logRemainder (π-π*B) x * cos (a*x) from rfl,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_cos_le_one (a*x))
  have hm : AEStronglyMeasurable (D A) volume := by unfold D densityKernel; fun_prop
  have hs : {B : ℝ | |B| < R} ∈ 𝓝 A :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hR
  have hb : ∀ᵐ x : ℝ, ∀ B : ℝ, |B| < R → ‖D B x‖ ≤ b x := by
    refine Eventually.of_forall fun x B hB => ?_
    have hp := densityBound_pos h0
    have hu := (densityKernel_bound h0 hB.le x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB.le hp.le) (exp_pos _).le)
    rw [show D B x = π^2 * densityKernel B x * cos (a*x) from rfl,
      Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact ((mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left hu (sq_nonneg _))).trans_eq (by unfold b; ring)
  have hd : ∀ᵐ x : ℝ, ∀ B : ℝ, |B| < R → HasDerivAt (fun u => F u x) (D B x) B :=
    Eventually.of_forall fun x _ hB => (logRemainder_deriv (hB.trans h1) x).mul_const _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=b)
    hs (Eventually.of_forall fun B => (hf B).aestronglyMeasurable) (hf A) hm hb
    (integrable_exp_neg_abs.const_mul _) hd).2
  have he : (∫ x, D A x) = π^2*cosineTransform (densityKernel A) a := by
    simp only [D,mul_assoc,integral_const_mul,cosineTransform]
  rw [he] at h
  exact h

theorem densityKernel_transform (hA : |A| < 1) (ha : 0 < a) :
    cosineTransform (densityKernel A) a = sinh (π*A*a)/sinh (π*a) := by
  have hd := ((logRemainder_transform_deriv hA a).const_mul (a^2)).const_add 1
  have he : (fun B => π*a*cosh (π*B*a)/sinh (π*a)) =ᶠ[𝓝 A]
      (fun B => cylinderSymbol (π-π*B) a) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hA] with B hB
    have h : |B| < 1 := hB
    have hθ : π-π*B ∈ Icc (0:ℝ) (2*π) := by
      rcases abs_lt.mp h with ⟨h0,h1⟩
      constructor <;> nlinarith [pi_pos]
    rw [cylinderSymbol_eq ha hθ,sub_sub_cancel]
  have hh := hd.congr_of_eventuallyEq he
  have ht := (((((hasDerivAt_id' A).const_mul π).mul_const a).cosh).const_mul
    (π*a)).div_const (sinh (π*a))
  have hu := hh.unique ht
  have hv := sinh_pos_iff.mpr (mul_pos pi_pos ha)
  field_simp at hu ⊢
  nlinarith [hu]

end XXZ.Step70.Angles
end

/-! Step 68, step68_exact.md §3. Fourier inversion for even integrable
functions under the manuscript's normalization. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped FourierTransform
namespace XXZ.Step70.Angles

variable {f : ℝ → ℝ}

theorem integrable_mul_cos (hf : Integrable f) (a : ℝ) :
    Integrable (fun x => f x * cos (a*x)) := by
  refine hf.norm.mono' (AEStronglyMeasurable.mul hf.aestronglyMeasurable (by fun_prop)) ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_cos_le_one (a*x))

theorem cosineTransform_continuous (hf : Integrable f) : Continuous (cosineTransform f) := by
  refine continuous_of_dominated (fun a => (integrable_mul_cos hf a).aestronglyMeasurable)
    ?_ hf.norm (Eventually.of_forall fun x => by fun_prop)
  intro a
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_cos_le_one (a*x))

theorem cosineTransform_neg (f : ℝ → ℝ) (a : ℝ) : cosineTransform f (-a) = cosineTransform f a := by
  simp only [cosineTransform,neg_mul,cos_neg]

private theorem inversion_aux {F G : ℝ → ℂ} (hf : Integrable F) (hg : Integrable G)
    (he : 𝓕 F = G) {x : ℝ} (hc : ContinuousAt F x) : 𝓕 G (-x) = F x := by
  have hi : Integrable (𝓕 F) := he.symm ▸ hg
  rw [← Real.fourierInv_eq_fourier_neg,← he]
  exact hf.fourierInv_fourier_eq hi hc

theorem cosineTransform_inversion (hf : Integrable f) (he : ∀ x, f (-x) = f x)
    (ht : Integrable (cosineTransform f)) {x : ℝ} (hc : ContinuousAt f x) :
    f x = (∫ a in Ioi (0:ℝ), cosineTransform f a * cos (a*x))/π := by
  have hπ : 0 < 2*π := by positivity
  let T (w : ℝ) := cosineTransform f (2*π*w)
  have hT : Integrable T := ht.comp_mul_left' hπ.ne'
  have hTe (w : ℝ) : T (-w) = T w := by unfold T; rw [mul_neg,cosineTransform_neg]
  have hF : 𝓕 (fun u => (f u:ℂ)) = fun w => (T w:ℂ) := funext (cosineTransform_fourier hf he)
  have h := inversion_aux (F:=fun u => (f u:ℂ)) (G:=fun w => (T w:ℂ)) hf.ofReal
    hT.ofReal hF (x:=x) (Complex.continuous_ofReal.continuousAt.comp hc)
  rw [cosineTransform_fourier hT hTe,Complex.ofReal_inj] at h
  rw [← h,cosineTransform_even_half T hTe]
  let g (u : ℝ) := cosineTransform f u * cos (u*x)
  have hg (w : ℝ) : T w * cos (2*π*(-x)*w) = g (2*π*w) := by
    unfold g T
    rw [show 2*π*(-x)*w = -(2*π*w*x) by ring,cos_neg]
  simp_rw [hg]
  rw [integral_comp_mul_left_Ioi g 0 hπ,mul_zero,smul_eq_mul]
  change 2 * ((2*π)⁻¹ * ∫ u in Ioi (0:ℝ), g u) = (∫ u in Ioi (0:ℝ), g u)/π
  field_simp

theorem cosineTransform_apply_zero (f : ℝ → ℝ) : cosineTransform f 0 = ∫ x, f x := by
  simp [cosineTransform]

theorem cosineTransform_scale (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    cosineTransform (fun x => f (c*x)) a = cosineTransform f (a/c)/c := by
  let g (u : ℝ) := f u * cos (a/c*u)
  have he (x : ℝ) : f (c*x) * cos (a*x) = g (c*x) := by
    unfold g
    rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
  rw [cosineTransform,cosineTransform]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_eq_div]

end XXZ.Step70.Angles
end

/-! Step 68, step68_exact.md §3. At the reference point, 0 < θ < 2π,
the remainder has an integrable transform. Fourier inversion therefore
applies there without taking an auxiliary limit. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

theorem cosineTransform_bound {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) :
    |cosineTransform f a| ≤ ∫ x, ‖f x‖ := by
  refine (norm_integral_le_integral_norm (fun x => f x * cos (a*x))).trans ?_
  refine integral_mono (integrable_mul_cos hf a).norm hf.norm fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_cos_le_one (a*x))

variable {a θ : ℝ}

theorem cylinderSymbol_bound (ha : 0 < a) (hθ : θ ∈ Ioo 0 (2*π)) :
    |cylinderSymbol θ a| ≤ π/(π-|π-θ|) := by
  have hδ : 0 < π - |π-θ| := sub_pos.mpr (abs_lt.mpr
    ⟨by linarith [hθ.2],by linarith [hθ.1]⟩)
  have h₀ := sinh_pos_iff.mpr (mul_pos pi_pos ha)
  have hd := mul_pos hδ ha
  have hi := mul_le_mul_of_nonneg_right (self_le_sinh_iff.mpr hd.le)
    (cosh_pos (|π-θ| * a)).le
  have hj := mul_nonneg (cosh_pos ((π-|π-θ|)*a)).le
    (sinh_nonneg_iff.mpr (mul_nonneg (abs_nonneg (π-θ)) ha.le))
  have hx : (π-|π-θ|)*a * cosh ((π-θ)*a) ≤ sinh (π*a) := by
    rw [← cosh_abs ((π-θ)*a),abs_mul,abs_of_pos ha]
    have hk := sinh_add ((π-|π-θ|)*a) (|π-θ| * a)
    rw [show (π-|π-θ|)*a + |π-θ| * a = π*a by ring] at hk
    rw [hk]
    exact hi.trans (le_add_of_nonneg_right hj)
  rw [cylinderSymbol_eq ha (Ioo_subset_Icc_self hθ),abs_of_pos (div_pos
    (mul_pos (mul_pos pi_pos ha) (cosh_pos _)) h₀),div_le_div_iff₀ h₀ hδ]
  linarith [mul_le_mul_of_nonneg_left hx pi_pos.le]

theorem logRemainder_even (θ x : ℝ) : logRemainder θ (-x) = logRemainder θ x := by
  rw [logRemainder,logRemainder,abs_neg,cylinderLog_neg]

theorem logRemainder_transform_integrable (hθ : θ ∈ Ioo 0 (2*π)) :
    Integrable (cosineTransform (logRemainder θ)) := by
  let f := logRemainder θ
  let C := (∫ x, ‖f x‖) + (π/(π-|π-θ|)+1)
  have hf : Integrable f := logRemainder_integrable θ
  have hb (a : ℝ) (ha : 0 < a) : |cosineTransform f a| ≤ C*(1+a^2)⁻¹ := by
    have hu := cylinderSymbol_bound ha hθ
    have hv : |a^2 * cosineTransform f a| ≤ π/(π-|π-θ|)+1 := by
      rw [show a^2 * cosineTransform f a = cylinderSymbol θ a - 1 by
        unfold cylinderSymbol f; ring]
      exact (abs_sub _ _).trans (add_le_add hu (by norm_num))
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hv
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    unfold C
    linarith [cosineTransform_bound hf a]
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (cosineTransform_continuous hf).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with a ha
  rcases lt_or_gt_of_ne ha with h|h
  · simpa only [Real.norm_eq_abs,cosineTransform_neg,neg_sq] using hb (-a) (neg_pos.mpr h)
  · exact hb a h

theorem cylinderLog_origin_fourier (hθ : θ ∈ Ioo 0 (2*π)) :
    -cylinderLog 0 θ = (∫ a in Ioi (0:ℝ), cosineTransform (logRemainder θ) a)/π := by
  have hδ : |π-θ| < π := abs_lt.mpr ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
  have h := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (π-θ)) le_rfl hδ
  rw [cos_abs,cos_pi_sub,cos_pi] at h
  have hc : ContinuousAt (logRemainder θ) 0 := by
    unfold logRemainder cylinderLog
    have hp : 2*cosh 0 - 2*cos θ ≠ 0 := by rw [cosh_zero]; linarith
    have ht : ContinuousAt (fun u : ℝ => 2*cosh u - 2*cos θ) 0 := by fun_prop
    exact (continuous_abs.continuousAt.div_const (2:ℝ)).sub ((ht.log hp).div_const (2:ℝ))
  have hv := cosineTransform_inversion (logRemainder_integrable θ) (logRemainder_even θ)
    (logRemainder_transform_integrable hθ) hc
  simpa only [logRemainder,abs_zero,zero_div,zero_sub,mul_zero,cos_zero,mul_one] using hv

end XXZ.Step70.Angles
end

/-! Step 68, step68_exact.md §3. The transforms of all row densities
are integrable. The formulas below use a continuous frequency variable a
and the normalization adopted in the manuscript. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

variable {A B a : ℝ} {f g : ℝ → ℝ}

theorem cosineTransform_const_mul (f : ℝ → ℝ) (c a : ℝ) :
    cosineTransform (fun x => c*f x) a = c * cosineTransform f a := by
  simp only [cosineTransform,mul_assoc,integral_const_mul]

theorem cosineTransform_sub (hf : Integrable f) (hg : Integrable g) (a : ℝ) :
    cosineTransform (fun x => f x - g x) a = cosineTransform f a - cosineTransform g a := by
  simp only [cosineTransform,sub_mul]
  exact integral_sub (integrable_mul_cos hf a) (integrable_mul_cos hg a)

structure InvertibleProfile (f : ℝ → ℝ) : Prop where
  integrable : Integrable f
  continuous : Continuous f
  transform : Integrable (cosineTransform f)

theorem InvertibleProfile.const_mul (hf : InvertibleProfile f) (c : ℝ) :
    InvertibleProfile (fun x => c*f x) := by
  refine ⟨hf.integrable.const_mul _,continuous_const.mul hf.continuous,?_⟩
  rw [show cosineTransform (fun x => c*f x) = fun a => c*cosineTransform f a from
    funext (cosineTransform_const_mul f c)]
  exact hf.transform.const_mul _

theorem InvertibleProfile.sub (hf : InvertibleProfile f) (hg : InvertibleProfile g) :
    InvertibleProfile (fun x => f x - g x) := by
  refine ⟨hf.integrable.sub hg.integrable,hf.continuous.sub hg.continuous,?_⟩
  rw [show cosineTransform (fun x => f x - g x) =
      fun a => cosineTransform f a - cosineTransform g a from
    funext (cosineTransform_sub hf.integrable hg.integrable)]
  exact hf.transform.sub hg.transform

theorem densityKernel_transform_bound (hA : |A| < 1) (ha : 0 < a) :
    |cosineTransform (densityKernel A) a| ≤ exp (-(π*(1-|A|))*a) := by
  have h (u v : ℝ) (huv : u ≤ v) : sinh u ≤ exp (u-v)*sinh v := by
    rw [sinh_eq,sinh_eq,← mul_div_assoc,mul_sub,← exp_add,← exp_add,sub_add_cancel]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (exp_le_exp.mpr (by linarith)) _) (by norm_num)
  rw [densityKernel_transform hA ha,abs_div,abs_sinh,abs_of_pos (sinh_pos_iff.mpr
    (mul_pos pi_pos ha)),abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_pos ha,
    div_le_iff₀ (sinh_pos_iff.mpr (mul_pos pi_pos ha)),
    show -(π*(1-|A|))*a = π*|A| * a - π*a by ring]
  exact h _ _ (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pi_pos.le hA.le) ha.le)

theorem densityKernel_profile (hA : |A| < 1) : InvertibleProfile (densityKernel A) := by
  have hi := densityKernel_integrable hA
  refine ⟨hi,?_,?_⟩
  · exact continuous_const.div (continuous_const.mul (Real.continuous_cosh.add continuous_const))
      (fun x => (mul_pos (show 0 < 2*π by positivity) (densityKernel_denom hA x)).ne')
  have hb : 0 < π*(1-|A|) := mul_pos pi_pos (sub_pos.mpr hA)
  refine (expAbs_integrable hb).mono' (cosineTransform_continuous hi).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with a ha
  have h := densityKernel_transform_bound hA (abs_pos.mpr ha)
  rw [Real.norm_eq_abs]
  rcases lt_or_gt_of_ne ha with h1 | h1
  · simpa only [abs_of_neg h1,cosineTransform_neg] using h
  · simpa only [abs_of_pos h1] using h

theorem stringDensity_profile (u v : ℕ) (hA : A < 1) (hB : 0 < B) (h : B < A) :
    InvertibleProfile (stringDensity u v A B) := by
  have h1 := densityKernel_profile (show |A| < 1 by rwa [abs_of_pos (hB.trans h)])
  have h2 := densityKernel_profile (show |A-2*B| < 1 by rw [abs_lt]; constructor <;> linarith)
  have he : stringDensity u v A B = fun x => 2 * (v:ℝ) / ((u:ℝ)+v) *
      ((u:ℝ)⁻¹*densityKernel A x - ((u:ℝ)+2*v)⁻¹*densityKernel (A-2*B) x) := by
    ext x
    simp only [stringDensity,inv_mul_eq_div]
  rw [he]
  exact ((h1.const_mul _).sub (h2.const_mul _)).const_mul _

theorem stringDensity_transform (u v : ℕ) (hA : A < 1) (hB : 0 < B) (h : B < A) (ha : 0 < a) :
    cosineTransform (stringDensity u v A B) a =
      2*v / ((u:ℝ)+v) * (sinh (π*A*a) / u - sinh (π*(A-2*B)*a) / ((u:ℝ)+2*v)) /
        sinh (π*a) := by
  have ha1 : |A| < 1 := by rwa [abs_of_pos (hB.trans h)]
  have ha2 : |A-2*B| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h1 := densityKernel_integrable ha1
  have h2 := densityKernel_integrable ha2
  unfold stringDensity
  simp only [show ∀ z w : ℝ, z/w = w⁻¹*z from fun _ _ => (inv_mul_eq_div ..).symm]
  rw [cosineTransform_const_mul,cosineTransform_sub (h1.const_mul _) (h2.const_mul _),
    cosineTransform_const_mul,cosineTransform_const_mul,
    densityKernel_transform ha1 ha,densityKernel_transform ha2 ha]
  ring

private theorem invDen_bound {s : ℕ} (hs : 1 < s) : |1/(s:ℝ)| < 1 := by
  rw [abs_of_pos (by positivity),div_lt_one (by positivity)]
  exact_mod_cast hs

theorem terminalDensity_transform (u v : ℕ) {s : ℕ} (hs : 1 < s) (ha : 0 < a) :
    cosineTransform (terminalDensity u v s) a =
      2*(v:ℝ)/((s:ℝ)*u) * sinh (π*a/s) / sinh (π*a) := by
  unfold terminalDensity
  rw [cosineTransform_const_mul,densityKernel_transform (invDen_bound hs) ha,
    show π*(1/(s:ℝ))*a = π*a/s by ring]
  ring

theorem centerDensity_transform {s : ℕ} (hs : 1 < s) (ha : 0 < a) :
    cosineTransform (centerDensity s) a = 4/(s:ℝ) * sinh (π*a/s) / sinh (π*a) := by
  unfold centerDensity
  rw [cosineTransform_const_mul,densityKernel_transform (invDen_bound hs) ha,
    show π*(1/(s:ℝ))*a = π*a/s by ring]
  ring

theorem centerDensity_profile {s : ℕ} (hs : 1 < s) : InvertibleProfile (centerDensity s) :=
  (densityKernel_profile (invDen_bound hs)).const_mul _

theorem zero_profile : InvertibleProfile 0 := by
  refine ⟨by simp,continuous_zero,?_⟩
  simp [show cosineTransform 0 = 0 by ext; simp [cosineTransform]]

theorem ordinaryRow_profile {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    InvertibleProfile (ordinaryRow α n).density := by
  have h := state_active hα n
  simp only [ordinaryRow,Pair.rowDensity]
  split
  · exact stringDensity_profile _ _ h.1.2 h.2.1 ‹_›
  split
  · exact stringDensity_profile _ _ h.2.2 h.1.1 ‹_›
  exact zero_profile

theorem rationalRow_profile {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) {s : ℕ} (hs : 1 < s) (n : ℕ) :
    InvertibleProfile (rationalRow α s n).density := by
  simp only [rationalRow]
  split
  · exact ordinaryRow_profile hα n
  split
  · exact (densityKernel_profile (invDen_bound hs)).const_mul _
  split
  · exact (densityKernel_profile (invDen_bound hs)).const_mul _
  exact zero_profile

end XXZ.Step70.Angles
end

/-! Step 68, step68_exact.md §3. The inverse transform is applied to
the smooth row density. The second factor k need only be even and
integrable, allowing the logarithmic singularity at angle zero. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

variable {f g k : ℝ → ℝ}

theorem cosineTransform_shift (hk : Integrable k) (he : ∀ x, k (-x) = k x) (y a : ℝ) :
    (∫ x, k x * cos (a*(x+y))) = cosineTransform k a * cos (a*y) := by
  let F (x : ℝ) := k x * cos (a*(x+y))
  have hF : Integrable F := by
    refine hk.norm.mono' (AEStronglyMeasurable.mul hk.aestronglyMeasurable (by fun_prop)) ?_
    refine Eventually.of_forall fun x => ?_
    unfold F
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_cos_le_one (a*(x+y)))
  have hN : Integrable (fun x => F (-x)) :=
    hF.comp_neg
  have hp (x : ℝ) : F x + F (-x) = 2 * (k x * cos (a*x)) * cos (a*y) := by
    unfold F
    rw [he,mul_add,mul_add,cos_add,mul_neg,cos_add,cos_neg,sin_neg]
    ring
  have hv := integral_add hF hN
  simp_rw [hp] at hv
  rw [integral_neg_eq_self,integral_mul_const,integral_const_mul] at hv
  change (∫ x, F x) = _
  rw [cosineTransform]
  linarith

theorem integrable_product_cosine {μ ν : Measure ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    (y : ℝ) :
    Integrable (Function.uncurry (fun x a => g a * cos (a*(x+y)) * f x)) (μ.prod ν) := by
  refine (hf.norm.mul_prod hg.norm).mono' ?_ ?_
  · unfold Function.uncurry
    exact (hg.aestronglyMeasurable.comp_snd.mul (by fun_prop)).mul
      hf.aestronglyMeasurable.comp_fst
  refine Eventually.of_forall fun z => ?_
  rw [Function.uncurry,norm_mul,norm_mul,mul_comm _ ‖f z.1‖]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
    (by simpa using abs_cos_le_one (z.2*(z.1+y)))) (norm_nonneg _)

theorem InvertibleProfile.integral_shift (hf : InvertibleProfile f) (he : ∀ x, f (-x) = f x)
    (hk : Integrable k) (hk' : ∀ x, k (-x) = k x) (y : ℝ) :
    (∫ x, f x * k (x-y)) =
      (∫ a, cosineTransform f a * cosineTransform k a * cos (a*y) ∂positiveAxis)/π := by
  have hT : Integrable (cosineTransform f) positiveAxis := hf.transform.restrict
  have h := integral_integral_swap (integrable_product_cosine hk hT y)
  have h₁ (x : ℝ) :
      (∫ a, cosineTransform f a * cos (a*(x+y)) * k x ∂positiveAxis) = π*(f (x+y)*k x) := by
    have hv := cosineTransform_inversion hf.integrable he hf.transform
      (hf.continuous.continuousAt (x:=x+y))
    rw [integral_mul_const,positiveAxis,hv,← mul_assoc,mul_div_cancel₀ _ pi_ne_zero]
  have h₂ (a : ℝ) :
      (∫ x, cosineTransform f a * cos (a*(x+y)) * k x) =
        cosineTransform f a * cosineTransform k a * cos (a*y) := by
    simp only [mul_assoc,mul_comm (cos _) (k _),integral_const_mul,cosineTransform_shift hk hk']
  simp_rw [h₁,h₂] at h
  rw [integral_const_mul] at h
  rw [← integral_add_right_eq_self (fun x => f x * k (x-y)) y]
  simp only [add_sub_cancel_right]
  rw [eq_div_iff pi_ne_zero,mul_comm]
  exact h

theorem transform_mul_integrable (hf : InvertibleProfile f) (hk : Integrable k) :
    Integrable (fun a => cosineTransform f a * cosineTransform k a) := by
  refine (hf.transform.norm.mul_const (∫ x, ‖k x‖)).mono'
    ((cosineTransform_continuous hf.integrable).mul (cosineTransform_continuous hk)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun a => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (cosineTransform_bound hk a) (norm_nonneg _)

theorem InvertibleProfile.integral_pair (hf : InvertibleProfile f) (he : ∀ x, f (-x) = f x)
    (hg : Integrable g) (hk : Integrable k) (hk' : ∀ x, k (-x) = k x)
    (hi : Integrable (fun z : ℝ × ℝ => f z.1*g z.2*k (z.1-z.2)) (volume.prod volume)) :
    (∫ z : ℝ × ℝ, f z.1*g z.2*k (z.1-z.2) ∂(volume.prod volume)) =
      (∫ a, cosineTransform f a * cosineTransform g a * cosineTransform k a ∂positiveAxis)/π := by
  let T (a : ℝ) := cosineTransform f a * cosineTransform k a
  have hT : Integrable T positiveAxis := (transform_mul_integrable hf hk).restrict
  have h := integral_integral_swap (integrable_product_cosine hg hT 0)
  have h₁ (y : ℝ) :
      (∫ x, f x*g y*k (x-y)) = (∫ a, T a * cos (a*(y+0)) * g y ∂positiveAxis)/π := by
    simp_rw [mul_right_comm (f _) (g y) (k _),add_zero]
    rw [integral_mul_const,integral_mul_const,hf.integral_shift he hk hk' y]
    unfold T
    ring
  have h₂ (a : ℝ) : (∫ y, T a * cos (a*(y+0)) * g y) =
      cosineTransform f a * cosineTransform g a * cosineTransform k a := by
    simp only [add_zero,mul_assoc,mul_comm (cos _) (g _),integral_const_mul]
    change T a * cosineTransform g a = _
    unfold T
    ring
  rw [integral_prod_symm _ hi]
  simp_rw [h₁]
  rw [integral_div,h]
  simp_rw [h₂]

end XXZ.Step70.Angles
end
