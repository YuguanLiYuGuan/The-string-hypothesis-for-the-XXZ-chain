import XXZ.PhaseFourGAnglePath

/-! Steps 68 (4), (13) and 70 (1), (12). The variable A is measured
in units of π. The kernel has signed integral A for -1 < A < 1. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace XXZ.Step70.Angles

def densityKernel (A x : ℝ) : ℝ := sin (π*A)/(2*π*(cosh x + cos (π*A)))

theorem densityKernel_neg (A x : ℝ) : densityKernel (-A) x = -densityKernel A x := by
  simp [densityKernel,neg_div]

theorem densityKernel_even (A x : ℝ) : densityKernel A (-x) = densityKernel A x := by
  simp [densityKernel]

theorem densityKernel_denom {A : ℝ} (hA : |A| < 1) (x : ℝ) :
    0 < cosh x + cos (π*A) := by
  have h := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (π*A)) le_rfl (by
    rw [abs_mul,abs_of_pos pi_pos]
    exact mul_lt_of_lt_one_right pi_pos hA)
  rw [cos_pi,cos_abs] at h
  linarith [one_le_cosh x]

theorem densityKernel_pos {A : ℝ} (hA : A ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    0 < densityKernel A x := by
  have hc := densityKernel_denom (show |A| < 1 by rw [abs_of_pos hA.1]; exact hA.2) x
  exact div_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hA.1)
    (mul_lt_of_lt_one_right pi_pos hA.2)) (by positivity)

private def primitiveK (A x : ℝ) := arctan ((exp x + cos (π*A))/sin (π*A)) / π

private theorem primitiveK_deriv {A : ℝ} (hA : A ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (primitiveK A) (densityKernel A x) x := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hA.1) (mul_lt_of_lt_one_right pi_pos hA.2)
  have hc := densityKernel_denom (show |A| < 1 by rw [abs_of_pos hA.1]; exact hA.2) x
  have he : 1 + ((exp x + cos (π*A))/sin (π*A))^2 =
      (2 * exp x * (cosh x + cos (π*A))) / sin (π*A)^2 := by
    rw [cosh_eq,exp_neg]
    field_simp
    linear_combination sin_sq_add_cos_sq (π*A)
  have hd := ((((hasDerivAt_exp x).add_const (cos (π*A))).div_const (sin (π*A))).arctan).div_const π
  unfold primitiveK densityKernel
  convert hd using 1
  rw [he]
  field_simp

private theorem primitiveK_tendsto {A : ℝ} (hA : A ∈ Ioo (0:ℝ) 1) :
    Tendsto (primitiveK A) atTop (𝓝 (1/2)) := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hA.1) (mul_lt_of_lt_one_right pi_pos hA.2)
  have ht : Tendsto (fun x => (exp x + cos (π*A))/sin (π*A)) atTop atTop :=
    Tendsto.atTop_div_const hs (tendsto_exp_atTop.atTop_add tendsto_const_nhds)
  have h := ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp ht).div_const π
  rw [show π/2/π = 1/2 by field_simp] at h
  exact h

private theorem primitiveK_zero {A : ℝ} (hA : A ∈ Ioo (0:ℝ) 1) :
    primitiveK A 0 = (1-A)/2 := by
  have h0 := mul_pos pi_pos hA.1
  have h1 := mul_lt_of_lt_one_right pi_pos hA.2
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < π*A/2 by linarith) (by linarith)
  have hc := cos_pos_of_mem_Ioo (show π*A/2 ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
  have he : (1+cos (π*A))/sin (π*A) = tan (π/2 - π*A/2) := by
    have hd : 2*(π*A/2) = π*A := by ring
    have hs' := sin_two_mul (π*A/2)
    have hc' := cos_two_mul (π*A/2)
    rw [hd] at hs' hc'
    rw [tan_pi_div_two_sub,tan_eq_sin_div_cos,inv_div,hc',hs']
    field_simp
    ring
  rw [primitiveK,exp_zero,he,arctan_tan (by linarith) (by linarith)]
  field_simp

private theorem densityKernel_integral_pos {A : ℝ} (hA : A ∈ Ioo (0:ℝ) 1) :
    (∫ x, densityKernel A x) = A := by
  have he : (∫ x, densityKernel A |x|) = ∫ x, densityKernel A x := by
    simp only [densityKernel,cosh_abs]
  rw [← he,integral_comp_abs,integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ => primitiveK_deriv hA x) (fun x _ => (densityKernel_pos hA x).le)
    (primitiveK_tendsto hA),primitiveK_zero hA]
  ring

theorem densityKernel_integral {A : ℝ} (hA : |A| < 1) :
    (∫ x, densityKernel A x) = A := by
  rcases lt_trichotomy A 0 with h | h | h
  · have hp : -A ∈ Ioo (0:ℝ) 1 := ⟨neg_pos.mpr h,by rwa [abs_of_neg h] at hA⟩
    simpa only [densityKernel_neg,integral_neg,neg_inj] using densityKernel_integral_pos hp
  · simp [h,densityKernel]
  · exact densityKernel_integral_pos ⟨h,lt_of_le_of_lt (le_abs_self A) hA⟩

theorem densityKernel_integrable {A : ℝ} (hA : |A| < 1) :
    Integrable (densityKernel A) := by
  by_cases h : A = 0
  · simp [h,show densityKernel 0 = 0 by ext x; simp [densityKernel]]
  by_contra hn
  exact h ((densityKernel_integral hA).symm.trans (integral_undef hn))

end XXZ.Step70.Angles
