import XXZ.PhaseFourGAngleMass

/-! Step 70 §5.1. A direct difference bound on the kernel gives a common
exponential majorant for all ordinary Euclidean rows. -/
noncomputable section
open Real Set MeasureTheory
namespace XXZ.Step70.Angles

def kernelFloor (R : ℝ) := min 1 (1 + cos (π*R))
def densityBound (R : ℝ) := (1 + 1/kernelFloor R) / kernelFloor R

variable {R A B C : ℝ}

theorem kernelFloor_pos (hR : R ∈ Ico (0:ℝ) 1) : 0 < kernelFloor R := by
  have h := densityKernel_denom (show |R| < 1 by rw [abs_of_nonneg hR.1]; exact hR.2) 0
  rw [cosh_zero] at h
  exact lt_min one_pos h

theorem densityBound_pos (hR : R ∈ Ico (0:ℝ) 1) : 0 < densityBound R := by
  have h := kernelFloor_pos hR
  unfold densityBound
  positivity

private theorem denom_bound (hR : R ∈ Ico (0:ℝ) 1) (hA : |A| ≤ R) (x : ℝ) :
    kernelFloor R * cosh x ≤ cosh x + cos (π*A) := by
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (π*A))
    (mul_lt_of_lt_one_right pi_pos hR.2).le
    (by rw [abs_mul,abs_of_pos pi_pos]; exact mul_le_mul_of_nonneg_left hA pi_pos.le)
  rw [cos_abs] at hc
  have h1 : kernelFloor R ≤ 1 := min_le_left _ _
  have h2 : kernelFloor R ≤ 1 + cos (π*R) := min_le_right _ _
  linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (one_le_cosh x))]

theorem densityKernel_sub_bound (hR : R ∈ Ico (0:ℝ) 1) (hA : |A| ≤ R) (hC : |C| ≤ R) (x : ℝ) :
    |densityKernel A x - densityKernel C x| ≤ densityBound R * |A-C| * exp (-|x|) := by
  let d (a : ℝ) := cosh x + cos (π*a)
  let m := kernelFloor R
  have h0 : 0 < m := kernelFloor_pos hR
  have ha : 0 < d A := densityKernel_denom (hA.trans_lt hR.2) x
  have hc : 0 < d C := densityKernel_denom (hC.trans_lt hR.2) x
  have h1 : m ≤ d C := (le_mul_of_one_le_right h0.le (one_le_cosh x)).trans (denom_bound hR hC x)
  have h2 : m*exp |x| ≤ 2*d A := by
    have he : exp |x| ≤ 2*cosh x := by
      rw [← cosh_abs,cosh_eq]
      linarith [exp_pos (-|x|)]
    linarith [mul_le_mul_of_nonneg_left he h0.le,
      show m*cosh x ≤ d A from denom_bound hR hA x]
  have hs := abs_sin_sub_sin_le (π*A) (π*C)
  have ht := abs_cos_sub_cos_le (π*C) (π*A)
  rw [← mul_sub,abs_mul,abs_of_pos pi_pos] at hs ht
  rw [abs_sub_comm C A] at ht
  have hsub : |sin (π*A)*d C - sin (π*C)*d A| ≤ π*|A-C| *(1+1/m)*d C := by
    have he : sin (π*A)*d C - sin (π*C)*d A =
        (sin (π*A)-sin (π*C))*d C + sin (π*C)*(cos (π*C)-cos (π*A)) := by
      unfold d
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hc]
    have h3 : 1 ≤ 1/m*d C := by rw [one_div,inv_mul_eq_div]; exact (one_le_div h0).mpr h1
    calc
      _ ≤ π*|A-C| *d C + 1*(π*|A-C|) := add_le_add (mul_le_mul_of_nonneg_right hs hc.le)
        (mul_le_mul (abs_sin_le_one _) ht (abs_nonneg _) one_pos.le)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ π*|A-C| by positivity)]
  have he : densityKernel A x - densityKernel C x =
      (sin (π*A)*d C - sin (π*C)*d A)/(2*π*d A*d C) := by
    change sin (π*A)/(2*π*d A) - sin (π*C)/(2*π*d C) = _
    field_simp
  rw [he,abs_div,abs_of_pos (show 0 < 2*π*d A*d C by positivity),exp_neg]
  calc
    _ ≤ (π*|A-C| *(1+1/m)*d C)/(2*π*d A*d C) :=
      div_le_div_of_nonneg_right hsub (by positivity)
    _ = ((1+1/m)*|A-C|)/(2*d A) := by field_simp
    _ ≤ ((1+1/m)*|A-C|)/(m*exp |x|) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    _ = densityBound R*|A-C| *(exp |x|)⁻¹ := by
      change _ = ((1+1/m)/m)*|A-C| *(exp |x|)⁻¹
      field_simp

theorem densityKernel_bound (hR : R ∈ Ico (0:ℝ) 1) (hA : |A| ≤ R) (x : ℝ) :
    |densityKernel A x| ≤ densityBound R * |A| * exp (-|x|) := by
  simpa [show densityKernel 0 x = 0 by simp [densityKernel]] using
    densityKernel_sub_bound hR hA (C:=0) (by simpa using hR.1) x

end XXZ.Step70.Angles
