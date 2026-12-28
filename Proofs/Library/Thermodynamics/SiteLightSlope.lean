import XXZ.PhaseFourSiteLightTrial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Step 69 §7. Compare the logarithm of the positive upper
bound to the two shifted logarithmic source terms. The minus sign
here corresponds to the left endpoint of the interval. -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
variable {x a : ℝ}

def bandLog (b : Bool) (x t : ℝ) := log ((cosh x-sign b*cos t)/2)

def expected (M : ℕ) (b : Bool) (a x t : ℝ) :=
  let β := (M:ℝ)/(2*((M:ℝ)+1))
  (1-β)*bandLog b x (t-((M:ℝ)+1)*a) + β*bandLog b x (t+((M:ℝ)+1)*a)

def major (M : ℕ) (b : Bool) (B a x t : ℝ) :=
  log (upper M b B a x (t-a)/2)

theorem expected_zero (M : ℕ) (b : Bool) (a x : ℝ) :
    expected M b a x 0 = log (center M b a x/2) := by
  simp only [expected,bandLog,center,zero_sub,zero_add,cos_neg]
  ring

theorem upper_zero (M : ℕ) (b : Bool) (B a x : ℝ) :
    upper M b B a x (0-a) = center M b a x := by simp [upper]

theorem major_zero (M : ℕ) (b : Bool) (B a x : ℝ) :
    major M b B a x 0 = expected M b a x 0 := by
  rw [major,upper_zero,expected_zero]

theorem major_deriv (M : ℕ) (b : Bool) (B a : ℝ) (hx : x ≠ 0) :
    HasDerivAt (major M b B a x)
      (-sign b*sin (((M:ℝ)+1)*a)/(((M:ℝ)+1)*center M b a x)) 0 := by
  let g := fun t : ℝ => cos a-cos (t-a)
  have h₀ : g 0=0 := by simp [g]
  have h₁ : HasDerivAt g (-sin a) 0 := by
    simpa [g] using (((hasDerivAt_id' (0:ℝ)).sub_const a).cos.const_sub (cos a))
  have h₂ := ((h₁.mul_const (slope M b a)).const_add (center M b a x)).add
    ((h₁.pow 2).const_mul (4*B))
  have h₃ := (h₂.div_const 2).log (by
    simpa [h₀] using (center_pos M b a hx).ne')
  have hs := slope_eq M b a
  have hp := center_pos M b a hx
  convert h₃ using 1
  · rfl
  norm_num [h₀]
  field_simp at hs ⊢
  linarith [hs]

theorem bandLog_deriv (b : Bool) (hx : x≠0) (v : ℝ) :
    HasDerivAt (fun t => bandLog b x (t+v)) (sign b*sin v/(cosh x-sign b*cos v)) 0 := by
  have hh : 0 < cosh x-sign b*cos v := by
    cases b <;> simp [sign] <;> linarith [one_lt_cosh.mpr hx,cos_le_one v,neg_one_le_cos v]
  have he := (((((hasDerivAt_id' (0:ℝ)).add_const v).cos.const_mul (sign b)).const_sub
    (cosh x)).div_const 2).log (by simpa using hh.ne')
  convert he using 1
  · rfl
  simp only [zero_add]
  field_simp

theorem expected_deriv (M : ℕ) (b : Bool) (a : ℝ) (hx : x ≠ 0) :
    HasDerivAt (expected M b a x)
      (-sign b*sin (((M:ℝ)+1)*a)/(((M:ℝ)+1)*center M b a x)) 0 := by
  let β := (M:ℝ)/(2*((M:ℝ)+1))
  let d := ((M:ℝ)+1)*a
  have he := ((bandLog_deriv b hx (-d)).const_mul (1-β)).add ((bandLog_deriv b hx d).const_mul β)
  simp only [sin_neg,cos_neg,←sub_eq_add_neg] at he
  have hp : ((M:ℝ)+1) ≠ 0 := by positivity
  have hc : cosh x-sign b*cos d ≠ 0 := (center_pos M b a hx).ne'
  convert he using 1
  · rfl
  change -sign b*sin d/(((M:ℝ)+1)*(cosh x-sign b*cos d)) = _
  unfold β
  field_simp
  ring

theorem error_deriv (M : ℕ) (b : Bool) (B a : ℝ) (hx : x≠0) :
    HasDerivAt (fun t => major M b B a x t - expected M b a x t) 0 0 := by
  have h := (major_deriv M b B a hx).sub (expected_deriv M b a hx)
  rw [sub_self] at h
  exact h

end XXZ.Step70.Fusion.Band.Single
end



