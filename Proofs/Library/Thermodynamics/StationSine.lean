import XXZ.PhaseFourStationGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Distance from the full primitive grid controls every denominator
in the unscaled equations, independently of the numerator. -/
noncomputable section
open Real Set Finset
namespace XXZ.Step65.Station
open Det Arithmetic Arithmetic.Near Step70 Step70.Shift
variable {n k : ℕ} {x y δ : ℝ}

theorem grid_distance (hx : 0 < x) (hx' : x < π)
    (ha : Avoids n δ (2*cos x)) (hk : 0 < k) (hn : k ≤ n) (hy : sin (k*y) = 0) :
    δ ≤ 2*|x-y| := by
  rcases le_or_gt y 0 with h|h
  · have h₁ := abs_cos_sub_cos_le x 0
    rw [cos_zero,sub_zero,abs_of_pos hx] at h₁
    linarith [ha.2.1,neg_le_abs (cos x-1),le_abs_self (x-y)]
  rcases le_or_gt π y with h'|h'
  · have h₁ := abs_cos_sub_cos_le x π
    rw [cos_pi,abs_of_neg (sub_neg.mpr hx')] at h₁
    linarith [ha.1,le_abs_self (cos x - -1),neg_le_abs (x-y)]
  obtain ⟨s,hs,r,hr,he⟩ := node_of_sin h h' hk hn hy
  have hi := mem_Icc.mp hs
  obtain ⟨hp,hq,hc⟩ := Angle.valid hi.1 hr
  have hm : 2*cos y ∈ grid n := by
    refine mem_biUnion.mpr ⟨s,mem_range.mpr (by omega),?_⟩
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_Ico.mpr ⟨hp,hq⟩,hc.symm⟩,
      (Complex.ofReal_injective he).symm⟩
  have hh := ha.2.2 _ hm
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le x y) (by norm_num))

theorem sin_distance (hx : 0 < x) (hx' : x < π)
    (ha : Avoids n δ (2*cos x)) (hk : 0 < k) (hn : k ≤ n) :
    δ/4 ≤ |sin (k*x)| := by
  let z := (k:ℝ)*x
  let a : ℤ := round (z/π)
  let y := a*π/(k:ℝ)
  have hh : (k:ℝ)*y = a*π := by
    unfold y
    field_simp
  have hp := grid_distance hx hx' ha hk hn (y:=y) (by rw [hh,sin_int_mul_pi])
  have ht : |z - a*π| ≤ π/2 := by
    have h := mul_le_mul_of_nonneg_right (abs_sub_round (z/π)) pi_pos.le
    rw [← abs_of_pos pi_pos,←abs_mul] at h
    simpa only [abs_of_pos pi_pos,sub_mul,div_mul_cancel₀ _ pi_ne_zero,one_div,
      inv_mul_eq_div] using h
  have h₁ := mul_le_sin (abs_nonneg _) ht
  rw [←abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos]),
    sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul] at h₁
  have h₂ : |x-y| ≤ |z-a*π| := by
    rw [←hh,show z=k*x from rfl,←mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<k)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hk)
  have h₃ : 1/2 ≤ 2/π := by
    rw [le_div_iff₀ pi_pos]
    linarith [pi_lt_four]
  exact le_trans (by linarith) (le_trans (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)) h₁)

theorem gap (hx : x ∈ Ioo (-2:ℝ) 2) (ha : Avoids n δ x) (hk : 1 ≤ k) (hn : k ≤ n) :
    δ/4 ≤ ‖Complex.sinh ((k:ℂ)*param x)‖ := by
  have hy : x/2 ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hz := angleOf_mem hy
  have he : 2*cos (π*angleOf (x/2)) = x := by
    change 2*point (angleOf (x/2)) = x
    rw [point_angleOf (Ioo_subset_Icc_self hy)]
    ring
  rw [param,Ray.atAngle,←mul_assoc,Complex.sinh_mul_I,←Complex.ofReal_natCast,
    ←Complex.ofReal_mul,←Complex.ofReal_sin,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact sin_distance (mul_pos pi_pos hz.1) (by nlinarith [hz.2,pi_pos]) (by rwa [he]) hk hn

end XXZ.Step65.Station
end
