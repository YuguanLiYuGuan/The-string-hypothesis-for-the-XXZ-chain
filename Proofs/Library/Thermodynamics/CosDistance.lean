import XXZ.PhaseFourLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Steps 69–70. The endpoint singularities of the change of variables
only cost a square in the distance between angles. -/
noncomputable section
open Set Real
namespace XXZ.Step70

theorem chord {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    s ≤ sin (π*s/2) := by
  convert mul_le_sin (x:=π*s/2) (by positivity)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right pi_pos.le hu) (by norm_num : (0:ℝ) ≤ 2))
    using 1
  field_simp

private theorem low_chord {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    b-a ≤ sin ((π*a + π*b)/2) := by
  have he : 0 ≤ b := ha.trans hab
  rcases le_total (a+b) 1 with h|h
  · rw [←mul_add]
    exact (show b-a ≤ a+b by linarith).trans (chord (by linarith) h)
  · rw [←sin_pi_sub,show π - (π*a + π*b)/2 = π*(2-a-b)/2 by ring]
    exact (show b-a ≤ 2-a-b by linarith).trans (chord (by linarith) (by linarith))

private theorem ordered_cos {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    2*(a-b)^2 ≤ |point a - point b| := by
  have h := chord (sub_nonneg.mpr hab) (show b-a ≤ 1 by linarith)
  have he := mul_le_mul (low_chord ha hb hab) h (sub_nonneg.mpr hab)
    ((sub_nonneg.mpr hab).trans (low_chord ha hb hab))
  rw [point,point,cos_sub_cos,show (π*a-π*b)/2 = -(π*(b-a)/2) by ring,sin_neg]
  exact le_trans (by linarith) (le_abs_self _)

theorem point_lower {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    2*(a-b)^2 ≤ |point a - point b| := by
  rcases le_total a b with h|h
  · exact ordered_cos ha.1 hb.2 h
  rw [abs_sub_comm,sub_sq_comm]
  exact ordered_cos hb.1 ha.2 h

theorem gap_lower (z : ℂ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    4*(a-angleOf z.re)^2 ≤ gap (point a) z := by
  have hv : angleOf z.re ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (arccos_nonneg _) pi_pos.le,(div_le_one pi_pos).mpr (arccos_le_pi _)⟩
  have hpp : |point a - point (angleOf z.re)| ≤ |point a - z.re| := by
    rcases lt_or_ge z.re (-1) with h|h
    · rw [show point (angleOf z.re) = -1 by
        rw [point,angleOf,arccos_of_le_neg_one h.le,div_self pi_ne_zero,mul_one,cos_pi]]
      have hh : -1 ≤ point a := neg_one_le_cos _
      exact (abs_le.mpr ⟨by linarith [abs_nonneg (point a-z.re)],
        by linarith [le_abs_self (point a-z.re)]⟩)
    rcases le_or_gt z.re 1 with h'|h'
    · rw [point_angleOf ⟨h,h'⟩]
    rw [show point (angleOf z.re) = 1 by
      rw [point,angleOf,arccos_of_one_le h'.le,zero_div,mul_zero,cos_zero]]
    have hh : point a ≤ 1 := cos_le_one _
    exact (abs_le.mpr ⟨by linarith [neg_le_abs (point a-z.re)],
      by linarith [abs_nonneg (point a-z.re)]⟩)
  have ht := Complex.abs_re_le_norm ((point a:ℂ) - z)
  rw [Complex.sub_re,Complex.ofReal_re] at ht
  rw [gap,← mul_sub,norm_mul,Complex.norm_ofNat]
  linarith [(point_lower ha hv).trans (hpp.trans ht)]

end XXZ.Step70

