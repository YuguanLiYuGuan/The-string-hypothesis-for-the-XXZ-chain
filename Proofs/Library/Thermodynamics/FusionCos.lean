import XXZ.PhaseFourFusionOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Step 70 (8): use concavity on the entire half-period, including
rotations whose longer arc crosses π/2. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Fusion.Rotation
variable {p q r s a b x y : ℝ}

lemma logarithms (hs : 0 < s) (hr : s < r) (hp : r < p) (hq : p < q)
    (ha : 0 < a) (hb : 0 < b) (hc : a*(q-p) ≤ b*(r-s)) :
    a*(log (q/2) - log (p/2)) < b*(log (r/2) - log (s/2)) := by
  have hr' := hs.trans hr
  have hp' := hr'.trans hp
  have hq' := hp'.trans hq
  have hi := log_le_sub_one_of_pos (div_pos hq' hp')
  have hj := log_le_sub_one_of_pos (div_pos hs hr')
  rw [log_div hq'.ne' hp'.ne'] at hi
  rw [log_div hs.ne' hr'.ne'] at hj
  have hj' : (r-s)/r ≤ log r-log s := by rw [sub_div,div_self hr'.ne'];linarith
  have hi' : log q-log p ≤ (q-p)/p := by rw [sub_div,div_self hp'.ne'];linarith
  rw [log_div hq'.ne' two_ne_zero, log_div hp'.ne' two_ne_zero,
    log_div hr'.ne' two_ne_zero, log_div hs.ne' two_ne_zero,
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi' ha.le) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hj' hb.le)
  rw [←mul_div_assoc,←mul_div_assoc]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hc hp'.le)
    (div_lt_div_of_pos_left (mul_pos hb (sub_pos.mpr hr)) hr' hp)

set_option maxHeartbeats 580000 in
lemma sin_small (hx : 0 < x) (hxy : x < y) (hy : x+y < 1) :
    sin (π*x) ≤ sin (π*y) := by
  have h0 : 0 < π*x := by positivity
  have h1 : π*x < π*y := by gcongr
  have h2 : π*x+π*y < π := by nlinarith [pi_pos]
  rw [←sub_nonneg,sin_sub_sin]
  have h₃ : 0 < sin ((π*y-π*x)/2) := by apply sin_pos_of_pos_of_lt_pi <;> linarith
  have h₄ : 0 < cos ((π*y+π*x)/2) := by refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith
  positivity

lemma sin_big (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (ha : 0 < a) (hab : a*(1-x)=b*(1-y)) :
    a*sin (π*x) ≤ b*sin (π*y) := by
  have h1 : 0 < π*(1-y) := mul_pos pi_pos (by linarith)
  have h2 : 0 < π*(1-x) := mul_pos pi_pos (by linarith)
  have hh : π*(1-y) ≤ π*(1-x) := by gcongr
  have hi := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
    ⟨h2.le,show π*(1-x) ≤ π by nlinarith [pi_pos]⟩
    (sub_nonneg.mpr ((div_le_one h2).mpr hh)) (div_pos h1 h2).le (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero,div_mul_cancel₀ _ h2.ne'] at hi
  rw [div_mul_eq_mul_div] at hi
  have hi' := (div_le_iff₀ h2).mp hi
  rw [show π*(1-x)=π-π*x by ring,show π*(1-y)=π-π*y by ring,
    sin_pi_sub, sin_pi_sub] at hi'
  apply le_of_mul_le_mul_right _ h1
  nlinarith only [mul_le_mul_of_nonneg_left hi' ha.le,
    congrArg (fun z => π*z*sin (π*y)) hab]

lemma cos_diff (r s : ℝ) :
    cos (π*s)-cos (π*r) =
      2*sin (π*((s-r)/2))*sin (π*(-(r+s)/2)) := by
  rw [cos_sub_cos,show π*(-(r+s)/2)= -((π*s+π*r)/2) by ring,sin_neg,
    show π*((s-r)/2)=(π*s-π*r)/2 by ring]
  ring

lemma compare_cos (hp : 0 < p) (hq : p-(r+s) ≤ q) (hpq : q ≤ 1)
    (hrs : r+s ≤ 0) (ha : 0 < b)
    (hw : a*sin (π*((s-r)/2)) ≤ b*sin (π*(p-(r+s)/2))) :
    a*(cos (π*s)-cos (π*r)) ≤ b*(cos (π*p)-cos (π*q)) := by
  have h : cos (π*q) ≤ cos (π*(p-(r+s))) :=
    cos_le_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos]) (by gcongr)
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) ha.le)
  have hy := cos_diff r s
  have hz := cos_diff (-(p-(r+s))) p
  rw [mul_neg, cos_neg,show (p - -(p-(r+s)))/2=p-(r+s)/2 by ring,
    show -( -(p-(r+s))+p)/2= -(r+s)/2 by ring] at hz
  rw [hy,hz]
  have hm := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ π*(-(r+s)/2) by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  linarith only [mul_le_mul_of_nonneg_right hw hm]

end XXZ.Step70.Fusion.Rotation
end
