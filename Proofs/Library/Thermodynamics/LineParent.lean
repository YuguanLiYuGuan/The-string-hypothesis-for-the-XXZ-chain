import XXZ.PhaseFourLineShift
import XXZ.PhaseFourLineCoreParent
/-! Step 70 §6. Uniform separation of the limiting logarithmic heights. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angular
open Angles Fusion Harmonic Fusion.Rotation
attribute [local instance] Harmonic.period
set_option maxHeartbeats 650000


variable {z H l r : ℤ → ℝ} {a x : ℝ} {p i k b j q : ℤ}

lemma score_pi (a : ℝ) (θ : CircleAngle) (i : ℤ) : score a θ i ≤ π := by
  have hi := AddCircle.norm_le_half_period (x:=θ-↑π+i • turn a) (2*π) two_pi_pos.ne'
  rw [abs_of_pos two_pi_pos] at hi
  unfold score
  linarith

lemma score_cont (a : ℝ) (i : ℤ) : Continuous (fun θ => score a θ i) := by
  unfold score;fun_prop

lemma score_pos {x : ℝ} (hx : x ≠ 0) (a : ℝ) (θ : CircleAngle) (i : ℤ) :
    0 < cosh x+cos (score a θ i) := by
  linarith [Real.one_lt_cosh.mpr hx,neg_one_le_cos (score a θ i)]

lemma field_cont (hx : x ≠ 0) (a : ℝ) (i : ℤ) : Continuous (fun θ => field x a θ i) := by
  unfold field
  apply Continuous.log
  · exact (continuous_const.add (Real.continuous_cos.comp (score_cont a i))).div_const 2
  intro θ
  exact (half_pos (score_pos hx _ _ _)).ne'

lemma level_cont {μ : Measure Cylinder} (hu : Continuous (fun z : Cylinder => U μ z.1 z.2))
    (hx : x ≠ 0) (a : ℝ) (i : ℤ) : Continuous (fun θ => level μ x a θ i) := by
  have hb : Continuous (U μ x) := by
    simpa only [Function.comp_def] using hu.comp
      (show Continuous (fun t : CircleAngle => (x,t)) by fun_prop)
  exact ((field_cont hx a i).sub (hb.comp (show Continuous
    (fun θ => θ+i • turn a-half a) by fun_prop))).sub (hb.comp
    (show Continuous (fun θ => θ+i • turn a+half a) by fun_prop))

lemma field_ranked (hx : x ≠ 0) (a : ℝ) (θ : CircleAngle) :
    Ranked (score a θ) (field x a θ) := by
  intro i j hij
  apply Real.log_lt_log (half_pos (score_pos hx _ _ _))
  linarith only [cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ score a θ i from norm_nonneg _) (score_pi a θ j) hij]

lemma field_drop (hx : x ≠ 0) (θ : CircleAngle) (hb : score a θ k < score a θ b) :
    ((cos (score a θ k)-cos (score a θ b))/2)/cosh x ≤
      field x a θ k - field x a θ b := by
  have hp := score_pos hx a θ k
  have hq := score_pos hx a θ b
  have hl := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hl
  rw [field,field,Real.log_div hp.ne' two_ne_zero, Real.log_div hq.ne' two_ne_zero,
    sub_sub_sub_cancel_right]
  have he := sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ score a θ k from norm_nonneg _) (score_pi a θ b) hb)
  have ht := div_le_div_of_nonneg_left he.le hp
    (show cosh x+cos (score a θ k) ≤ 2*cosh x by linarith [cos_le_one (score a θ k),one_le_cosh x])
  rw [div_div]
  refine le_trans ht ?_
  rw [show cos (score a θ k)-cos (score a θ b) =
    (cosh x+cos (score a θ k))-(cosh x+cos (score a θ b)) by ring,
    sub_div,div_self hp.ne']
  linarith only [hl]


lemma lift_angles (a : ℝ) (θ : CircleAngle) : ∃ z : ℤ → ℝ,
    (∀ i, score a θ i = π*|z i|) ∧ Rotation z ∧ Oriented a z := by
  have hr (p : CircleAngle) : ∃ x : ℝ, ((π*x:ℝ):CircleAngle) = p ∧ ‖p‖ = π*|x| := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective p
    change ∃ x : ℝ, ((π*x:ℝ):CircleAngle) = (r:CircleAngle) ∧ ‖(r:CircleAngle)‖ = π*|x|
    let m : ℤ := round ((2*π)⁻¹*r)
    refine ⟨(r-m*(2*π))/π,?_,?_⟩
    · rw [mul_div_cancel₀ _ pi_ne_zero,←zsmul_eq_mul,AddCircle.coe_sub,
        AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,sub_zero]
    · rw [abs_div,abs_of_pos pi_pos,mul_div_cancel₀ _ pi_ne_zero,AddCircle.norm_eq]
  choose z hz hn using fun i : ℤ => hr ((θ - (π:CircleAngle)) + i • turn a)
  have h (i j k l : ℤ) : ∃ m : ℤ, π*((z i+z j-(z k+z l))/2) =
      π*((i:ℝ)+j-(k+l))*a + m*π := by
    have he : ((π*z i+π*z j-(π*z k+π*z l)-(i+j-(k+l)) • (2*π*a):ℝ) : CircleAngle) = 0 := by
      simp only [AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_zsmul,hz,turn]
      rw [sub_smul,add_smul,add_smul]; abel
    rw [AddCircle.coe_eq_zero_iff] at he
    obtain ⟨m,hm⟩ := he
    simp only [zsmul_eq_mul,Int.cast_add,Int.cast_sub] at hm
    exact ⟨m, by linarith only [hm]⟩
  refine ⟨z,hn,⟨fun i => ?_,?_⟩,?_⟩
  · have hi := AddCircle.norm_le_half_period (x := ((θ-(π:CircleAngle))+i • turn a))
      (2*π) two_pi_pos.ne'
    rw [hn,abs_of_pos two_pi_pos] at hi
    exact le_of_mul_le_mul_left (by linarith only [hi] : π*|z i|≤π*1) pi_pos
  · intro i j k l he
    obtain ⟨m,hm⟩ := h i j k l
    rw [show (i:ℝ)+j=(k:ℝ)+l by exact_mod_cast he,sub_self,mul_zero,zero_mul] at hm
    exact ⟨m,mul_left_cancel₀ pi_ne_zero (by linarith)⟩
  intro i j k l
  obtain ⟨m,hm⟩ := h i j k l
  rw [hm,Real.sin_add_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]

theorem rotated_gaps {x : ℝ} (hx : 1 < cosh x) (a : ℝ) (θ : CircleAngle) :
    FourGaps a (score a θ) (field x a θ) := by
  obtain ⟨z,hh,hz,ho⟩ := lift_angles a θ
  have he : field x a θ = height x z := by
    funext i
    rw [field,height,hh,show π*|z i| = |π*z i| by rw [abs_mul,abs_of_pos pi_pos],cos_abs]
  rw [he]
  have h₁ (i j) : Allowed (score a θ) i j → Allowed (size z) i j := by
    simp only [Allowed,size,hh,mul_lt_mul_iff_right₀ pi_pos,imp_self]
  have h₂ (i k j) : Pivot (score a θ) i k j → Pivot (size z) i k j := by
    simp only [Pivot,size,hh,mul_lt_mul_iff_right₀ pi_pos,imp_self]
  intro i k j ht hk
  have hi := h₁ _ _ ht
  have hm := h₂ _ _ _ hk
  refine ⟨fun e he => left_gain ho hz hi hm (h₂ _ _ _ he) hx,?_⟩
  intro e he
  have h := left_gain ho.rev hz.reversal (reverse_allowed hi) (reverse_pivot hm)
    (reverse_pivot (h₂ _ _ _ he)) hx
  simpa only [height,neg_neg,reverse_bias,add_comm (bias e j)] using h

end XXZ.Step70.Angular
end

