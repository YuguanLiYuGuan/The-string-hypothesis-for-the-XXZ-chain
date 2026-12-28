import XXZ.PhaseFourLineCoreSin
/-! Step 70 §6. Uniform separation of the limiting logarithmic heights. -/
noncomputable section
open Real Filter Set 
open scoped Topology
namespace XXZ.Step70.Angular
open Fusion
set_option maxHeartbeats 650000
open Fusion.Rotation
variable {a x : ℝ} {i e k j : ℤ} {z : ℤ → ℝ}

set_option maxHeartbeats 850000 in
theorem compare_gain (ho : Oriented a z) (h : Rotation z) (ha : Allowed (size z) i j)
    (hk : Pivot (size z) i k j) (he : Pivot (size z) i e k)
    (hc : 0 < z k) (hx : 1 < cosh x) :
    bias k j ≤ bias i e ∧
    (bias k j - bias i j)*(height x z j-height x z i) <
      (bias i e+bias e k-gain a i e k j)*(height x z k-height x z e) := by
  obtain ⟨hi,hj,hs,hu,hq,hl⟩ := h.split ha hk he hc
  obtain ⟨hb,ha₀,hb'⟩ := lengths he hk hl
  have ha₁ := sub_pos.mpr (gain_mem a (j:=j) he.1 he.2.1).2
  have he' : |z k| < |z e| := hk.2.2 _ he.1 (he.2.1.trans hk.2.1) he.2.1.ne
  refine ⟨hb,?_⟩
  by_cases hd : |z j| < |z i|
  swap
  · rcases lt_or_eq_of_le (not_lt.mp hd) with hi'|hw
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha₀.le
        (sub_nonpos.mpr (h.height_order hx hi').le))
        (mul_pos ha₁ (sub_pos.mpr (h.height_order hx he')))
    have heq : cos (π*z i) = cos (π*z j) := by
      rw [←cos_abs (π*z i),←cos_abs (π*z j),abs_mul,abs_mul,hw]
    have heq' : height x z i = height x z j := by simp only [height,heq]
    rw [heq',sub_self,mul_zero]
    exact mul_pos ha₁ (sub_pos.mpr (h.height_order hx he'))
  have hw := abs_lt.mp hd
  have hn : z i < 0 := by
    by_contra! h₀
    rw [abs_of_nonneg h₀] at hw
    linarith
  rw [abs_of_neg hn] at hw
  have hp := (abs_lt.mp hj).2
  have ht := (abs_lt.mp hi).1
  have hpq := neg_le_abs (z e) |>.trans (h.small _)
  have hs' : 0 < (z j-z i)/2 := by linarith
  have hi' : (z j-z i)/2 < z k-(z i+z j)/2 := by linarith
  have hu' : z k-(z i+z j)/2 < 1 := by linarith
  have hr : |z i| < |z k| := by rwa [abs_of_pos hc]
  refine logarithms (by linarith [Real.neg_one_le_cos (π*z e)])
    (by linarith [h.cos_order he']) (by linarith [h.cos_order hr])
    (by linarith [h.cos_order hd]) ha₀ ha₁ ?_
  simp only [add_sub_add_left_eq_sub]
  rw [←cos_neg (π*z e),←mul_neg]
  apply compare_cos hc hq hpq hs ha₁
  have hpos := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs') (mul_lt_of_lt_one_right pi_pos (hi'.trans hu'))
  have hpos' := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hs'.trans hi')) (mul_lt_of_lt_one_right pi_pos hu')
  have hh : (bias k j-bias i j)*sin (π*((z j-z i)/2)) <
      (bias i e+bias e k)*sin (π*(z k-(z i+z j)/2)) := by
    by_cases hv : j=k+1
    · apply strict_sin hs' hi' hu' ha₀
      have h₁ := h.last_edge ha hk he hc hv
      have h₂ := lengths_one he hl hv
      have h₃ : 1-(z j-z i)/2 = ((k:ℝ)-i+1)*((z k-z j)/2) := by linarith
      have h₄ : 1-(z k-(z i+z j)/2) = (k-i-1:ℝ)*((z k-z j)/2) := by linarith
      rw [h₃,h₄,←mul_assoc,h₂,mul_assoc]
    have h₀ := hk.2.1
    have hm := h.middle hk he hc (by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sin_small hs' hi' (by linarith)) ha₀.le)
      (mul_lt_mul_of_pos_right hb' hpos')
  have hlt := (div_lt_iff₀ hpos').mpr hh
  have hgt := div_pos (mul_pos ha₀ hpos) hpos'
  obtain ⟨hx',hy'⟩ := ho.steps i k j hs' hi' hu'
  unfold gain
  dsimp only
  rw [←hx',←hy']
  split_ifs with h₀
  swap
  · exact (h₀ ⟨hgt,hlt⟩).elim
  apply (div_le_iff₀ hpos').mp
  linarith only [hlt]

theorem left_gain (ho : Oriented a z) (h : Rotation z) (ha : Allowed (size z) i j)
    (hk : Pivot (size z) i k j) (he : Pivot (size z) i e k) (hx : 1 < cosh x) :
    bias k j ≤ bias i e ∧
    (bias k j - bias i j)*(height x z j-height x z i) <
      (bias i e+bias e k-gain a i e k j)*(height x z k-height x z e) := by
  by_cases hc : 0 < z k
  · exact compare_gain ho h ha hk he hc hx
  have h' : Rotation (-z) := by
    refine ⟨fun a => by simpa using h.small a,?_⟩
    intro a b c d hab
    obtain ⟨m,hm⟩ := h.shift _ _ _ _ hab
    exact ⟨-m,by simp only [Pi.neg_apply,Int.cast_neg];linarith⟩
  have hs : size (-z) = size z := by ext; simp [size]
  have hn : 0 < (-z) k := by
    have hw := (ha.2 k hk.1 hk.2.1).1
    unfold size at hw
    rw [Pi.neg_apply,neg_pos]
    rw [abs_of_nonpos (not_lt.mp hc)] at hw
    linarith [abs_nonneg (z i)]
  rw [←hs] at ha hk he
  simpa only [height,Pi.neg_apply,mul_neg,cos_neg] using compare_gain ho.neg h' ha hk he hn hx


def FourGaps (a : ℝ) (z H : ℤ → ℝ) :=
  ∀ i k j, Allowed z i j → Pivot z i k j →
    (∀ e, Pivot z i e k → bias k j ≤ bias i e ∧
      (bias k j - bias i j)*(H j-H i) < (bias i e+bias e k - gain a i e k j)*(H k-H e)) ∧
    (∀ e, Pivot z k e j → bias i k ≤ bias e j ∧
      (bias i k - bias i j)*(H i-H j) < (bias k e+bias e j - gain a (-j) (-e) (-k) (-i))*(H k-H e))

def Fits (z H l r : ℤ → ℝ) : Prop :=
  ∀ i j, Allowed z i j → l j - r i = mainA H i j - H i


end XXZ.Step70.Angular
end

