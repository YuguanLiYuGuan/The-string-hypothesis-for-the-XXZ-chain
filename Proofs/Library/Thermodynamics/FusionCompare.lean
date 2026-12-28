import XXZ.PhaseFourFusionCos
import XXZ.PhaseFourFusionLift

/-! Comparison of the two terms in (8), without a rational approximation. -/
noncomputable section
open Real
namespace XXZ.Step70.Fusion
variable {i j k e : ℤ} {z : ℤ → ℝ} {x : ℝ}

def height (x : ℝ) (z : ℤ → ℝ) (i : ℤ) : ℝ :=
  log ((cosh x + cos (π*z i))/2)

lemma Rotation.cos_order (h : Rotation z) (hl : |z i| < |z k|) :
    cos (π*z k) < cos (π*z i) := by
  rw [← Real.cos_abs (π*z k), ← Real.cos_abs (π*z i),
    abs_mul,abs_mul,abs_of_pos pi_pos]
  exact cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (mul_le_of_le_one_right pi_pos.le (h.small _)) (by gcongr)

lemma Rotation.height_order (h : Rotation z) (hx : 1 < cosh x)
    (hl : |z i| < |z k|) : height x z k < height x z i := by
  apply Real.log_lt_log (by linarith [Real.neg_one_le_cos (π*z k)])
  linarith [h.cos_order hl]

namespace Rotation

lemma lengths (he : Pivot (size z) i e k) (hk : Pivot (size z) i k j)
    (h : e-i ≤ j-k) : bias k j ≤ bias i e ∧
      0 < bias k j - bias i j ∧ bias k j - bias i j < bias i e + bias e k := by
  have hl := he.1
  have hr := he.2.1
  have h₁ := hk.1
  have h₂ := hk.2.1
  obtain ⟨h₃,h₄,h₅⟩ := split_bias h₁ h₂
  have h₆ := (split_bias hl hr).2.2
  have hh : bias k j ≤ bias i e := by
    unfold bias
    rw [←one_div,←one_div]
    apply one_div_le_one_div_of_le
    · linarith [show (i:ℝ) < e by exact_mod_cast hl]
    · linarith [show (e:ℝ)-i ≤ (j:ℝ)-k by exact_mod_cast h]
  exact ⟨hh,sub_pos.mpr h₅,by linarith⟩

lemma lengths_one (he : Pivot (size z) i e k) (he' : e-i ≤ j-k) (hv : j=k+1) :
    (bias k j-bias i j)*((k:ℝ)-i+1)=(bias i e+bias e k)*(k-i-1:ℝ) := by
  have hil := he.1
  have hkr := he.2.1
  have ha : e=i+1 := by omega
  have hb : (i:ℝ)+1 < k := by exact_mod_cast (show i+1 < k by omega)
  subst e j
  unfold bias
  push_cast
  have h₁ : (k:ℝ)+1-i ≠ 0 := by linarith
  have h₂ : (k:ℝ)-(i+1) ≠ 0 := by linarith
  rw [show (k:ℝ)+1-k=1 by ring,show (i:ℝ)+1-i=1 by ring]
  field_simp [h₁,h₂]
  ring

set_option maxHeartbeats 700000 in
theorem compare (h : Rotation z) (ha : Allowed (size z) i j)
    (hk : Pivot (size z) i k j) (he : Pivot (size z) i e k)
    (hc : 0 < z k) (hx : 1 < cosh x) :
    bias k j ≤ bias i e ∧
    (bias k j - bias i j)*(height x z j-height x z i) <
      (bias i e+bias e k)*(height x z k-height x z e) := by
  obtain ⟨hi,hj,hs,hu,hq,hl⟩ := h.split ha hk he hc
  obtain ⟨hb,ha₀,hb'⟩ := lengths he hk hl
  have ha₁ := ha₀.trans hb'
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
  by_cases hv : j=k+1
  · apply sin_big hs' hi' hu' ha₀
    have h₁ := h.last_edge ha hk he hc hv
    have h₂ := lengths_one he hl hv
    have h₃ : 1-(z j-z i)/2 = ((k:ℝ)-i+1)*((z k-z j)/2) := by linarith
    have h₄ : 1-(z k-(z i+z j)/2) = (k-i-1:ℝ)*((z k-z j)/2) := by linarith
    rw [h₃,h₄,←mul_assoc,h₂,mul_assoc]
  have h₀ := hk.2.1
  have hm := h.middle hk he hc (by omega)
  apply le_trans (mul_le_mul_of_nonneg_left (sin_small hs' hi' (by linarith)) ha₀.le)
  exact mul_le_mul_of_nonneg_right hb'.le (sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le (hs'.trans hi').le) (mul_le_of_le_one_right pi_pos.le hu'.le))

end Rotation
end XXZ.Step70.Fusion
end
