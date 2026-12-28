import XXZ.PhaseFourFusionTransfer

/-! A real representative for the rotation to use in the four-point inequality. -/
noncomputable section
open Real
namespace XXZ.Step70.Fusion
open Angles
local instance period' : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
lemma representatives (a : ℝ) (θ : CircleAngle) : ∃ z : ℤ → ℝ,
    (∀ i, score a θ i = π*|z i|) ∧ (∀ i, |z i| ≤ 1) ∧
    (∀ i j k l : ℤ, i+j=k+l → ∃ m : ℤ, z i+z j = z k+z l +2*m) := by
  have hr (p : CircleAngle) : ∃ x : ℝ, ((π*x:ℝ):CircleAngle) = p ∧ ‖p‖ = π*|x| := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective p
    change ∃ x : ℝ, ((π*x:ℝ):CircleAngle) = (r:CircleAngle) ∧ ‖(r:CircleAngle)‖ = π*|x|
    let m : ℤ := round ((2*π)⁻¹*r)
    refine ⟨(r-m*(2*π))/π,?_,?_⟩
    · rw [mul_div_cancel₀ _ pi_ne_zero,←zsmul_eq_mul,AddCircle.coe_sub,
        AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,sub_zero]
    · rw [abs_div,abs_of_pos pi_pos,mul_div_cancel₀ _ pi_ne_zero,AddCircle.norm_eq]
  choose z hz hn using fun i : ℤ => hr ((θ - (π:CircleAngle)) + i • turn a)
  refine ⟨z,hn,fun i => ?_,?_⟩
  · have hi := AddCircle.norm_le_half_period (x := ((θ-(π:CircleAngle))+i • turn a))
      (2*π) two_pi_pos.ne'
    rw [hn,abs_of_pos two_pi_pos] at hi
    exact le_of_mul_le_mul_left (by linarith only [hi] : π*|z i|≤π*1) pi_pos
  intro i j k l he
  have hs : ((π*z i + π*z j - (π*z k+π*z l):ℝ):CircleAngle) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add,AddCircle.coe_add,hz,hz,hz,hz,sub_eq_zero,
      add_add_add_comm,←add_smul,he,add_smul]
    abel
  rw [AddCircle.coe_eq_zero_iff] at hs
  obtain ⟨m,hm⟩ := hs
  rw [zsmul_eq_mul] at hm
  exact ⟨m,mul_left_cancel₀ pi_ne_zero (by linarith)⟩

end XXZ.Step70.Fusion
end
