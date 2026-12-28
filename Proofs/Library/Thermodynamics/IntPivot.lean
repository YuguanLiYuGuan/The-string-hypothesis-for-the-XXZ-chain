import XXZ.PhaseFourIntRay
/-! The reciprocal pivot for T has a denominator with constant term one. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}


theorem inv_pivot (j : Fin n) : frac (fun z => (Step61.Site.pivot j z)⁻¹) := by
  let k := n-j.val
  have hk : 0 < k := by unfold k;omega
  refine ⟨X^(k-1)*(X^2-1),1-(X^k)^2,?_,fun t ht => ?_⟩
  · rw [trailingCoeff_eq_coeff_zero]
    all_goals simp [coeff_zero_eq_eval_zero,zero_pow hk.ne']
  let q := exp (-(t:ℂ))
  have hq : q ≠ 0 := exp_ne_zero _
  have hqk : q^k ≠ 0 := pow_ne_zero _ hq
  have hu : 1 - (q^k)^2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have h := congrArg norm e
    rw [norm_one,norm_pow,norm_pow] at h
    have hu := pow_lt_one₀ (norm_nonneg q) (show ‖q‖ < 1 from norm_exp_small ht) hk.ne'
    exact (pow_lt_one₀ (pow_nonneg (norm_nonneg q) k) hu (by decide : 2 ≠ (0:ℕ))).ne h.symm
  have hr : exp t = q⁻¹ := by simp [q,exp_neg]
  simp only [map_mul,map_sub,map_pow,numericC_X,map_one]
  refine ⟨hu,?_⟩
  change (Step61.Site.pivot j t)⁻¹ = q^(k-1)*(q^2-1)/(1-(q^k)^2)
  rw [Step61.Site.pivot,hr,inv_div,inv_pow,inv_inv,inv_inv]
  change (q⁻¹ - q) / (q^k - (q^k)⁻¹) = _
  rw [pow_sub₀ _ hq hk, pow_one]
  have he : q^k - (q^k)⁻¹ ≠ 0 := by
    intro e
    apply hu
    have hh := sub_eq_zero.mp e
    rw [pow_two,show q^k * q^k = 1 from (by nth_rw 1 [hh];exact inv_mul_cancel₀ hqk), sub_self]
  rw [div_eq_div_iff he hu]
  field_simp
  <;> ring

end XXZ.Step65.Integral
end
