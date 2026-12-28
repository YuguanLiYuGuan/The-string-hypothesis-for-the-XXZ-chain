import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Section 6, Lemma 6.4. Approach zero along a/t, where 2a is the
nonzero residue of the exponent. On this ray its real part is eventually
at least t. Thus each meromorphic coefficient divided by exp tends to zero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}

def ray (a : ℂ) (t : ℝ) : ℂ := a / (t:ℂ)

theorem ray_zero (ha : a ≠ 0) : Tendsto (ray a) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := (continuous_ofReal.tendsto (0:ℝ)).comp
      (tendsto_inv_atTop_zero (𝕜:=ℝ))
    unfold ray
    simpa [Function.comp_def,div_eq_mul_inv] using h.const_mul a
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact div_ne_zero ha (ofReal_ne_zero.mpr ht.ne')

theorem ray_re (ha : a ≠ 0) (hf : Tendsto (fun z => z * f z) (𝓝[≠] 0) (𝓝 (2*a))) :
    ∀ᶠ t in atTop, t ≤ (f (ray a t)).re := by
  have h := (hf.comp (ray_zero ha)).div_const a
  have h' := (continuous_re.tendsto _).comp h
  rw [mul_div_cancel_right₀ _ ha,show (2:ℂ).re = 2 by norm_num] at h'
  filter_upwards [eventually_gt_atTop (0:ℝ),h'.eventually (lt_mem_nhds (by norm_num : (1:ℝ)<2))]
    with t ht h₁
  change 1 < (ray a t * f (ray a t) / a).re at h₁
  rw [show ray a t * f (ray a t) / a = f (ray a t) / (t:ℂ) by
    unfold ray; field_simp, div_ofReal_re] at h₁
  exact (one_lt_div ht).mp h₁ |>.le

theorem ray_inv_pow (ha : a ≠ 0) (hf : Tendsto (fun z => z * f z) (𝓝[≠] 0) (𝓝 (2*a)))
    (n : ℕ) : Tendsto (fun t => (ray a t ^ n * exp (f (ray a t)))⁻¹) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).div_const (‖a‖^n)
  rw [zero_div] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ),ray_re ha hf] with t ht h₁
  rw [norm_inv,norm_mul,norm_pow,norm_exp,ray,norm_div,norm_real,Real.norm_of_nonneg ht.le,
    div_pow,mul_inv,inv_div,← Real.exp_neg]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h₁)) (pow_nonneg ht.le n))
    (by positivity)

theorem negligible (ha : a ≠ 0) (hf : Tendsto (fun z => z * f z) (𝓝[≠] 0) (𝓝 (2*a)))
    (hg : MeromorphicAt g 0) :
    Tendsto (fun t => g (ray a t) / exp (f (ray a t))) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := hg
  simp only [sub_zero,smul_eq_mul] at hn
  have h := (hn.continuousAt.tendsto.comp
    ((ray_zero ha).mono_right nhdsWithin_le_nhds)).mul (ray_inv_pow ha hf n)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have ht' : ray a t ≠ 0 := div_ne_zero ha (ofReal_ne_zero.mpr ht.ne')
  simp only [Function.comp_apply,mul_inv,← mul_assoc]
  field_simp

#print axioms XXZ.AnnalsGibbs.Distinct.ray_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ray_re
#print axioms XXZ.AnnalsGibbs.Distinct.ray_inv_pow
#print axioms XXZ.AnnalsGibbs.Distinct.negligible
end XXZ.AnnalsGibbs.Distinct
end
