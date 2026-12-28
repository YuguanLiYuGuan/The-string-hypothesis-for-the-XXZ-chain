import XXZ.FcBetheEquation
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Leading terms of the scalar transfer relation in finite.tex.
The same factor 4 exp(-2u-η) is used for all five shifted arguments.
We work on the positive real spectral ray. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step37.FcWronskian

def rayScale (η : ℂ) (u : ℝ) : ℂ := 4 * exp (-η) * exp (-(u : ℂ)) ^ 2

theorem rayScale_ne (η : ℂ) (u : ℝ) : rayScale η u ≠ 0 := by
  unfold rayScale
  exact mul_ne_zero (mul_ne_zero (by norm_num) (exp_ne_zero _)) (pow_ne_zero _ (exp_ne_zero _))

private theorem small_exp : Tendsto (fun u : ℝ => exp (-(u : ℂ))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ofReal_exp, ofReal_neg, ofReal_zero] using
    (continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero

theorem rayScale_zero (η : ℂ) : Tendsto (rayScale η) atTop (𝓝 0) := by
  unfold rayScale
  simpa only [ ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using
    (small_exp.pow 2).const_mul (4 * exp (-η))

theorem s_scaled (η a : ℂ) :
    Tendsto (fun u : ℝ => rayScale η u * s (u+a)) atTop (𝓝 (exp (a+a-η))) := by
  have h := (((small_exp.pow 2).mul_const (exp (-a))).const_sub (exp a)).pow 2
  have hh := h.const_mul (exp (-η))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at hh
  rw [show a+a-η = -η+(a+a) by ring, exp_add, exp_add, ← sq]
  apply hh.congr'
  filter_upwards with u
  have e : exp (-(u : ℂ)) * (2 * sinh (u+a)) =
      exp a - exp (-(u : ℂ)) ^ 2 * exp (-a) := by
    rw [two_sinh, exp_add, neg_add, exp_add, mul_sub, ← mul_assoc, ← exp_add, neg_add_cancel,
      exp_zero]
    ring
  rw [← e, rayScale, s]
  ring

private theorem inverse_double (η : ℂ) :
    Tendsto (fun u : ℝ => (sinh (2*(u : ℂ)+η))⁻¹) atTop (𝓝 0) := by
  have h := ((small_exp.pow 4).mul_const (exp (-η))).const_sub (exp η)
  have hz : exp η - 0 ^ (4 : ℕ) * exp (-η) ≠ 0 := by simp
  have h' := ((small_exp.pow 2).const_mul 2).div h hz
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at h'
  apply h'.congr'
  filter_upwards with u
  have e : exp η - exp (-(u : ℂ)) ^ 4 * exp (-η) =
      (2 * exp (-(u : ℂ)) ^ 2) * sinh (2*(u : ℂ)+η) := by
    rw [mul_comm 2, mul_assoc, two_sinh, two_mul, exp_add, exp_add, neg_add, exp_add,
      neg_add, exp_add, exp_neg (u : ℂ)]
    field_simp
  simp only [Pi.div_apply]
  rw [e, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀
    (mul_ne_zero (two_ne_zero' ℂ) (pow_ne_zero _ (exp_ne_zero _))), one_mul]

theorem transfer_prefactor (η : ℂ) :
    Tendsto (fun u : ℝ => 2 * sinh (u+η) * cosh u / sinh (2*(u : ℂ)+η)) atTop (𝓝 1) ∧
    Tendsto (fun u : ℝ => 2 * sinh u * cosh (u+η) / sinh (2*(u : ℂ)+η)) atTop (𝓝 1) := by
  have h := (inverse_double η).const_mul (sinh η)
  have hn : ∀ᶠ u : ℝ in atTop, sinh (2*(u : ℂ)+η) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (|η.re|+1)] with u hu
    intro h0
    have h2 := congrArg (fun x : ℂ => ‖x‖) (show exp (2*(u : ℂ)+η) =
      exp (-(2*(u : ℂ)+η)) from sub_eq_zero.mp (by rw [← two_sinh,h0,mul_zero]))
    simp only [norm_exp, neg_re, two_mul, add_re, ofReal_re] at h2
    have hh := Real.exp_injective h2
    linarith [neg_le_abs η.re, abs_nonneg η.re]
  rw [mul_zero] at h
  constructor
  · have hh := h.const_add 1
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [hn] with u hu
    have e : 2 * sinh (u+η) * cosh u = sinh (2*(u : ℂ)+η) + sinh η := by
      conv_rhs => rw [show 2*(u : ℂ)+η = (u+η)+u by ring,
        show sinh η = sinh ((u+η)-u) by rw [add_sub_cancel_left]]
      rw [sinh_add (u+η), sinh_sub (u+η)]
      ring
    rw [e, add_div, div_self hu, div_eq_mul_inv]
  · have hh := h.const_sub 1
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hn] with u hu
    have e : 2 * sinh u * cosh (u+η) = sinh (2*(u : ℂ)+η) - sinh η := by
      conv_rhs => rw [show 2*(u : ℂ)+η = (u+η)+u by ring,
        show sinh η = sinh ((u+η)-u) by rw [add_sub_cancel_left]]
      rw [sinh_add (u+η), sinh_sub (u+η)]
      ring
    rw [e, sub_div, div_self hu, div_eq_mul_inv]

theorem input_scaled (η : ℂ) {z : ℝ → ℂ} {b : ℂ}
    (hz : Tendsto (fun u => rayScale η u * z u) atTop (𝓝 b))
    (m : ℕ) (c : ℂ) (v : Fin m → ℂ) :
    Tendsto (fun u => rayScale η u ^ m * (input m c v).eval (z u))
      atTop (𝓝 (b^m * c)) := by
  induction m with
  | zero => simp [input]
  | succ m ih =>
    have h := (hz.mul (ih (fun i => v i.succ))).add
      (((rayScale_zero η).pow (m+1)).mul_const (v 0))
    rw [zero_pow (by omega : m + 1 ≠ 0),zero_mul,add_zero,← mul_assoc,← pow_succ'] at h
    apply h.congr'
    filter_upwards with u
    simp only [input, eval_add, eval_mul, eval_X, eval_C, pow_succ]
    ring

end XXZ.Step37.FcWronskian
