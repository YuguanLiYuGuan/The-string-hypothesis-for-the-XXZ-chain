import XXZ.PhaseThreeGeneratingMain
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.DSlope

/-! The expansion in Step 61 arithmetic §2. The leading base at angle
θ/s is 1+u after division by 4. Expand the polynomial Tₛ(1+2u), and
compare with (1+v)^(s²) for 1+v = exp(τ/s²). This computes the second
coefficient without choosing a differentiable square root at zero. -/

noncomputable section
open Finset Filter Complex
open Polynomial.Chebyshev
open scoped Topology
namespace XXZ.PhaseThreeCount.Main

/-- A branch of inverse cosine continuous at the point 1. -/
def argCos (x : ℂ) := -log (x + (x^2-1)^((2:ℂ)⁻¹)) * I

theorem cos_argCos (x : ℂ) : cos (argCos x) = x := by
  let a := (x^2-1)^((2:ℂ)⁻¹)
  have h : a^2 = x^2-1 := by
    simpa only [Nat.cast_ofNat] using cpow_nat_inv_pow (x^2-1) (show (2:ℕ) ≠ 0 by decide)
  have e : (x+a)*(x-a) = 1 := by linear_combination -h
  have hn := left_ne_zero_of_mul (e.trans_ne one_ne_zero)
  have hi : (x+a)⁻¹ = x-a := inv_eq_of_mul_eq_one_right e
  have ha : argCos x * I = log (x+a) := by
    unfold argCos a
    rw [mul_assoc,I_mul_I,mul_neg_one,neg_neg]
  rw [cos,neg_mul,ha,exp_neg,exp_log hn,hi]
  ring

theorem argCos_limit {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 1)) :
    Tendsto (fun n => argCos (x n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (x n)^2 - 1) atTop (𝓝 0) := by
    simpa using (hx.pow 2).sub_const 1
  have h0 : ContinuousAt (fun z : ℂ => z^((2:ℂ)⁻¹)) 0 :=
    continuousAt_cpow_const_of_re_pos (.inl (by simp)) (by norm_num)
  have hy := hx.add (h0.tendsto.comp h)
  rw [zero_cpow (by norm_num : (2:ℂ)⁻¹ ≠ 0),add_zero] at hy
  have hL := (continuousAt_clog one_mem_slitPlane).tendsto.comp hy
  simpa only [argCos,Function.comp_def,log_one,neg_zero,zero_mul] using hL.neg.mul_const I

theorem cheb_expansion (s : ℕ) :
    ∃ B : ℂ → ℂ, Continuous B ∧ B 0 = (s:ℂ)^2*((s:ℂ)^2-1)/3 ∧
      ∀ u, (T ℂ s).eval (1+2*u) = 1 + 2*(s:ℂ)^2*u + 2*u^2*B u := by
  induction s using Nat.twoStepInduction with
  | zero => exact ⟨fun _ => 0,continuous_const,by norm_num,fun u => by simp⟩
  | one => exact ⟨fun _ => 0,continuous_const,by norm_num,fun u => by simp⟩
  | more m h k =>
    obtain ⟨A,ha,h0,he⟩ := h
    obtain ⟨B,hb,h1,hf⟩ := k
    refine ⟨fun u => 2*(1+2*u)*B u - A u + 4*((m:ℂ)+1)^2,by fun_prop,?_,?_⟩
    · simp only [h0,h1]
      push_cast
      ring
    intro u
    rw [show ((m+2:ℕ):ℤ) = (m:ℤ)+2 by omega,T_add_two,Polynomial.eval_sub,
      Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
      show (m:ℤ)+1 = ((m+1:ℕ):ℤ) by omega,hf,he]
    push_cast
    ring

theorem binomial_expansion (m : ℕ) :
    ∃ B : ℂ → ℂ, Continuous B ∧ B 0 = (m:ℂ)*((m:ℂ)-1)/2 ∧
      ∀ v, (1+v)^m = 1 + (m:ℂ)*v + v^2*B v := by
  induction m with
  | zero => exact ⟨fun _ => 0,continuous_const,by norm_num,fun v => by simp⟩
  | succ m ih =>
    obtain ⟨B,hb,h0,he⟩ := ih
    refine ⟨fun v => (1+v)*B v + m,by fun_prop,?_,?_⟩
    · simp only [h0]
      push_cast
      ring
    intro v
    rw [pow_succ,he]
    push_cast
    ring

def scale (z : ℂ) (n : ℕ) := z / ↑(Real.sqrt n)

theorem scale_limit (z : ℂ) : Tendsto (scale z) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  unfold scale
  simpa only [div_eq_mul_inv,ofReal_inv,ofReal_zero,mul_zero] using
    (h.ofReal.const_mul z)

theorem exp_scale_limit (z : ℂ) : Tendsto (fun n => exp (scale z n)) atTop (𝓝 1) := by
  simpa only [exp_zero,Function.comp_def] using continuous_exp.continuousAt.tendsto.comp (scale_limit z)

theorem exp_scale_sq (z : ℂ) :
    Tendsto (fun n : ℕ => n*(exp (scale z n)-1)^2) atTop (𝓝 (z^2)) := by
  have h : Tendsto (fun n => dslope exp 0 (scale z n)) atTop (𝓝 1) := by
    have he := continuousAt_dslope_same.mpr (hasDerivAt_exp 0).differentiableAt
    simpa only [Function.comp_def,dslope_same,(hasDerivAt_exp 0).deriv,exp_zero] using
      he.tendsto.comp (scale_limit z)
  have h' := (h.pow 2).const_mul (z^2)
  rw [one_pow,mul_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have ha : (n:ℂ) * scale z n ^ 2 = z^2 := by
    unfold scale
    rw [div_pow,← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n),ofReal_natCast,
      mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
  have hb := sub_smul_dslope exp 0 (scale z n)
  rw [sub_zero, smul_eq_mul,exp_zero] at hb
  rw [← hb,mul_pow,← mul_assoc, ha]

end XXZ.PhaseThreeCount.Main
