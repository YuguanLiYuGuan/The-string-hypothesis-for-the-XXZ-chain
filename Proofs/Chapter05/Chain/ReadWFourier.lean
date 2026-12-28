import ReadW
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
The Fourier calculation in the reading edition, §5.4.
The substitution u = sigmoid X for the beta integral also occurs in
Niklas-Fraccaro/bracken-melloy-lean, BrackenMelloy/Operator/LogisticFourier.lean,
commit 4a5f918e2e05ecfc5024b3210f0b073cc1348a95 (Apache-2.0).
Here the project uses exp(ikX). We include the zero frequency, the integral
over the positive half-line and the differentiation of the equation for W.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane
namespace WFourier
open Complex (I)

/-- The kernel g(X) = sech²(X/2)/4 is the derivative of the sigmoid function. -/
def g (X : ℝ) : ℝ := Real.sigmoid X * (1 - Real.sigmoid X)

theorem g_pos (X : ℝ) : 0 < g X :=
  mul_pos (Real.sigmoid_pos X) (sub_pos.mpr (Real.sigmoid_lt_one X))

theorem g_exp (X : ℝ) : g X = Real.exp X / (1 + Real.exp X) ^ 2 := by
  rw [g, ← Real.sigmoid_neg, Real.sigmoid_def, Real.sigmoid_def, neg_neg, Real.exp_neg]
  have := Real.exp_pos X
  field_simp
  ring

theorem g_eq (X : ℝ) : g X = 1 / (4 * Real.cosh (X / 2) ^ 2) := by
  have h : 4 * Real.cosh (X / 2) ^ 2 = 2 * Real.cosh X + 2 := by
    have he := Real.cosh_two_mul (X / 2)
    rw [show 2 * (X / 2) = X by ring] at he
    linarith [Real.cosh_sq (X / 2)]
  rw [g_exp, h, Real.cosh_eq, Real.exp_neg]
  have := Real.exp_pos X
  field_simp
  ring

/-- The change of variables t = exp(X) used in the manuscript. -/
theorem ft_g_Ioi (k : ℝ) :
    ft g k = ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (I * k) / (1 + (t : ℂ)) ^ 2 := by
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun X _ => (Real.hasDerivAt_exp X).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t : ℝ => (t : ℂ) ^ (I * k) / (1 + (t : ℂ)) ^ 2)
  rw [image_univ, Real.range_exp, setIntegral_univ] at he
  rw [he, ft]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  beta_reduce
  have hp := Real.exp_pos X
  rw [abs_of_pos hp, Complex.real_smul, g_exp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le, Real.log_exp, show (X : ℂ) * (I * k) = k * X * I by ring]
  push_cast
  ring

/-- Substitution u = exp(X)/(1+exp(X)). Both beta parameters have real part one. -/
theorem ft_g_beta (k : ℝ) :
    ft g k = Complex.betaIntegral (1 + (k : ℂ) * I) (1 - (k : ℂ) * I) := by
  let F (u : ℝ) : ℂ := (u : ℂ) ^ (k * I) * ((1 - u : ℝ) : ℂ) ^ (-(k * I))
  have hb : Complex.betaIntegral (1 + (k : ℂ) * I) (1 - (k : ℂ) * I) =
      ∫ u in Ioo (0 : ℝ) 1, F u := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp only [F, add_sub_cancel_left, sub_right_comm (1 : ℂ) _ 1, sub_self, zero_sub,
      Complex.ofReal_sub, Complex.ofReal_one]
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun X _ => (Real.hasDerivAt_sigmoid X).hasDerivWithinAt) Real.sigmoid_injective.injOn F
  rw [image_univ, Real.range_sigmoid, setIntegral_univ] at he
  rw [hb, he, ft]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  beta_reduce
  have hσ := Real.sigmoid_pos X
  have hτ := sub_pos.mpr (Real.sigmoid_lt_one X)
  have hlog : Real.log (Real.sigmoid X) - Real.log (1 - Real.sigmoid X) = X := by
    rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg, Real.log_mul hσ.ne' (Real.exp_ne_zero _),
      Real.log_exp]
    ring
  change _ = |g X| • F (Real.sigmoid X)
  rw [abs_of_pos (g_pos X), Complex.real_smul, mul_comm _ ((g X : ℝ) : ℂ)]
  congr 1
  unfold F
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne'), ← Complex.exp_add,
    ← Complex.ofReal_log hσ.le, ← Complex.ofReal_log hτ.le]
  congr 1
  have hl := congrArg Complex.ofReal hlog
  rw [Complex.ofReal_sub] at hl
  linear_combination -(k * I) * hl

/-- The limiting value at k = 0 is one. -/
def multiplier (k : ℝ) : ℝ := if k = 0 then 1 else π * k / Real.sinh (π * k)

theorem ft_g (k : ℝ) : ft g k = (multiplier k : ℂ) := by
  rw [ft_g_beta, multiplier]
  by_cases hk : k = 0
  · subst k
    simp [Complex.betaIntegral_eval_one_right (u := 1) (by norm_num)]
  rw [ite_eq_right hk]
  have hβ := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := 1 + (k : ℂ) * I) (t := 1 - (k : ℂ) * I) (by simp) (by simp)
  rw [show (1 + (k : ℂ) * I) + (1 - k * I) = 2 by ring, show Complex.Gamma 2 = 1 by simp,
    one_mul] at hβ
  rw [← hβ, add_comm (1 : ℂ), Complex.Gamma_add_one _
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) Complex.I_ne_zero),
    mul_assoc, Complex.Gamma_mul_Gamma_one_sub, ← mul_assoc (π : ℂ), Complex.sin_mul_I]
  push_cast
  field_simp

theorem multiplier_ne (k : ℝ) : multiplier k ≠ 0 := by
  unfold multiplier
  split
  · exact one_ne_zero
  · apply div_ne_zero
    · positivity
    · rw [Ne, Real.sinh_eq_zero]
      positivity

theorem g_int : Integrable g := by
  by_contra h
  have hm : (multiplier 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multiplier_ne 0)
  apply hm
  rw [← ft_g, ft]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, integral_complex_ofReal,
    integral_undef h]

theorem g_cont : Continuous g :=
  continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)

theorem g_bound (X : ℝ) : ‖g X‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (g_pos X)]
  exact (mul_le_of_le_one_right (Real.sigmoid_nonneg X)
    (sub_le_self _ (Real.sigmoid_nonneg X))).trans (Real.sigmoid_le_one X)

theorem tanh_half_deriv (X : ℝ) :
    HasDerivAt (fun X : ℝ => Real.tanh (X / 2)) (2 * g X) X := by
  have he : (fun X : ℝ => Real.tanh (X / 2)) = fun X => 2 * Real.sigmoid X - 1 := by
    funext x
    rw [Term.tanh_exp, Real.sigmoid_def, Real.exp_neg]
    have := Real.exp_pos x
    field_simp
    ring
  rw [he]
  exact ((Real.hasDerivAt_sigmoid X).const_mul 2).sub_const 1

/-- Differentiation under the integral. The bound 2s|W| is integrable. -/
theorem tanh_integral_deriv {s : ℝ} (hs : 0 < s) {W : ℝ → ℝ} (hi : Integrable W) (X : ℝ) :
    HasDerivAt (fun X => s / 2 * ∫ x, W x * Real.tanh (s * (X - x) / 2))
      (conv (fun t => s ^ 2 * g (s * t)) W X) X := by
  have htc (Y : ℝ) : Continuous (fun x => Real.tanh (s * (Y - x) / 2)) :=
    tanh_cont.comp (by fun_prop)
  have hgc : Continuous (fun x => 2 * s * g (s * (X - x))) :=
    continuous_const.mul (g_cont.comp (by fun_prop))
  have hti := hi.mul_bdd (c := 1) (htc X).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact (Real.abs_tanh_lt_one _).le)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun Y x => W x * Real.tanh (s * (Y - x) / 2))
    (F' := fun Y x => W x * (2 * s * g (s * (Y - x))))
    (s := univ) (x₀ := X) (μ := volume) (bound := fun x => |W x| * (2 * s)) univ_mem
    (Eventually.of_forall fun Y => hi.aestronglyMeasurable.mul (htc Y).aestronglyMeasurable)
    hti (hi.aestronglyMeasurable.mul hgc.aestronglyMeasurable)
    (ae_of_all _ fun x Y _ => by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * s)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (g_bound _)) (abs_nonneg _))
    (hi.abs.mul_const _)
    (ae_of_all _ fun x Y _ => by
      have hx : HasDerivAt (fun Y => s * (Y - x)) s Y := by
        simpa using ((hasDerivAt_id Y).sub_const x).const_mul s
      have h := (tanh_half_deriv (s * (Y - x))).comp Y hx
      exact (h.const_mul (W x)).congr_deriv (by ring))).2
  refine (hd.const_mul (s / 2)).congr_deriv ?_
  rw [← integral_const_mul, conv]
  exact integral_congr_ae (ae_of_all _ fun x => by beta_reduce; ring)

variable {α : ℝ} {J : ℕ}

/-- The real-axis identity for the derivative, valid also at X = 0. -/
theorem convolution_zero (hC : Complete α J) (z : ℝ) :
    conv (fun t => per α J ^ 2 * g (per α J * t)) (WE α J 0 z) =
      fun X => -Real.tanh (z / 2) * g X := by
  have he : (fun X => per α J / 2 * ∫ x, WE α J 0 z x * Real.tanh (per α J * (X - x) / 2)) =
      fun X => -(1 / 2) * Real.tanh (z / 2) * Real.tanh (X / 2) := by
    funext X
    have hw : |(X : ℂ).im| < π / per α J := by
      rw [Complex.ofReal_im, abs_zero]
      exact div_pos Real.pi_pos (per_pos α J)
    apply Complex.ofReal_injective
    rw [← oddP_real, oddP_zero hC z hw]
    push_cast
    rfl
  funext X
  have hd := tanh_integral_deriv (per_pos α J) (WE_int hC.isLen 0 z) X
  rw [he] at hd
  exact hd.unique (((tanh_half_deriv X).const_mul (-(1 / 2) * Real.tanh (z / 2))).congr_deriv (by ring))

/-- The factor s comes from the Jacobian of t ↦ st and the prefactor s². -/
theorem scaled_ft {s : ℝ} (hs : 0 < s) (k : ℝ) :
    ft (fun t => s ^ 2 * g (s * t)) k = (s : ℂ) * ft g (k / s) := by
  have he := Measure.integral_comp_mul_left
    (fun x : ℝ => Complex.exp (((k / s : ℝ) : ℂ) * x * I) * (g x : ℂ)) s
  rw [abs_of_pos (inv_pos.mpr hs), Complex.real_smul] at he
  have he' : ft (fun t => g (s * t)) k = ((s⁻¹ : ℝ) : ℂ) * ft g (k / s) := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) he
    beta_reduce
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      show k / s * (s * t) = k * t by field_simp]
  rw [ft_smul, he', ← mul_assoc, ← Complex.ofReal_mul,
    show s ^ 2 * s⁻¹ = s by field_simp]

#print axioms tanh_integral_deriv
#print axioms convolution_zero
#print axioms scaled_ft
/-- Solving the convolution equation in Fourier space requires a nonzero multiplier. -/
theorem WE_ft_div (hC : Complete α J) (z k : ℝ) :
    ft (WE α J 0 z) k = ((-Real.tanh (z / 2) : ℝ) : ℂ) * ft g k /
      ((per α J : ℂ) * ft g (k / per α J)) := by
  have hs := per_pos α J
  have hn : ft g (k / per α J) ≠ 0 := by
    rw [ft_g]
    exact Complex.ofReal_ne_zero.mpr (multiplier_ne _)
  apply (eq_div_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hn)).mpr
  rw [mul_comm, ← scaled_ft hs,
    ← ft_conv ((g_int.comp_mul_left' hs.ne').const_mul _) (WE_int hC.isLen 0 z),
    convolution_zero hC z, ft_smul]

theorem multiplier_ratio {s : ℝ} (hs : 0 < s) (k : ℝ) :
    multiplier k / (s * multiplier (k / s)) = Sh (1 / s) k := by
  by_cases hk : k = 0
  · simp [hk, multiplier, Sh]
  have hk' := div_ne_zero hk hs.ne'
  have hs1 : Real.sinh (π * k) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hk)
  have hs2 : Real.sinh (π * (k / s)) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hk')
  rw [multiplier, multiplier, Sh, ite_eq_right hk, ite_eq_right hk', ite_eq_right hk,
    show π * (1 / s) * k = π * (k / s) by ring]
  field_simp

/-- A second computation of W. This proof uses only the midline equation and
injectivity of the Fourier transform on continuous bounded integrable functions. -/
theorem WE_via_Fourier (hC : Complete α J) (z : ℝ) :
    WE α J 0 z = fun x => -Real.tanh (z / 2) * KK (1 / per α J) x := by
  obtain ⟨hc, hb⟩ := Ang.WE_reg α J 0 z
  obtain ⟨hp, hl⟩ := WE_width hC
  refine ft_inj ⟨hc, WE_int hC.isLen 0 z, hb⟩ ((den_KK hp hl).ci.smul _) fun k => ?_
  rw [WE_ft_div hC, ft_smul, ft_KK (by rwa [abs_of_pos hp]), ft_g, ft_g,
    ← multiplier_ratio (per_pos α J), Complex.ofReal_div, Complex.ofReal_mul, mul_div_assoc]

#print axioms WE_ft_div
#print axioms multiplier_ratio
#print axioms WE_via_Fourier
#print axioms ft_g_Ioi
#print axioms ft_g_beta
#print axioms ft_g
#print axioms g_int

end WFourier
end XXZ.AnnalsGibbs.TBA.Plane

