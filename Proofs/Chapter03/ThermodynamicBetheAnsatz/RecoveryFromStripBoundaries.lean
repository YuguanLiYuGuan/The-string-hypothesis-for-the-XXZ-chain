import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
The shift formula (3.25): for G bounded and holomorphic in |Im w| < t and
continuous up to the edges,

  ∫ s(x-u) (G(u + i t) + G(u - i t)) du = G(x),   s(x) = sech(π x / 2t) / 4t.

We integrate (G(w) - G(x)) / sinh(π (w-x) / 2t) over the boundary of the strip.
The subtraction removes the pole, so only ∫ s = 1/2 is needed.  With
G(w) = exp(i k w) the formula contains the Fourier transform 1 / (2 cosh t k).
-/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Real Interval

namespace XXZ.AnnalsGibbs.TBA

theorem sech_substitution :
    IntegrableOn (fun v : ℝ => (Real.cosh v)⁻¹) univ ∧ ∫ v : ℝ, (Real.cosh v)⁻¹ = π := by
  have hd : ∀ v ∈ (univ : Set ℝ), HasDerivWithinAt Real.sinh (Real.cosh v) univ v :=
    fun v _ => (Real.hasDerivAt_sinh v).hasDerivWithinAt
  have hi : InjOn Real.sinh univ := Real.sinh_injective.injOn
  have hr : Real.sinh '' univ = univ := by rw [image_univ, Real.sinh_surjective.range_eq]
  have he : ∀ v : ℝ, |Real.cosh v| • (1 + Real.sinh v ^ 2)⁻¹ = (Real.cosh v)⁻¹ := by
    intro v
    have h := Real.cosh_sq v
    have hp := Real.cosh_pos v
    rw [abs_of_pos hp, smul_eq_mul, show 1 + Real.sinh v ^ 2 = Real.cosh v ^ 2 by linarith]
    field_simp
  constructor
  · have := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hi
      (fun x => (1 + x ^ 2)⁻¹)).1 (by rw [hr]; exact integrable_inv_one_add_sq.integrableOn)
    simpa only [he] using this
  · have := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi
      (fun x => (1 + x ^ 2)⁻¹)
    rw [hr] at this
    simp only [he, setIntegral_univ] at this
    rw [← this, integral_univ_inv_one_add_sq]

theorem integrable_sech {c : ℝ} (hc : c ≠ 0) : Integrable fun v : ℝ => (Real.cosh (c * v))⁻¹ :=
  (integrableOn_univ.1 sech_substitution.1).comp_mul_left' hc

theorem integral_sech {c : ℝ} (hc : 0 < c) : ∫ v : ℝ, (Real.cosh (c * v))⁻¹ = π / c := by
  rw [Measure.integral_comp_mul_left (fun v => (Real.cosh v)⁻¹) c, sech_substitution.2,
    abs_of_pos (by positivity), smul_eq_mul]
  ring

/-- The line kernel sech(π x / 2t) / (4t). -/
def sLine (t x : ℝ) : ℝ := (Real.cosh (π / (2*t) * x))⁻¹ / (4*t)

theorem sLine_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < sLine t x := by
  have := Real.cosh_pos (π / (2*t) * x)
  unfold sLine
  positivity

theorem sLine_neg (t x : ℝ) : sLine t (-x) = sLine t x := by
  unfold sLine
  rw [mul_neg, Real.cosh_neg]

theorem continuous_sLine (t : ℝ) : Continuous (sLine t) := by
  unfold sLine
  exact ((Real.continuous_cosh.comp (by fun_prop)).inv₀ fun x => (Real.cosh_pos _).ne').div_const _

theorem integrable_sLine {t : ℝ} (ht : 0 < t) : Integrable (sLine t) :=
  (integrable_sech (by positivity)).div_const _

theorem integral_sLine {t : ℝ} (ht : 0 < t) : ∫ x, sLine t x = 1 / 2 := by
  unfold sLine
  rw [integral_div, integral_sech (by positivity)]
  field_simp
  norm_num

theorem sLine_le {t : ℝ} (ht : 0 < t) (x : ℝ) : sLine t x ≤ 1 / (4*t) := by
  unfold sLine
  gcongr
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)

/-- cosh changes by at most exp |δ| under a shift by δ. -/
theorem cosh_shift (a δ : ℝ) : Real.cosh a ≤ Real.exp |δ| * Real.cosh (a + δ) := by
  have h1 : Real.exp a ≤ Real.exp |δ| * Real.exp (a + δ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le δ])
  have h2 : Real.exp (-a) ≤ Real.exp |δ| * Real.exp (-(a + δ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [le_abs_self δ])
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith

theorem sLine_shift {t : ℝ} (ht : 0 < t) (u δ : ℝ) :
    sLine t (u + δ) ≤ Real.exp (π / (2*t) * |δ|) * sLine t u := by
  have hc : 0 < π / (2*t) := by positivity
  have h := cosh_shift (π / (2*t) * u) (π / (2*t) * δ)
  rw [abs_mul, abs_of_pos hc, ← mul_add] at h
  have h1 := Real.cosh_pos (π / (2*t) * u)
  have h2 := Real.cosh_pos (π / (2*t) * (u + δ))
  unfold sLine
  rw [← mul_div_assoc]
  gcongr
  rw [inv_le_iff_one_le_mul₀ h2, mul_assoc, inv_mul_eq_div, ← mul_div_assoc, one_le_div h1]
  exact h

section Shift

theorem sinh_norm_ge (a b : ℝ) : |Real.sinh a| ≤ ‖sinh (a + b * I)‖ := by
  have h : sinh (a + b * I) = ((Real.sinh a * Real.cos b : ℝ) : ℂ) +
      ((Real.cosh a * Real.sin b : ℝ) : ℂ) * I := by
    rw [sinh_add, sinh_mul_I, cosh_mul_I]
    push_cast
    ring
  rw [h, ← abs_norm, ← sq_le_sq, ← normSq_eq_norm_sq, normSq_add_mul_I]
  have h1 := Real.sin_sq_add_cos_sq b
  have h2 := Real.cosh_sq a
  nlinarith [sq_nonneg (Real.sin b), sq_nonneg (Real.sinh a)]

theorem sinh_ne_zero_strip {z : ℂ} (hz : |z.im| ≤ π / 2) (h0 : z ≠ 0) : sinh z ≠ 0 := by
  intro h
  have he : sinh (z.re + z.im * I) = ((Real.sinh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.cosh z.re * Real.sin z.im : ℝ) : ℂ) * I := by
    rw [sinh_add, sinh_mul_I, cosh_mul_I]
    push_cast
    ring
  rw [re_add_im, h] at he
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp only [zero_re, zero_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, zero_mul, sub_self, add_zero, zero_add] at h1 h2
  have h3 : Real.sin z.im = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd h (Real.cosh_pos _).ne'
    · exact h
  have hp := Real.pi_pos
  have h4 := abs_le.1 hz
  have him : z.im = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h3
  rw [him, Real.cos_zero, mul_one] at h1
  exact h0 (Complex.ext (Real.sinh_eq_zero.1 h1.symm) him)

variable {t : ℝ} {G : ℂ → ℂ} {M : ℝ}

/-- The quotient with its removable singularity at x. -/
def quot (t : ℝ) (G : ℂ → ℂ) (x : ℝ) (w : ℂ) : ℂ :=
  dslope G x w / dslope (fun w : ℂ => sinh ((π / (2*t) : ℝ) * (w - x))) x w

theorem quot_of_ne (x : ℝ) {w : ℂ} (hw : w ≠ x) :
    quot t G x w = (G w - G x) / sinh ((π / (2*t) : ℝ) * (w - x)) := by
  have h : w - x ≠ 0 := sub_ne_zero.2 hw
  unfold quot
  rw [dslope_of_ne _ hw, dslope_of_ne _ hw, slope_def_field, slope_def_field]
  simp only [sub_self, mul_zero, sinh_zero, sub_zero]
  rw [div_div_div_cancel_right₀ h]

theorem denom_ne_zero (ht : 0 < t) (x : ℝ) {w : ℂ} (hw : |w.im| ≤ t) :
    dslope (fun w : ℂ => sinh ((π / (2*t) : ℝ) * (w - x))) x w ≠ 0 := by
  have hc : 0 < π / (2*t) := by positivity
  rcases eq_or_ne w x with rfl | hne
  · rw [dslope_same]
    have h : HasDerivAt (fun w : ℂ => sinh ((π / (2*t) : ℝ) * (w - x)))
        (cosh ((π / (2*t) : ℝ) * ((x:ℂ) - x)) * ((π / (2*t) : ℝ) * 1)) x :=
      (((hasDerivAt_id _).sub_const _).const_mul _).csinh
    rw [h.deriv, sub_self, mul_zero, cosh_zero, one_mul, mul_one]
    exact_mod_cast hc.ne'
  · rw [dslope_of_ne _ hne, slope_def_field]
    simp only [sub_self, mul_zero, sinh_zero, sub_zero]
    refine div_ne_zero (sinh_ne_zero_strip ?_ ?_) (sub_ne_zero.2 hne)
    · rw [im_ofReal_mul, sub_im, ofReal_im, sub_zero, abs_mul, abs_of_pos hc]
      calc π / (2*t) * |w.im| ≤ π / (2*t) * t := by gcongr
        _ = π / 2 := by field_simp
    · exact mul_ne_zero (by exact_mod_cast hc.ne') (sub_ne_zero.2 hne)

theorem quot_continuousOn (ht : 0 < t) (hc : ContinuousOn G {w | |w.im| ≤ t})
    (hd : DifferentiableOn ℂ G {w | |w.im| < t}) (x : ℝ) :
    ContinuousOn (quot t G x) {w | |w.im| ≤ t} := by
  have ho : IsOpen {w : ℂ | |w.im| < t} := isOpen_lt (by fun_prop) continuous_const
  have hx : (x:ℂ) ∈ {w : ℂ | |w.im| < t} := by simpa using ht
  have hn : {w : ℂ | |w.im| ≤ t} ∈ 𝓝 (x:ℂ) :=
    mem_of_superset (ho.mem_nhds hx) fun w (hw : |w.im| < t) => (le_of_lt hw : |w.im| ≤ t)
  refine ContinuousOn.div ((continuousOn_dslope hn).2 ⟨hc, (hd _ hx).differentiableAt
    (ho.mem_nhds hx)⟩) ?_ fun w hw => denom_ne_zero ht x hw
  exact ((continuousOn_dslope hn).2 ⟨by fun_prop, by fun_prop⟩)

theorem quot_differentiableAt (ht : 0 < t) (hd : DifferentiableOn ℂ G {w | |w.im| < t})
    (x : ℝ) {w : ℂ} (hw : |w.im| < t) (hne : w ≠ x) : DifferentiableAt ℂ (quot t G x) w := by
  have ho : IsOpen {w : ℂ | |w.im| < t} := isOpen_lt (by fun_prop) continuous_const
  refine DifferentiableAt.div ((differentiableAt_dslope_of_ne hne).2
    ((hd w hw).differentiableAt (ho.mem_nhds hw))) ?_ (denom_ne_zero ht x hw.le)
  exact (differentiableAt_dslope_of_ne hne).2 (by fun_prop)

theorem sinh_edge (ht : 0 < t) (x u : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    sinh ((π / (2*t) : ℝ) * ((u:ℂ) + ((σ * t : ℝ) : ℂ) * I - x)) =
      σ * I * (Real.cosh (π / (2*t) * (x - u)) : ℂ) := by
  have h : ((π / (2*t) : ℝ) : ℂ) * ((u:ℂ) + ((σ * t : ℝ) : ℂ) * I - x) =
      ((-(π / (2*t) * (x - u)) : ℝ) : ℂ) + ((σ * (π/2) : ℝ) : ℂ) * I := by
    have : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    ring
  rw [h, sinh_add, sinh_mul_I, cosh_mul_I]
  rcases hσ with rfl | rfl <;>
  · push_cast
    simp [Complex.cos_neg, Complex.sin_neg, Complex.cosh_neg]
    ring

theorem edge_ne (ht : 0 < t) (x u : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (u:ℂ) + ((σ * t : ℝ) : ℂ) * I ≠ x := by
  intro h
  have := congrArg Complex.im h
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at this
  rcases hσ with rfl | rfl <;> linarith

theorem edge_mem (ht : 0 < t) (u : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    |((u:ℂ) + ((σ * t : ℝ) : ℂ) * I).im| ≤ t := by
  have : ((u:ℂ) + ((σ * t : ℝ) : ℂ) * I).im = σ * t := by simp
  rw [this]
  rcases hσ with rfl | rfl <;> simp [abs_of_pos ht]

/-- The value of the quotient on an edge of the strip. -/
theorem quot_edge (ht : 0 < t) (x u : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    quot t G x (u + ((σ * t : ℝ) : ℂ) * I) =
      -σ * I * (4 * t) * (sLine t (x - u) * (G (u + ((σ * t : ℝ) : ℂ) * I) - G x)) := by
  rw [quot_of_ne x (edge_ne ht x u σ hσ), sinh_edge ht x u σ hσ, sLine]
  have h1 : (Real.cosh (π / (2*t) * (x - u)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.cosh_pos _).ne'
  have h2 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rcases hσ with rfl | rfl <;>
  · push_cast at h1 ⊢
    field_simp
    simp [I_sq]
    ring

theorem integrable_edge (ht : 0 < t) (hc : ContinuousOn G {w | |w.im| ≤ t})
    (hb : ∀ w, |w.im| ≤ t → ‖G w‖ ≤ M) (x : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Integrable fun u : ℝ => (sLine t (x - u) : ℂ) * G (u + ((σ * t : ℝ) : ℂ) * I) := by
  refine Integrable.mul_bdd (c := M) ((integrable_sLine ht).comp_sub_left x).ofReal ?_
    (Eventually.of_forall fun u => hb _ (edge_mem ht u σ hσ))
  have h : Continuous fun u : ℝ => G (u + ((σ * t : ℝ) : ℂ) * I) :=
    hc.comp_continuous (by fun_prop) fun u => edge_mem ht u σ hσ
  exact h.aestronglyMeasurable

/-- The vertical sides of the rectangle do not contribute. -/
theorem tendsto_side (ht : 0 < t) (hb : ∀ w, |w.im| ≤ t → ‖G w‖ ≤ M) (x : ℝ) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun R : ℝ => ∫ y in (-t)..t, quot t G x (((σ * R : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
  have hc : 0 < π / (2*t) := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hb 0 (by simpa using ht.le))
  have hs : Tendsto (fun R : ℝ => (2 * M) / Real.sinh (π / (2*t) * (R - |x|)) * |t - (-t)|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => π / (2*t) * (R - |x|)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds (C := -|x|)).const_mul_atTop hc
    have h2 : Tendsto Real.sinh atTop atTop :=
      tendsto_atTop_mono' atTop (by
        filter_upwards [eventually_ge_atTop 0] with v hv using Real.self_le_sinh_iff.2 hv)
        tendsto_id
    simpa using ((tendsto_const_nhds (x := 2 * M)).div_atTop (h2.comp h1)).mul_const |t - (-t)|
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [eventually_gt_atTop |x|] with R hR
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
  have hy' : |y| ≤ t := by
    rw [uIoc_of_le (by linarith)] at hy
    exact abs_le.2 ⟨hy.1.le, hy.2⟩
  have hsR : 0 < Real.sinh (π / (2*t) * (R - |x|)) :=
    Real.sinh_pos_iff.2 (mul_pos hc (sub_pos.2 hR))
  have hle : R - |x| ≤ |σ * R - x| := by
    have h0 := abs_nonneg x
    rcases hσ with rfl | rfl
    · rw [one_mul]
      exact (sub_le_sub_left (le_abs_self x) R).trans (le_abs_self _)
    · have := neg_abs_le x
      rw [neg_one_mul, abs_sub_comm, sub_neg_eq_add]
      exact le_trans (by linarith) (le_abs_self _)
  have hw : ((σ * R : ℝ) : ℂ) + y * I ≠ x := by
    intro h
    have h1 := congrArg Complex.re h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at h1
    rw [h1, sub_self, abs_zero] at hle
    linarith
  rw [quot_of_ne x hw, norm_div]
  have hden : Real.sinh (π / (2*t) * (R - |x|)) ≤
      ‖sinh ((π / (2*t) : ℝ) * (((σ * R : ℝ) : ℂ) + y * I - x))‖ := by
    have he : ((π / (2*t) : ℝ) : ℂ) * (((σ * R : ℝ) : ℂ) + y * I - x) =
        ((π / (2*t) * (σ * R - x) : ℝ) : ℂ) + ((π / (2*t) * y : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [he]
    refine le_trans ?_ (sinh_norm_ge _ _)
    rw [Real.abs_sinh, abs_mul, abs_of_pos hc]
    exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hle hc.le)
  have hnum : ‖G (((σ * R : ℝ) : ℂ) + y * I) - G x‖ ≤ 2 * M := by
    have h1 := hb (((σ * R : ℝ) : ℂ) + y * I) (by simpa using hy')
    have h2 := hb x (by simpa using ht.le)
    linarith [norm_sub_le (G (((σ * R : ℝ) : ℂ) + y * I)) (G x)]
  gcongr

/-- The shift formula (3.25) on the line. -/
theorem strip_shift (ht : 0 < t) (hc : ContinuousOn G {w | |w.im| ≤ t})
    (hd : DifferentiableOn ℂ G {w | |w.im| < t}) (hb : ∀ w, |w.im| ≤ t → ‖G w‖ ≤ M) (x : ℝ) :
    ∫ u : ℝ, (sLine t (x - u) : ℂ) * (G (u + t * I) + G (u - t * I)) = G x := by
  have hp : (fun u : ℝ => (sLine t (x - u) : ℂ) * G (u + ((1 * t : ℝ) : ℂ) * I)) =
      fun u : ℝ => (sLine t (x - u) : ℂ) * G (u + t * I) := by
    funext u; rw [one_mul]
  have hm : (fun u : ℝ => (sLine t (x - u) : ℂ) * G (u + ((-1 * t : ℝ) : ℂ) * I)) =
      fun u : ℝ => (sLine t (x - u) : ℂ) * G (u - t * I) := by
    funext u; push_cast; ring_nf
  have ip := integrable_edge ht hc hb x 1 (Or.inl rfl)
  have im := integrable_edge ht hc hb x (-1) (Or.inr rfl)
  rw [hp] at ip
  rw [hm] at im
  have i0 : Integrable fun u : ℝ => (sLine t (x - u) : ℂ) * G x :=
    ((integrable_sLine ht).comp_sub_left x).ofReal.mul_const _
  -- the rectangle
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ u in (-R)..R, quot t G x (u + ((-1 * t : ℝ) : ℂ) * I)) -
        (∫ u in (-R)..R, quot t G x (u + ((1 * t : ℝ) : ℂ) * I)) +
        I • (∫ y in (-t)..t, quot t G x (((1 * R : ℝ) : ℂ) + y * I)) -
        I • (∫ y in (-t)..t, quot t G x (((-1 * R : ℝ) : ℂ) + y * I)) = 0 := by
    intro R hR
    have h := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (quot t G x)
      (-R - t * I) (R + t * I) {(x:ℂ)} (countable_singleton _) ?_ ?_
    · simpa using h
    · refine (quot_continuousOn ht hc hd x).mono fun w hw => ?_
      have h2 := (mem_reProdIm.1 hw).2
      simp only [sub_im, neg_im, ofReal_im, neg_zero, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_sub, add_im, zero_add] at h2
      rw [uIcc_of_le (by linarith)] at h2
      exact abs_le.2 h2
    · intro w hw
      have h2 := (mem_reProdIm.1 hw.1).2
      simp only [sub_im, neg_im, ofReal_im, neg_zero, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_sub, add_im, zero_add] at h2
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at h2
      exact quot_differentiableAt ht hd x (abs_lt.2 h2) fun h => hw.2 h
  -- the edges
  have hedge : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Integrable (fun u : ℝ => (sLine t (x - u) : ℂ) * G (u + ((σ * t : ℝ) : ℂ) * I)) →
      Tendsto (fun R : ℝ => ∫ u in (-R)..R, quot t G x (u + ((σ * t : ℝ) : ℂ) * I)) atTop
        (𝓝 (-σ * I * (4 * t) * ((∫ u : ℝ, (sLine t (x - u) : ℂ) * G (u + ((σ * t : ℝ) : ℂ) * I)) -
          ∫ u : ℝ, (sLine t (x - u) : ℂ) * G x))) := by
    intro σ hσ hi
    have hq : Integrable fun u : ℝ => quot t G x (u + ((σ * t : ℝ) : ℂ) * I) := by
      simp only [quot_edge ht x _ σ hσ, mul_sub]
      exact (hi.const_mul _).sub (i0.const_mul _)
    have hv : ∫ u : ℝ, quot t G x (u + ((σ * t : ℝ) : ℂ) * I) =
        -σ * I * (4 * t) * ((∫ u : ℝ, (sLine t (x - u) : ℂ) * G (u + ((σ * t : ℝ) : ℂ) * I)) -
          ∫ u : ℝ, (sLine t (x - u) : ℂ) * G x) := by
      simp only [quot_edge ht x _ σ hσ, mul_sub]
      rw [integral_sub (hi.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul]
    rw [← hv]
    exact intervalIntegral_tendsto_integral hq tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((((hedge (-1) (Or.inr rfl) (hm ▸ im)).sub
    (hedge 1 (Or.inl rfl) (hp ▸ ip))).add
    ((tendsto_side ht hb x 1 (Or.inl rfl)).const_smul I)).sub
    ((tendsto_side ht hb x (-1) (Or.inr rfl)).const_smul I))
  have hzero := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with R hR using (hrect R hR).symm))
  rw [hp, hm] at hzero
  have hs0 : ∫ u : ℝ, (sLine t (x - u) : ℂ) * G x = G x / 2 := by
    rw [integral_mul_const, integral_complex_ofReal, integral_sub_left_eq_self (sLine t) volume x,
      integral_sLine ht]
    push_cast; ring
  simp only [mul_add]
  rw [integral_add ip im]
  rw [hs0] at hzero
  have h4 : (4 * (t:ℂ)) * I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ht.ne')) I_ne_zero
  have : (4 * (t:ℂ)) * I * ((∫ u : ℝ, (sLine t (x - u) : ℂ) * G (u + t * I)) +
      (∫ u : ℝ, (sLine t (x - u) : ℂ) * G (u - t * I)) - G x) = 0 := by
    rw [← hzero]
    push_cast
    simp only [smul_zero, add_zero, sub_zero]
    ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h4)

end Shift

#print axioms integral_sLine
#print axioms sLine_shift
#print axioms strip_shift
end XXZ.AnnalsGibbs.TBA
end
