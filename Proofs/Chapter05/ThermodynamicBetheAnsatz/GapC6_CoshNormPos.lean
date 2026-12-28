import AnnalsGibbs.ClaudeTBAGapC5
import AnnalsGibbs.ClaudeTBAThmR

/-!
The potential at the closest edge (12_endpoints.tex:259-278).

`Ang.GP` is the function G of (5.26).  The logarithm in the integrand is bounded (`Ang.kG_bdd`), and ∂G = (μ_0 - μ_s)/2 with the
right side of (5.24) (`Ang.GP_x`, `Ang.GP_y`, `Ang.GP_grad`).  So 𝒫 of (5.21) is the gradient ∂ = ∂_x - i∂_y of ½(ℋ + I_s) - G
(`Ang.calP_grad`).

`Ang.edge_pot`: if (5.23) holds almost everywhere along a sequence of samples, then the limit potential satisfies (5.27) for both
signs at almost every point of the strip |y| < π/s, with one additive constant on the whole strip.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg
open scoped LogQuad

variable {α : ℝ} {J : ℕ}

/-! ### The function G -/

/-- The logarithm log|cosh(s(w̃-u)/2)/cosh(su/2)| of (5.26), w̃ = x + iy. -/
def kG (s x y u : ℝ) : ℝ := Real.log ‖Complex.cosh (s * (wL (x, y) - u) / 2) / Complex.cosh (s * u / 2)‖

/-- **(5.26).**  G(w̃) = ½ ∫ W(u) log|cosh(s(w̃-u)/2)/cosh(su/2)| du, w̃ = x + iy. -/
def GP (s : ℝ) (W : ℝ → ℝ) (x y : ℝ) : ℝ := 1/2 * ∫ u : ℝ, W u * kG s x y u

theorem cosh_le (a c : ℝ) : Real.cosh a ≤ Real.exp |a - c| * Real.cosh c := by
  have h1 : Real.exp a ≤ Real.exp |a - c| * Real.exp c := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [le_abs_self (a - c)])
  have h2 : Real.exp (-a) ≤ Real.exp |a - c| * Real.exp (-c) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [neg_abs_le (a - c)])
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith

theorem arg_eq (s x y u : ℝ) : (s:ℂ) * (wL (x, y) - u) / 2 = ((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I := by
  unfold wL; push_cast; ring

theorem strip_half {s y : ℝ} (hs : 0 < s) (hy : |y| < π * (1/s)) : |s * y / 2| < π / 2 := by
  rw [abs_div, abs_mul, abs_of_pos hs, abs_two]
  have h2 := mul_lt_mul_of_pos_left hy hs
  rw [show s * (π * (1/s)) = π by field_simp] at h2
  linarith

section Bounds
variable {s y : ℝ} (hb : |s * y / 2| < π / 2)
include hb

/-- cos(sy/2) cosh(s(x-u)/2) ≤ |cosh(s(w̃-u)/2)| ≤ cosh(s(x-u)/2). -/
theorem cosh_norm (x u : ℝ) : Real.cos (s*y/2) * Real.cosh (s*(x-u)/2) ≤ ‖Complex.cosh (s * (wL (x, y) - u) / 2)‖ ∧
    ‖Complex.cosh (s * (wL (x, y) - u) / 2)‖ ≤ Real.cosh (s*(x-u)/2) := by
  rw [arg_eq]
  set a := s*(x-u)/2
  set b := s*y/2
  have hc : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo (abs_lt.1 hb)
  have h1 := cosh_sq_norm a b
  rw [Complex.normSq_eq_norm_sq, Real.cosh_two_mul, Real.cos_two_mul] at h1
  have h3 := Real.cosh_sq a
  have h4 := Real.cos_sq_le_one b
  have h5 := sq_nonneg (Real.sinh a)
  have h6 := Real.cosh_pos a
  constructor
  · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [h1, mul_pow, h3]
    nlinarith
  · refine abs_le_of_sq_le_sq' ?_ h6.le |>.2
    rw [h1]
    nlinarith

theorem cosh_norm_pos (x u : ℝ) : 0 < ‖Complex.cosh (s * (wL (x, y) - u) / 2)‖ :=
  lt_of_lt_of_le (mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.1 hb)) (Real.cosh_pos _)) (cosh_norm hb x u).1

theorem kG_eq (x u : ℝ) : kG s x y u = Real.log ‖Complex.cosh (s * (wL (x, y) - u) / 2)‖ - Real.log (Real.cosh (s*u/2)) := by
  have h2 : ‖Complex.cosh ((s:ℂ) * u / 2)‖ = Real.cosh (s*u/2) := by
    rw [show (s:ℂ) * u / 2 = ((s*u/2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _)]
  unfold kG
  rw [norm_div, h2, Real.log_div (cosh_norm_pos hb x u).ne' (Real.cosh_pos _).ne']

/-- The denominator in (5.26) keeps the logarithm bounded in u. -/
theorem kG_bdd (x u : ℝ) : |kG s x y u| ≤ |s*x/2| - Real.log (Real.cos (s*y/2)) := by
  have hc : 0 < Real.cos (s*y/2) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hb)
  obtain ⟨h1, h2⟩ := cosh_norm hb x u
  have h3 := cosh_norm_pos hb x u
  have p1 := Real.cosh_pos (s*(x-u)/2)
  have p2 := Real.cosh_pos (s*u/2)
  have h4 := cosh_le (s*(x-u)/2) (-(s*u/2))
  have h5 := cosh_le (-(s*u/2)) (s*(x-u)/2)
  rw [Real.cosh_neg, show s*(x-u)/2 - -(s*u/2) = s*x/2 by ring] at h4
  rw [Real.cosh_neg, show -(s*u/2) - s*(x-u)/2 = -(s*x/2) by ring, abs_neg] at h5
  have l1 := Real.log_le_log h3 (h2.trans h4)
  rw [Real.log_mul (Real.exp_pos _).ne' p2.ne', Real.log_exp] at l1
  have l2 := Real.log_le_log (mul_pos hc p1) h1
  rw [Real.log_mul hc.ne' p1.ne'] at l2
  have l3 := Real.log_le_log p2 h5
  rw [Real.log_mul (Real.exp_pos _).ne' p1.ne', Real.log_exp] at l3
  have l4 := Real.log_nonpos hc.le (Real.cos_le_one _)
  rw [kG_eq hb, abs_le]
  constructor <;> linarith

theorem kG_cont (x : ℝ) : Continuous (kG s x y) := by
  have h1 : Continuous fun u : ℝ => ‖Complex.cosh (s * (wL (x, y) - u) / 2)‖ := by fun_prop
  have h2 : Continuous fun u : ℝ => Real.cosh (s*u/2) := by fun_prop
  refine ((h1.log fun u => (cosh_norm_pos hb x u).ne').sub (h2.log fun u => (Real.cosh_pos _).ne')).congr fun u => ?_
  exact (kG_eq hb x u).symm

/-- The integral in (5.26) converges absolutely. -/
theorem kG_int {W : ℝ → ℝ} (hW : Integrable W) (x : ℝ) : Integrable fun u => W u * kG s x y u :=
  hW.mul_bdd (c := |s*x/2| - Real.log (Real.cos (s*y/2))) (kG_cont hb x).aestronglyMeasurable (ae_of_all _ fun u => kG_bdd hb x u)

theorem kG_x (x u : ℝ) : HasDerivAt (fun x => kG s x y u) (s/2 * (Complex.tanh (s * (wL (x, y) - u) / 2)).re) x := by
  have h1 : HasDerivAt (fun x : ℝ => (s:ℂ) * (wL (x, y) - u) / 2) (s/2) x := by
    have h2 : HasDerivAt (fun x : ℝ => (x:ℂ) + (y:ℂ) * Complex.I) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y:ℂ) * Complex.I)
    have h3 := ((h2.sub_const (u:ℂ)).const_mul (s:ℂ)).div_const 2
    rwa [mul_one] at h3
  have h2 : HasDerivAt (fun x : ℝ => Complex.cosh (s * (wL (x, y) - u) / 2)) (Complex.sinh (s * (wL (x, y) - u) / 2) * (s/2)) x :=
    HasDerivAt.comp (h₂ := Complex.cosh) (h := fun x : ℝ => (s:ℂ) * (wL (x, y) - u) / 2) x (Complex.hasDerivAt_cosh _) h1
  have h3 := h2.norm_sq.log (pow_ne_zero 2 (cosh_norm_pos hb x u).ne')
  have h4 := (h3.div_const 2).sub_const (Real.log (Real.cosh (s*u/2)))
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)
  · rw [Complex.inner, Complex.tanh_eq_sinh_div_cosh, Complex.div_re, Complex.normSq_eq_norm_sq,
      show (s:ℂ)/2 = ((s/2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_mul_ofReal,
      Complex.im_mul_ofReal]
    have := (cosh_norm_pos hb x u).ne'
    field_simp
    ring
  · beta_reduce
    rw [kG_eq hb, Real.log_pow]; push_cast; ring

end Bounds

theorem kG_y {s y : ℝ} (hs : 0 < s) (hy : |y| < π * (1/s)) (x u : ℝ) :
    HasDerivAt (fun y => kG s x y u) (-(s/2 * (Complex.tanh (s * (wL (x, y) - u) / 2)).im)) y := by
  have hb := strip_half hs hy
  have h1 : HasDerivAt (fun y : ℝ => (s:ℂ) * (wL (x, y) - u) / 2) (s/2 * Complex.I) y := by
    have h2 : HasDerivAt (fun y : ℝ => (x:ℂ) + (y:ℂ) * Complex.I) Complex.I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x:ℂ)
    refine (((h2.sub_const (u:ℂ)).const_mul (s:ℂ)).div_const 2).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun y : ℝ => Complex.cosh (s * (wL (x, y) - u) / 2))
      (Complex.sinh (s * (wL (x, y) - u) / 2) * (s/2 * Complex.I)) y :=
    HasDerivAt.comp (h₂ := Complex.cosh) (h := fun y : ℝ => (s:ℂ) * (wL (x, y) - u) / 2) y (Complex.hasDerivAt_cosh _) h1
  have h3 := h2.norm_sq.log (pow_ne_zero 2 (cosh_norm_pos hb x u).ne')
  have h4 := (h3.div_const 2).sub_const (Real.log (Real.cosh (s*u/2)))
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Complex.inner, Complex.tanh_eq_sinh_div_cosh, Complex.div_im, Complex.normSq_eq_norm_sq,
      show (s:ℂ)/2 * Complex.I = ((s/2 : ℝ) : ℂ) * Complex.I by push_cast; rfl]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    have := (cosh_norm_pos hb x u).ne'
    field_simp
    ring
  · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with y' hy'
    rw [kG_eq (strip_half hs hy'), Real.log_pow]; push_cast; ring

section Deriv
variable {s y : ℝ} (hs : 0 < s) (hy : |y| < π * (1/s)) {W : ℝ → ℝ} (hW : Integrable W)
include hs hy hW

theorem tanh_int' (x : ℝ) : Integrable fun u : ℝ => (W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2) := by
  simp only [arg_eq]
  exact tanh_int (strip_half hs hy) hW

/-- ∂_x G = Re (μ_0 - μ_s)/2. -/
theorem GP_x (x : ℝ) : HasDerivAt (fun x => GP s W x y)
    (s/4 * (∫ u : ℝ, (W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2)).re) x := by
  have hb := strip_half hs hy
  have hc : 0 < Real.cos (s*y/2) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hb)
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x u => W u * kG s x y u)
    (F' := fun x u => W u * (s/2 * (Complex.tanh (s * (wL (x, y) - u) / 2)).re)) (x₀ := x) (s := univ)
    (bound := fun u => |W u| * (s/2 * (1 / Real.cos (s*y/2)))) (μ := volume) univ_mem
    (Eventually.of_forall fun x => (kG_int hb hW x).aestronglyMeasurable) (kG_int hb hW x) ?_ ?_ (hW.abs.mul_const _)
    (ae_of_all _ fun u x _ => (kG_x hb x u).const_mul (W u))).2
  · refine (h1.const_mul (1/2 : ℝ)).congr_deriv ?_
    have h2 := Complex.reCLM.integral_comp_comm (tanh_int' hs hy hW x)
    rw [← Complex.reCLM_apply, ← h2, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    beta_reduce
    rw [Complex.reCLM_apply, Complex.re_ofReal_mul]
    ring
  · have h2 := (Complex.reCLM.integrable_comp (tanh_int' hs hy hW x)).const_mul (s/2)
    refine h2.aestronglyMeasurable.congr (ae_of_all _ fun u => ?_)
    beta_reduce
    rw [Complex.reCLM_apply, Complex.re_ofReal_mul]
    ring
  · refine ae_of_all _ fun u x _ => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hs)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (half_pos hs).le) (abs_nonneg _)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [arg_eq]
    exact tanh_bdd hb _

/-- ∂_y G = -Im (μ_0 - μ_s)/2. -/
theorem GP_y (x : ℝ) : HasDerivAt (fun y => GP s W x y)
    (-(s/4 * (∫ u : ℝ, (W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2)).im)) y := by
  have hb := strip_half hs hy
  obtain ⟨y₁, h3, h4⟩ := exists_between hy
  have hy1 : |s * y₁ / 2| < π / 2 := strip_half hs (by rwa [abs_of_pos ((abs_nonneg y).trans_lt h3)])
  have hy1' : 0 ≤ s * y₁ / 2 := by have := (abs_nonneg y).trans_lt h3; positivity
  have hc : 0 < Real.cos (s*y₁/2) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hy1)
  have hO : {y' : ℝ | |y'| < y₁} ∈ 𝓝 y := (isOpen_lt continuous_abs continuous_const).mem_nhds h3
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y u => W u * kG s x y u)
    (F' := fun y u => W u * (-(s/2 * (Complex.tanh (s * (wL (x, y) - u) / 2)).im))) (x₀ := y) (s := {y' : ℝ | |y'| < y₁})
    (bound := fun u => |W u| * (s/2 * (1 / Real.cos (s*y₁/2)))) (μ := volume) hO
    (Eventually.mono hO fun y' (hy' : |y'| < y₁) => (kG_int (strip_half hs (hy'.trans h4)) hW x).aestronglyMeasurable)
    (kG_int hb hW x) ?_ ?_ (hW.abs.mul_const _)
    (ae_of_all _ fun u y' (hy' : |y'| < y₁) => (kG_y hs (hy'.trans h4) x u).const_mul (W u))).2
  · refine (h1.const_mul (1/2 : ℝ)).congr_deriv ?_
    have h2 := Complex.imCLM.integral_comp_comm (tanh_int' hs hy hW x)
    rw [← Complex.imCLM_apply, ← h2, ← neg_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    beta_reduce
    rw [Complex.imCLM_apply, Complex.im_ofReal_mul]
    ring
  · have h2 := (Complex.imCLM.integrable_comp (tanh_int' hs hy hW x)).const_mul (-(s/2))
    refine h2.aestronglyMeasurable.congr (ae_of_all _ fun u => ?_)
    beta_reduce
    rw [Complex.imCLM_apply, Complex.im_ofReal_mul]
    ring
  · refine ae_of_all _ fun u y' (hy' : |y'| < y₁) => ?_
    have h5 : |s * y' / 2| ≤ s * y₁ / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hs, abs_two]
      have := mul_le_mul_of_nonneg_left hy'.le hs.le
      linarith
    have hb' : |s * y' / 2| < π / 2 := strip_half hs (hy'.trans h4)
    have h6 : Real.cos (s*y₁/2) ≤ Real.cos (s*y'/2) := by
      rw [← Real.cos_abs (s*y'/2)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by have := abs_lt.1 hy1; linarith [Real.pi_pos]) h5
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (half_pos hs)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (half_pos hs).le) (abs_nonneg _)
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [arg_eq]
    exact (tanh_bdd hb' _).trans (one_div_le_one_div_of_le hc h6)

/-- **∂G = (μ_0 - μ_s)/2** with ∂ = ∂_x - i∂_y and μ_0 - μ_s = (s/2) ∫ W(u) tanh(s(w̃-u)/2) du as in (5.24). -/
theorem GP_grad (x : ℝ) : ((deriv (fun x => GP s W x y) x : ℝ) : ℂ) - Complex.I * ((deriv (GP s W x) y : ℝ) : ℂ) =
    1/2 * (((s/2 : ℝ) : ℂ) * ∫ u : ℝ, (W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2)) := by
  have h1 := (GP_y hs hy hW x).deriv
  rw [(GP_x hs hy hW x).deriv, show deriv (GP s W x) y = _ from h1]
  set T := ∫ u : ℝ, (W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2)
  conv_rhs => rw [← Complex.re_add_im T]
  push_cast
  ring

end Deriv

/-! ### 𝒫 is a gradient -/

/-- ½(ℋ(w) + I(x,y)) - G(w̃) with ℋ(w) = log|sinh(w/2)|, w = x + i(π+y): the right side of (5.27) with the upper sign. -/
def RP (s : ℝ) (I : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (x y : ℝ) : ℝ :=
  1/2 * (Real.log ‖Complex.sinh (wL (x, π + y) / 2)‖ + I x y) - GP s W x y

/-- **𝒫 = ∂(½(ℋ + I_s) - G)**, ∂ = ∂_x - i∂_y, for 𝒫 = (U + μ_s - μ_0)/2 of (5.21) with U = ∂(ℋ + I_s) and (5.24), at every
point of the strip |y| < π/s.  Here W is integrable, and I_s is differentiable at the point. -/
theorem calP_grad {s y : ℝ} (hs : 1 ≤ s) (hy : |y| < π * (1/s)) {W : ℝ → ℝ} (hW : Integrable W) {I : ℝ → ℝ → ℝ} {x : ℝ}
    (hx : DifferentiableAt ℝ (fun x => I x y) x) (hy' : DifferentiableAt ℝ (I x) y) :
    HasDerivAt (fun x => RP s I W x y) (calP s I W x y).re x ∧ HasDerivAt (RP s I W x) (-(calP s I W x y).im) y := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hπ := Real.pi_pos
  have hyπ : |y| < π := hy.trans_le (by rw [mul_one_div]; exact div_le_self hπ.le hs)
  have h0 : 0 < Real.cosh x + Real.cos y := by
    have h1 : Real.cos π < Real.cos |y| := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg y) le_rfl hyπ
    rw [Real.cos_pi, Real.cos_abs] at h1
    linarith [Real.one_le_cosh x]
  have e1 : ∀ x y : ℝ, Real.log ‖Complex.sinh (wL (x, π + y) / 2)‖ = Th x y := fun x y => log_sinh_Th x y
  have d1 : DifferentiableAt ℝ (fun x' => Real.log ‖Complex.sinh (wL (x', π + y) / 2)‖ + I x' y) x := by
    simp only [e1]
    refine DifferentiableAt.fun_add ?_ hx
    unfold Th
    exact (((Real.differentiable_cosh x).add_const _ |>.div_const 2).log (by positivity)).div_const 2
  have d2 : DifferentiableAt ℝ (fun y' => Real.log ‖Complex.sinh (wL (x, π + y') / 2)‖ + I x y') y := by
    simp only [e1]
    exact (Th_deriv h0).differentiableAt.fun_add hy'
  have g1 := (d1.hasDerivAt.const_mul (1/2 : ℝ)).fun_sub (GP_x hs0 hy hW x)
  have g2 := (d2.hasDerivAt.const_mul (1/2 : ℝ)).fun_sub (GP_y hs0 hy hW x)
  have c1 : (calP s I W x y).re = 1/2 * deriv (fun x' => Real.log ‖Complex.sinh (wL (x', π + y) / 2)‖ + I x' y) x -
      s/4 * (∫ u : ℝ, (W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2)).re := by
    unfold calP
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.sub_re, Complex.sub_re,
      Complex.ofReal_re, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have c2 : (calP s I W x y).im = -(1/2 * deriv (fun y' => Real.log ‖Complex.sinh (wL (x, π + y') / 2)‖ + I x y') y) -
      s/4 * (∫ u : ℝ, (W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2)).im := by
    unfold calP
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul, Complex.sub_im, Complex.sub_im,
      Complex.ofReal_im, Complex.im_ofReal_mul, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine ⟨g1.congr_deriv c1.symm, g2.congr_deriv ?_⟩
  rw [c2]; ring

/-! ### The potential in the strip -/

/-- If ∂V(w - η₀) = 𝒫(w) almost everywhere in the strip |y| < π/s, then V(w - η₀) = ½(ℋ(w) + I_s(x,y)) - G(w̃) + c almost
everywhere there, with one constant.  Here W is integrable, and I_s is differentiable in the strip. -/
theorem pot_strip {s : ℝ} (hs : 1 ≤ s) {W : ℝ → ℝ} (hW : Integrable W) {I : ℝ → ℝ → ℝ}
    (hx : ∀ x y : ℝ, |y| < π * (1/s) → DifferentiableAt ℝ (fun x => I x y) x)
    (hy : ∀ x y : ℝ, |y| < π * (1/s) → DifferentiableAt ℝ (I x) y) {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hg : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (1/s) → gC₁ μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = -(calP s I W p.1 p.2).im ∧
      gC₂ μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = (calP s I W p.1 p.2).re) :
    ∃ c : ℝ, ∀ᵐ p : ℝ × ℝ, |p.2| < π * (1/s) → VP μ (p.2 - π*α) p.1 = RP s I W p.1 p.2 + c := by
  set c₀ := π - π*α with hc₀
  have hsw : QuasiMeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving
  have hD : ({θ : ℝ | |θ - c₀| < π * (1/s)} : Set ℝ).OrdConnected := by
    have : {θ : ℝ | |θ - c₀| < π * (1/s)} = Ioo (c₀ - π * (1/s)) (c₀ + π * (1/s)) := by
      ext θ; simp only [mem_ofPred_eq, abs_lt, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this]; exact ordConnected_Ioo
  obtain ⟨c, hc⟩ := VC_of_grad μ hD (R := fun θ x => RP s I W x (θ - c₀)) (R₁ := fun θ x => -(calP s I W x (θ - c₀)).im)
    (R₂ := fun θ x => (calP s I W x (θ - c₀)).re)
    (fun θ hθ x => ((calP_grad hs hθ hW (hx x _ hθ) (hy x _ hθ)).2).comp_sub_const θ c₀)
    (fun θ hθ x => (calP_grad hs hθ hW (hx x _ hθ) (hy x _ hθ)).1)
    (by
      filter_upwards [hsw.ae (ae_sh (-c₀) hg)] with q hq hθ
      change |q.1 - c₀| < _ at hθ
      have h1 := hq (by simpa [sub_eq_add_neg] using hθ)
      have e : π + (q.1 + -c₀ - π*α) = q.1 := by rw [hc₀]; ring
      change gC₁ μ ((π + (q.1 + -c₀ - π*α) : ℝ) : Circ) q.2 = -(calP s I W q.2 (q.1 + -c₀)).im ∧
        gC₂ μ ((π + (q.1 + -c₀ - π*α) : ℝ) : Circ) q.2 = (calP s I W q.2 (q.1 + -c₀)).re at h1
      rwa [e, ← sub_eq_add_neg] at h1)
  refine ⟨c, ?_⟩
  filter_upwards [ae_sh c₀ (hsw.ae hc)] with p hp h1
  have h2 := hp (by change |p.2 + c₀ - c₀| < _; rwa [add_sub_cancel_right])
  change VC μ ((p.2 + c₀ : ℝ) : Circ) p.1 = RP s I W p.1 (p.2 + c₀ - c₀) + c at h2
  rw [add_sub_cancel_right] at h2
  unfold VP
  rw [← h2, show π + (p.2 - π*α) = p.2 + c₀ by rw [hc₀]; ring]

/-- (5.23) almost everywhere gives both components of the gradient of the limit potential near the phase π - a. -/
theorem grad_shift {N n : ℕ → ℕ} (r : ∀ k, Fin (n k) → ℂ ⊕ Bool) {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (rootM (N k) (cylP ∘ r k))) atTop (𝓝 (sph m₀))) {t : ℝ} {Pc : ℝ → ℝ → ℂ}
    (hF : ∀ᵐ p : ℝ × ℝ, |p.2| < t → p.1 ≠ 0 →
      Tendsto (fun k => (((N k : ℕ) : ℝ) : ℂ)⁻¹ * logDeriv (Qplane (r k)) (wL (p.1, π + p.2) - ((π*α : ℝ) : ℂ) * Complex.I)) atTop
        (𝓝 (Pc p.1 p.2))) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < t → gC₁ m₀ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = -(Pc p.1 p.2).im ∧
      gC₂ m₀ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = (Pc p.1 p.2).re := by
  have h9 := ae_sh (-(π - π*α)) hF
  have h10 := grad_of_lim (N := N) r h
    (D := {p | |p.2 + -(π - π*α)| < t ∧ p.1 ≠ 0}) (F := fun p => Pc p.1 (p.2 + -(π - π*α))) (h9.mono fun p hp hp2 => by
      refine (hp hp2.1 hp2.2).congr fun k => ?_
      have h12 : wL (p.1, π + (p.2 + -(π - π*α))) - ((π*α : ℝ) : ℂ) * Complex.I = wL p := by unfold wL; push_cast; ring
      rw [h12, Complex.ofReal_natCast])
  filter_upwards [ae_sh (π - π*α) h10, ae_fst_ne] with p hp hx hy
  have e0 : p.2 + (π - π*α) + -(π - π*α) = p.2 := by ring
  have h12 := hp ⟨by rwa [e0], hx⟩
  beta_reduce at h12
  rw [e0] at h12
  rw [show π + (p.2 - π*α) = p.2 + (π - π*α) by ring]
  exact h12

/-! ### The formula (5.27) -/

theorem kG_even (s x y u : ℝ) : kG s x (-y) u = kG s x y u := by
  unfold kG
  have e : (s:ℂ) * (wL (x, -y) - u) / 2 = starRingEnd ℂ (s * (wL (x, y) - u) / 2) := by
    unfold wL
    simp [Complex.conj_ofReal, map_ofNat]
  rw [norm_div, norm_div, e, Complex.cosh_conj, RCLike.norm_conj]

theorem GP_even (s : ℝ) (W : ℝ → ℝ) (x y : ℝ) : GP s W x (-y) = GP s W x y := by unfold GP; simp only [kG_even]

theorem VP_neg {μ : Measure Cyl} (hμ : μ.map reflCyl = μ) (s x : ℝ) : VP μ (-s) x = VP μ s x := by
  have h1 : ((π + -s : ℝ) : Circ) = -((π + s : ℝ) : Circ) := by
    rw [← AddCircle.coe_neg, ← sub_eq_zero, ← AddCircle.coe_sub]
    exact (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨1, by rw [one_zsmul]; ring⟩
  unfold VP
  rw [h1, VC_refl hμ]

theorem diff_lines {F : ℂ → ℝ} {x y : ℝ} (h0 : DifferentiableAt ℝ F ((x:ℂ) + (y:ℂ) * Complex.I)) :
    DifferentiableAt ℝ (fun x : ℝ => F ((x:ℂ) + (y:ℂ) * Complex.I)) x ∧
      DifferentiableAt ℝ (fun y : ℝ => F ((x:ℂ) + (y:ℂ) * Complex.I)) y := by
  have h1 : HasDerivAt (fun x : ℝ => (x:ℂ) + (y:ℂ) * Complex.I) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y:ℂ) * Complex.I)
  have h2 : HasDerivAt (fun y : ℝ => (x:ℂ) + (y:ℂ) * Complex.I) Complex.I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x:ℂ)
  constructor
  · exact DifferentiableAt.fun_comp' (g := F) (f := fun x : ℝ => (x:ℂ) + (y:ℂ) * Complex.I) x h0 h1.differentiableAt
  · exact DifferentiableAt.fun_comp' (g := F) (f := fun y : ℝ => (x:ℂ) + (y:ℂ) * Complex.I) y h0 h2.differentiableAt

/-- A function that is harmonic in a strip is differentiable in each of its variables. -/
theorem harm_diff {I : ℝ → ℝ → ℝ} {c : ℝ}
    (hI : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I w.re w.im) {w | |w.im| < c}) {x y : ℝ} (hy : |y| < c) :
    DifferentiableAt ℝ (fun x => I x y) x ∧ DifferentiableAt ℝ (I x) y := by
  have h1 : InnerProductSpace.HarmonicAt (fun w : ℂ => I w.re w.im) ((x:ℂ) + (y:ℂ) * Complex.I) := hI _ (by simpa using hy)
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ => I w.re w.im) ((x:ℂ) + (y:ℂ) * Complex.I) := h1.1
  have h3 := diff_lines (h2.differentiableAt (by norm_num))
  have e : ∀ a b : ℝ, I ((a:ℂ) + (b:ℂ) * Complex.I).re ((a:ℂ) + (b:ℂ) * Complex.I).im = I a b := fun a b => by
    rw [show ((a:ℂ) + (b:ℂ) * Complex.I).re = a by simp, show ((a:ℂ) + (b:ℂ) * Complex.I).im = b by simp]
  simp only [e] at h3
  exact h3

/-- (5.27) for both signs from ∂V(w - η₀) = 𝒫(w), when V(x+iu) = V(x-iu) and I_s is odd in y. -/
theorem pot_both {s : ℝ} (hs : 1 ≤ s) {W : ℝ → ℝ} (hW : Integrable W) {I : ℝ → ℝ → ℝ}
    (hI : ∀ x y : ℝ, |y| < π * (1/s) → DifferentiableAt ℝ (fun x => I x y) x ∧ DifferentiableAt ℝ (I x) y)
    (hodd : ∀ x y : ℝ, |y| < π * (1/s) → I x (-y) = -I x y) {μ : Measure Cyl} [IsFiniteMeasure μ] (hμ : μ.map reflCyl = μ)
    (hg : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (1/s) → gC₁ μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = -(calP s I W p.1 p.2).im ∧
      gC₂ μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = (calP s I W p.1 p.2).re) :
    ∃ c : ℝ, ∀ᵐ p : ℝ × ℝ, |p.2| < π * (1/s) →
      VP μ (p.2 - π*α) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ + I p.1 p.2) - GP s W p.1 p.2 + c ∧
      VP μ (p.2 + π*α) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ - I p.1 p.2) - GP s W p.1 p.2 + c := by
  obtain ⟨c, hc⟩ := pot_strip hs hW (fun x y h => (hI x y h).1) (fun x y h => (hI x y h).2) hg
  refine ⟨c, ?_⟩
  have hneg : ∀ᵐ p : ℝ × ℝ, |(-p.2)| < π * (1/s) → VP μ (-p.2 - π*α) p.1 = RP s I W p.1 (-p.2) + c := by
    have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
    rw [Measure.volume_eq_prod] at hc ⊢
    exact h2.quasiMeasurePreserving.ae hc
  filter_upwards [hc, hneg] with p h1 h2 h3
  refine ⟨h1 h3, ?_⟩
  have h4 := h2 (by rwa [abs_neg])
  rw [show -p.2 - π*α = -(p.2 + π*α) by ring, VP_neg hμ] at h4
  have e1 : ∀ y : ℝ, Real.log ‖Complex.sinh (wL (p.1, π + y) / 2)‖ = Th p.1 y := fun y => log_sinh_Th p.1 y
  rw [h4]
  unfold RP
  rw [GP_even, hodd _ _ h3, e1, e1, Th_even]
  ring

/-- **(5.27).**  Let α = p/s, 0 < α ≤ 1/2, with a table of J rows, s = u_J + v_J, let (T,ρ_±) be the solution of (4.22) at (b,z),
let I_{D_j} be the functions of (3.16), (4.28), and G the function (5.26) with W = T_J - ρ_+ - ρ_-.  Let root measures
N⁻¹ Σ_i δ_{w_i} on the cylinder with its two ends converge weakly to a measure m₀ that is invariant under conjugation, and let
(5.23) hold along the sequence at almost every point of the strip.  Then there is a constant c with

V(w ∓ η₀) = ½(ℋ(w) ± I_s(x,y)) - G(w̃) + c,  w = x + i(π+y), w̃ = x + iy, η₀ = iπα,

for both signs at almost every point with |y| < π/s.  The constant is the same on the two sides of x = 0. -/
theorem edge_pot (hJ : Complete α J) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0)
    {N n : ℕ → ℕ} (r : ∀ k, Fin (n k) → ℂ ⊕ Bool) {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (rootM (N k) (cylP ∘ r k))) atTop (𝓝 (sph m₀))) (hm : m₀.map reflCyl = m₀)
    (h523 : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → p.1 ≠ 0 →
      Tendsto (fun k => (((N k : ℕ) : ℝ) : ℂ)⁻¹ * logDeriv (Qplane (r k)) (wL (p.1, π + p.2) - ((π*α : ℝ) : ℂ) * Complex.I)) atTop
        (𝓝 (calP ((row α J).u + (row α J).v : ℕ) (I J) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1 p.2))) :
    ∃ c : ℝ, ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      VP m₀ (p.2 - π*α) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ + I J p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1 p.2 + c ∧
      VP m₀ (p.2 + π*α) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ - I J p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1 p.2 + c := by
  have hL := hJ.isLen
  have hJ1 := hJ.one_le
  have C := eqComp hL b z
  have hs1 : (1:ℝ) ≤ (((row α J).u + (row α J).v : ℕ) : ℝ) := by
    have := (hJ.inv J le_rfl).v_pos
    exact_mod_cast (by omega : 1 ≤ (row α J).u + (row α J).v)
  have hW : Integrable fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x :=
    ((C.int_T J hJ1 le_rfl).sub (C.int_ρ J hJ1 le_rfl)).sub (C.int_τ J rfl)
  have hdif : ∀ x y : ℝ, |y| < π * (row α J).c → DifferentiableAt ℝ (fun x => I J x y) x ∧ DifferentiableAt ℝ (I J x) y :=
    fun x y hy => harm_diff (hI J hJ1 le_rfl) hy
  have hodd : ∀ x y : ℝ, |y| < π * (row α J).c → I J x (-y) = -I J x y := fun x y hy => by
    have hp := eq_prim hL b z hI hI0 hId
    rw [prim_unique hp (eq_prim_J hL b z) hJ1 le_rfl x hy, prim_unique hp (eq_prim_J hL b z) hJ1 le_rfl x (by rwa [abs_neg])]
    exact Jf_odd _ x y
  have hg := grad_shift r h h523
  rw [hJ.rational.1] at hdif hodd hg ⊢
  exact pot_both hs1 hW hdif hodd hm hg

#print axioms GP_grad
#print axioms calP_grad
#print axioms edge_pot

end XXZ.AnnalsGibbs.TBA.Ang
end
