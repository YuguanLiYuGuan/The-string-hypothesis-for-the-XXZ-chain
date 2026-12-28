import AnnalsGibbs.ClaudeTBAGapC7
import AnnalsGibbs.ClaudeTBAGapD8
import AnnalsGibbs.ClaudeTBAOdd
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
The function G of (5.26) across its zero line, and (5.30) for the potentials (13_matching.tex:57-67).

The hyperbolic cosine in (5.26) only changes sign under w̃ → w̃ + 2πi/s, so G has the period 2πi/s, and it is even in y.  Across
the line y = π/s the function G is continuous, and its one-sided normal derivatives are ∓½πW(x) (`GP_edge`).  Thus the normal
derivative of -G has the jump -πW(x); this is the term -πW(x)dx in the Laplacian of -G (l. 61-62), which is stated here as a jump
and not as a distribution.  With `terminal_normal` this determines the jumps of the normal derivatives of the two complete
potentials at the exit height: divided by 2π they are T - H/2 - W/2 = ρ₊ and H/2 - W/2 = ρ₋ (`terminal_jump`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg
open scoped LogQuad

variable {α : ℝ} {J : ℕ}

/-! ### Periodicity -/

/-- The hyperbolic cosine in (5.26) only changes sign under w̃ → w̃ + 2πi/s. -/
theorem kG_period {s : ℝ} (hs : s ≠ 0) (x y u : ℝ) : kG s x (y + 2 * (π * (1/s))) u = kG s x y u := by
  unfold kG
  rw [arg_eq, arg_eq, show s * (y + 2 * (π * (1/s))) / 2 = s * y / 2 + π by field_simp]
  have h1 : Complex.cosh (((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 + π : ℝ) : ℂ) * Complex.I) =
      -Complex.cosh (((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I) := by
    rw [show (((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 + π : ℝ) : ℂ) * Complex.I) =
      (((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I) + (π : ℂ) * Complex.I by push_cast; ring,
      Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]
    ring
  rw [h1, neg_div, norm_neg]

/-- G(w̃ + 2πi/s) = G(w̃). -/
theorem GP_period {s : ℝ} (hs : s ≠ 0) (W : ℝ → ℝ) (x y : ℝ) : GP s W x (y + 2 * (π * (1/s))) = GP s W x y := by
  unfold GP; simp only [kG_period hs]

/-- G is symmetric about the line y = π/s. -/
theorem GP_refl {s : ℝ} (hs : s ≠ 0) (W : ℝ → ℝ) (x t : ℝ) : GP s W x (π * (1/s) + t) = GP s W x (π * (1/s) - t) := by
  rw [← GP_even, ← GP_period hs]
  congr 1; ring

/-! ### Continuity across the zero line -/

theorem sinh_low {t : ℝ} (ht : 0 ≤ t) : min t 1 / 2 * Real.cosh t ≤ Real.sinh t := by
  rcases le_total t 1 with h | h
  · rw [min_eq_left h]
    have h1 : Real.cosh t ≤ 2 := by
      have h3 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 h
      have h4 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h5 := Real.exp_one_lt_d9
      rw [Real.cosh_eq]; linarith
    have h2 := Real.self_le_sinh_iff.2 ht
    nlinarith
  · rw [min_eq_right h, Real.cosh_eq, Real.sinh_eq]
    have h1 : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 := Real.exp_pos (-t)
    nlinarith

/-- |sinh a| ≤ |cosh(a + ib)| ≤ cosh a. -/
theorem cosh_between (a b : ℝ) : |Real.sinh a| ≤ ‖Complex.cosh ((a:ℂ) + b * Complex.I)‖ ∧
    ‖Complex.cosh ((a:ℂ) + b * Complex.I)‖ ≤ Real.cosh a := by
  have h1 := cosh_sq_norm a b
  rw [Complex.normSq_eq_norm_sq, Real.cosh_two_mul] at h1
  have h2 := Real.neg_one_le_cos (2*b)
  have h3 := Real.cos_le_one (2*b)
  have h4 := Real.cosh_sq a
  constructor
  · refine abs_le_of_sq_le_sq (h := ?_) (norm_nonneg _)
    rw [h1]; linarith
  · refine le_of_sq_le_sq ?_ (Real.cosh_pos a).le
    rw [h1]; linarith

/-- |log|cosh(s(w̃-u)/2)/cosh(su/2)|| ≤ |sx/2| + log 2 - log min(|s(x-u)/2|,1), for every y. -/
theorem kG_dom (s x y u : ℝ) (hu : s*(x-u)/2 ≠ 0) :
    |kG s x y u| ≤ |s*x/2| + Real.log 2 + -Real.log (min |s*(x-u)/2| 1) := by
  set a := s*(x-u)/2 with ha
  obtain ⟨h1, h2⟩ := cosh_between a (s*y/2)
  have h0 : 0 < |a| := abs_pos.2 hu
  have hm : 0 < min |a| 1 := lt_min h0 one_pos
  have hs : min |a| 1 / 2 * Real.cosh a ≤ |Real.sinh a| := by
    have := sinh_low (abs_nonneg a)
    rwa [Real.cosh_abs, ← Real.abs_sinh] at this
  have p1 := Real.cosh_pos a
  have p2 := Real.cosh_pos (s*u/2)
  have h3 := (by positivity : 0 < min |a| 1 / 2 * Real.cosh a)
  have h4 := cosh_le a (-(s*u/2))
  have h5 := cosh_le (-(s*u/2)) a
  rw [Real.cosh_neg, show a - -(s*u/2) = s*x/2 by rw [ha]; ring] at h4
  rw [Real.cosh_neg, show -(s*u/2) - a = -(s*x/2) by rw [ha]; ring, abs_neg] at h5
  have hn : 0 < ‖Complex.cosh ((a:ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I)‖ := h3.trans_le (hs.trans h1)
  have e1 : kG s x y u = Real.log ‖Complex.cosh ((a:ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I)‖ - Real.log (Real.cosh (s*u/2)) := by
    have e2 : ‖Complex.cosh ((s:ℂ) * u / 2)‖ = Real.cosh (s*u/2) := by
      rw [show (s:ℂ) * u / 2 = ((s*u/2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos p2]
    unfold kG
    rw [arg_eq, norm_div, e2, Real.log_div hn.ne' p2.ne']
  have l1 := Real.log_le_log hn (h2.trans h4)
  rw [Real.log_mul (Real.exp_pos _).ne' p2.ne', Real.log_exp] at l1
  have l2 := Real.log_le_log h3 (hs.trans h1)
  rw [Real.log_mul (by positivity) p1.ne', Real.log_div hm.ne' two_ne_zero] at l2
  have l3 := Real.log_le_log p2 h5
  rw [Real.log_mul (Real.exp_pos _).ne' p1.ne', Real.log_exp] at l3
  have l4 : Real.log (min |a| 1) ≤ 0 := Real.log_nonpos hm.le (min_le_right _ _)
  have l5 := Real.log_nonneg (one_le_two (α := ℝ))
  rw [e1, abs_le]
  constructor <;> linarith

theorem log_min_int : Integrable fun v : ℝ => -Real.log (min |v| 1) := by
  have h1 : IntegrableOn (fun v : ℝ => -Real.log v) (Ioc (-1) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 intervalIntegral.intervalIntegrable_log').neg
  refine (h1.integrable_indicator measurableSet_Ioc).congr (Eventually.of_forall fun v => ?_)
  beta_reduce
  by_cases hv : v ∈ Ioc (-1:ℝ) 1
  · rw [indicator_of_mem hv, min_eq_left (abs_le.2 ⟨hv.1.le, hv.2⟩), Real.log_abs]
  · rw [indicator_of_notMem hv, min_eq_right, Real.log_one, neg_zero]
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hv
    rcases hv with h | h
    · exact (by linarith : (1:ℝ) ≤ -v).trans (neg_le_abs v)
    · exact h.le.trans (le_abs_self v)

theorem kG_meas (s x y : ℝ) : Measurable (kG s x y) := by
  have h1 : Measurable fun u : ℝ => Complex.cosh (s * (wL (x, y) - u) / 2) := by
    refine Continuous.measurable ?_
    fun_prop
  have h2 : Measurable fun u : ℝ => Complex.cosh ((s:ℂ) * u / 2) := by
    refine Continuous.measurable ?_
    fun_prop
  exact Real.measurable_log.comp (h1.div h2).norm

theorem kG_cont_y (s x u : ℝ) (hu : s*(x-u)/2 ≠ 0) : Continuous fun y => kG s x y u := by
  have h1 : Continuous fun y : ℝ => ‖Complex.cosh (s * (wL (x, y) - u) / 2) / Complex.cosh ((s:ℂ) * u / 2)‖ := by
    unfold wL; fun_prop
  refine h1.log fun y => norm_ne_zero_iff.2 (div_ne_zero ?_ ?_)
  · rw [arg_eq]
    refine norm_pos_iff.1 (lt_of_lt_of_le ?_ (cosh_between _ _).1)
    exact abs_pos.2 (Real.sinh_ne_zero.2 hu)
  · rw [show (s:ℂ) * u / 2 = ((s*u/2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.2 (Real.cosh_pos _).ne'

/-- G(x,y) is continuous in y, also across the lines on which the hyperbolic cosine vanishes. -/
theorem GP_cont {s : ℝ} (hs : 0 < s) {W : ℝ → ℝ} (hW : Integrable W) {M : ℝ} (hM : ∀ u, |W u| ≤ M) (x : ℝ) :
    Continuous (GP s W x) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hne : ∀ᵐ u : ℝ, s*(x-u)/2 ≠ 0 := by
    filter_upwards [Measure.ae_ne volume x] with u hu h
    have h1 : x - u = 0 := by
      rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right two_ne_zero) with h2 | h2
      · exact absurd h2 hs.ne'
      · exact h2
    exact hu (by linarith)
  have key : Continuous fun y => ∫ u, W u * kG s x y u := by
    refine continuous_of_dominated (F := fun y u => W u * kG s x y u)
      (bound := fun u => |W u| * (|s*x/2| + Real.log 2) + M * -Real.log (min |s*(x-u)/2| 1))
      (fun y => hW.aestronglyMeasurable.mul (kG_meas s x y).aestronglyMeasurable) (fun y => ?_) ?_
      (hne.mono fun u hu => continuous_const.mul (kG_cont_y s x u hu))
    swap
    · refine (hW.abs.mul_const _).add (Integrable.const_mul ?_ M)
      have h1 := (log_min_int.comp_mul_left' (half_pos hs).ne').comp_sub_left x
      refine h1.congr (Eventually.of_forall fun u => ?_)
      beta_reduce
      rw [show s/2*(x-u) = s*(x-u)/2 by ring]
    filter_upwards [hne] with u hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := kG_dom s x y u hu
    have h2 : 0 ≤ -Real.log (min |s*(x-u)/2| 1) :=
      neg_nonneg.2 (Real.log_nonpos (le_min (abs_nonneg _) zero_le_one) (min_le_right _ _))
    calc |W u| * |kG s x y u| ≤ |W u| * (|s*x/2| + Real.log 2 + -Real.log (min |s*(x-u)/2| 1)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |W u| * (|s*x/2| + Real.log 2) + |W u| * -Real.log (min |s*(x-u)/2| 1) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (hM u) h2)
  exact continuous_const.mul key

/-! ### The normal derivatives on the two sides of the zero line -/

/-- ∂_y G(x,y) = -½π ∫ K_{sy/π}(v) W(x - v/s) dv for |y| < π/s. -/
theorem GP_kernel {s y : ℝ} (hs : 0 < s) (hy : |y| < π * (1/s)) {W : ℝ → ℝ} (hW : Integrable W) (x : ℝ) :
    HasDerivAt (GP s W x) (-(π/2 * ∫ v : ℝ, KK (s*y/π) v * W (x - v/s))) y := by
  refine (GP_y hs hy hW x).congr_deriv ?_
  have hπ := Real.pi_ne_zero
  have h2 := Complex.imCLM.integral_comp_comm (tanh_int' hs hy hW x)
  rw [← Complex.imCLM_apply, ← h2]
  have e1 : ∀ u : ℝ, Complex.imCLM ((W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2)) =
      2 * π * (KK (s*y/π) (s*(x-u)) * W (x - s*(x-u)/s)) := fun u => by
    rw [Complex.imCLM_apply, Complex.im_ofReal_mul, arg_eq, tanh_im, mul_div_cancel_left₀ _ hs.ne', sub_sub_cancel]
    unfold KK
    rw [show 2 * (s*y/2) = π * (s*y/π) by field_simp, show 2 * (s*(x-u)/2) = s*(x-u) by ring]
    have e : ∀ A D : ℝ, A / D = 2 * π * (A / (2 * π * D)) := fun A D => by
      rw [← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
    rw [mul_comm (W u), ← mul_assoc, ← e]
  rw [integral_congr_ae (ae_of_all _ e1), integral_const_mul,
    integral_sub_left_eq_self (fun u => KK (s*y/π) (s*u) * W (x - s*u/s)) volume x,
    Measure.integral_comp_mul_left (fun v => KK (s*y/π) v * W (x - v/s)) s, smul_eq_mul, abs_of_pos (inv_pos.2 hs)]
  field_simp
  ring

/-- **The function G on the two sides of the line y = π/s**: ∂_y G = -½πW(x) at y = π/s from below and +½πW(x) from above, for
continuous, bounded, integrable W.  Hence the normal derivative of -G has the jump -πW(x) (13_matching.tex:58-62). -/
theorem GP_edge {s : ℝ} (hs : 0 < s) {W : ℝ → ℝ} (hc : Continuous W) (hW : Integrable W) {M : ℝ} (hM : ∀ u, |W u| ≤ M) (x : ℝ) :
    HasDerivWithinAt (GP s W x) (-(π/2 * W x)) (Iic (π * (1/s))) (π * (1/s)) ∧
      HasDerivWithinAt (GP s W x) (π/2 * W x) (Ici (π * (1/s))) (π * (1/s)) := by
  have hπ := Real.pi_pos
  have hb : 0 < π * (1/s) := by positivity
  have h1 : HasDerivWithinAt (GP s W x) (-(π/2 * W x)) (Iic (π * (1/s))) (π * (1/s)) := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (-(π * (1/s))) (π * (1/s))) (fun y hy =>
      (GP_kernel hs (abs_lt.2 hy) hW x).differentiableAt.differentiableWithinAt) (GP_cont hs hW hM x).continuousWithinAt
      (Ioo_mem_nhdsLT (by linarith)) ?_
    let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun v => W (x - v/s)) (hc.comp (by fun_prop)) M
      fun v => hM _
    have h2 : Tendsto (fun y : ℝ => s*y/π) (𝓝[<] (π * (1/s))) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Continuous fun y : ℝ => s*y/π := by fun_prop
        have h4 := h3.tendsto (π * (1/s))
        rw [show s * (π * (1/s)) / π = 1 by field_simp] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have h5 : y < π * (1/s) := hy
        rw [mem_Iio, div_lt_one hπ]
        calc s * y < s * (π * (1/s)) := by gcongr
          _ = π := by field_simp
    have h3 := (KK_dirac f).comp h2
    have h4 : f 0 = W x := by change W (x - 0/s) = W x; rw [zero_div, sub_zero]
    rw [h4] at h3
    refine ((h3.const_mul (π/2)).neg).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show -(π * (1/s)) < π * (1/s) by linarith)] with y hy
    exact (GP_kernel hs (abs_lt.2 hy) hW x).deriv.symm
  refine ⟨h1, ?_⟩
  set b := π * (1/s) with hbd
  have h2 : HasDerivWithinAt (fun y : ℝ => 2*b - y) (-1) (Ici b) b := by
    simpa using ((hasDerivAt_id b).const_sub (2*b)).hasDerivWithinAt
  have h3 : HasDerivWithinAt (GP s W x) (-(π/2 * W x)) (Iic b) (2*b - b) := by rw [show 2*b - b = b by ring]; exact h1
  have h4 : HasDerivWithinAt (GP s W x ∘ fun y : ℝ => 2*b - y) (-(π/2 * W x) * -1) (Ici b) b :=
    HasDerivWithinAt.comp (h₂ := GP s W x) (h := fun y : ℝ => 2*b - y) b h3 h2 fun y (hy : b ≤ y) => by
      change 2*b - y ≤ b; linarith
  have h5 : GP s W x = GP s W x ∘ fun y : ℝ => 2*b - y := funext fun y => by
    have h6 := GP_refl hs.ne' W x (y - b)
    rw [← hbd] at h6
    change _ = GP s W x (2*b - y)
    rw [show y = b + (y - b) by ring, h6]
    congr 1; ring
  rw [h5]
  exact h4.congr_deriv (by ring)

/-- The one-sided derivatives of y ↦ G(x, y - σπ/s) for σy ≥ 0 and of y ↦ G(x, y + σπ/s) for σy ≤ 0 at y = 0.  The two arguments
differ by 2πi/s up to the sign σ, so that these are the two sides of the zero line of one function. -/
theorem GP_sides {s : ℝ} (hs : 0 < s) {W : ℝ → ℝ} (hc : Continuous W) (hW : Integrable W) {M : ℝ} (hM : ∀ u, |W u| ≤ M) (x : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (∀ y, GP s W x (y - σ * π * (1/s)) = GP s W x (y + σ * π * (1/s))) ∧
    HasDerivWithinAt (fun y => GP s W x (y - σ * π * (1/s))) (σ * (π/2 * W x)) {y | 0 ≤ σ * y} 0 ∧
      HasDerivWithinAt (fun y => GP s W x (y + σ * π * (1/s))) (-(σ * (π/2 * W x))) {y | σ * y ≤ 0} 0 := by
  obtain ⟨h1, h2⟩ := GP_edge hs hc hW hM x
  have hp : ∀ y, GP s W x (y - σ * π * (1/s)) = GP s W x (y + σ * π * (1/s)) := fun y => by
    rcases hσ with e | e <;> rw [e]
    · rw [← GP_period hs.ne' W x (y - 1 * π * (1/s))]; congr 1; ring
    · rw [← GP_period hs.ne' W x (y + -1 * π * (1/s))]; congr 1; ring
  refine ⟨hp, ?_⟩
  rcases hσ with e | e <;> subst e
  · constructor
    · exact (side_shift h2 (fun y (hy : 0 ≤ 1 * y) => mem_Ici.2 (by linarith)) fun y => by
        rw [hp]; congr 1; ring).congr_deriv (by ring)
    · exact (side_shift h1 (fun y (hy : 1 * y ≤ 0) => mem_Iic.2 (by linarith)) fun y => by
        congr 1; ring).congr_deriv (by ring)
  · constructor
    · exact (side_shift h1 (fun y (hy : 0 ≤ -1 * y) => mem_Iic.2 (by linarith)) fun y => by
        congr 1; ring).congr_deriv (by ring)
    · exact (side_shift h2 (fun y (hy : -1 * y ≤ 0) => mem_Ici.2 (by linarith)) fun y => by
        rw [← hp]; congr 1; ring).congr_deriv (by ring)

/-! ### The terminal pair -/

/-- W = T - ρ₊ - ρ₋ of the terminal row is continuous and bounded. -/
theorem WE_reg (α : ℝ) (J : ℕ) (b z : ℝ) : Continuous (WE α J b z) ∧ ∃ M, ∀ x, |WE α J b z x| ≤ M := by
  have hT : Continuous (TE α b z J) := (tot α b z J).fn.continuous
  refine ⟨(hT.sub (hT.mul (continuous_thE J α b z J))).sub (hT.mul (continuous_thm α b z J)), ?_⟩
  refine ⟨‖(tot α b z J).fn‖ * 3, fun x => ?_⟩
  have h1 : |TE α b z J x| ≤ ‖(tot α b z J).fn‖ := (tot α b z J).fn.norm_coe_le_norm x
  have h2 := thE_mem J α b z J x
  have h3 := thm_mem α z J (lE α b z J x)
  have e : WE α J b z x = TE α b z J x * (1 - thE J α b z J x - thm α z J (lE α b z J x)) := by
    change TE α b z J x - TE α b z J x * thE J α b z J x - TE α b z J x * thm α z J (lE α b z J x) = _
    ring
  rw [e, abs_mul]
  refine mul_le_mul h1 ?_ (abs_nonneg _) ((abs_nonneg _).trans h1)
  rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- **(5.30) for the potentials** (13_matching.tex:41-67).  At every x the four potentials of `terminal_pot` at the exit height,
now with the term -G, have one-sided derivatives in y at y = 0, and their jumps from y = 0⁻ to y = 0⁺, divided by 2π, are
T - H/2 - W/2 = ρ₊ at the vertex t_u - a and H/2 - W/2 = ρ₋ at the vertex t_u + a.  No premise is used: this is a statement on
these explicit functions.  That they are, up to a constant, the limit potential is `terminal_pot`, with (5.23) along a sequence,
(5.3) and the conjugation symmetry as premises.  (5.30) for the measures μ_{t_u∓a} is `line_terminal`. -/
theorem terminal_jump (hJ : Complete α J) (b z x : ℝ) :
    let G := GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) x
    let β := (row α J).σ * π * (row α J).c
    ∃ n₁ n₂ m₁ m₂ : ℝ,
      HasDerivWithinAt (fun y => exitN α (hE J α b z) J 1 x y - G (y - β)) n₁ {y | 0 ≤ (row α J).σ * y} 0 ∧
      HasDerivWithinAt (fun y => exitN α (hE J α b z) J (-1) x y - G (y - β)) n₂ {y | 0 ≤ (row α J).σ * y} 0 ∧
      HasDerivWithinAt (fun y => exitU α (hE J α b z) J x y - G (y + β)) m₁ {y | (row α J).σ * y ≤ 0} 0 ∧
      HasDerivWithinAt (fun y => exitV α (hE J α b z) J x y - G (y + β)) m₂ {y | (row α J).σ * y ≤ 0} 0 ∧
      (row α J).σ * (n₁ - m₁) / (2*π) = TE α b z J x - hE J α b z J x / 2 - WE α J b z x / 2 ∧
      (row α J).σ * (n₂ - m₂) / (2*π) = hE J α b z J x / 2 - WE α J b z x / 2 ∧
      TE α b z J x - hE J α b z J x / 2 - WE α J b z x / 2 = rhoE J α b z J x ∧
      hE J α b z J x / 2 - WE α J b z x / 2 = tauE J α b z x := by
  intro G β
  have hπ := Real.pi_ne_zero
  have hs1 : (0:ℝ) < (((row α J).u + (row α J).v : ℕ) : ℝ) := by
    have := (hJ.inv J le_rfl).v_pos
    exact_mod_cast (by omega : 0 < (row α J).u + (row α J).v)
  obtain ⟨hc, M, hM⟩ := WE_reg α J b z
  obtain ⟨-, g1, g2⟩ := GP_sides hs1 hc (WE_int hJ.isLen b z) hM x (sg_cases α J)
  obtain ⟨n₁, n₂, m₁, m₂, d1, d2, d3, d4, e1, e2, -⟩ := terminal_normal hJ b z x
  have hβ : β = (row α J).σ * π * (1 / (((row α J).u + (row α J).v : ℕ) : ℝ)) := by
    change (row α J).σ * π * (row α J).c = _
    rw [hJ.rational.1]
  rw [← hβ] at g1 g2
  have hH : hE J α b z J x = TE α b z J x - rhoE J α b z J x + tauE J α b z x := by
    unfold hE Plane.holes; rw [ite_eq_left rfl]
  have hW : WE α J b z x = TE α b z J x - rhoE J α b z J x - tauE J α b z x := rfl
  obtain ⟨w1, w2⟩ := Plane.common_W (TE α b z J x) (rhoE J α b z J x) (tauE J α b z x)
  have hσ := sg_sq α J
  rw [div_eq_iff (by positivity)] at e1 e2
  refine ⟨_, _, _, _, d1.fun_sub g1, d2.fun_sub g1, d3.fun_sub g2, d4.fun_sub g2, ?_, ?_, ?_, ?_⟩
  · rw [div_eq_iff (by positivity)]
    linear_combination e1 - π * WE α J b z x * hσ
  · rw [div_eq_iff (by positivity)]
    linear_combination e2 - π * WE α J b z x * hσ
  · rw [hH, hW]; linear_combination w1
  · rw [hH, hW]; linear_combination w2

#print axioms GP_cont
#print axioms GP_edge
#print axioms terminal_jump

end XXZ.AnnalsGibbs.TBA.Ang
end
