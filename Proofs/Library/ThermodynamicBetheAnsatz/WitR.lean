import AnnalsGibbs.ClaudeTBAWitQ
import AnnalsGibbs.ClaudeTBAWitP
import AnnalsGibbs.ClaudeTBAWitH
import AnnalsGibbs.ClaudeTBAGapC6
import AnnalsGibbs.ClaudeTBAEvenP
import Mathlib.Analysis.Complex.OpenMapping

/-!
(5.23) for the strings at rational angles α = p/s, 0 < α ≤ 1/2.

For w = x + i(π+y), |y| < π/s, let F(w) = ∫ ½ coth((w-η₀-w')/2) dμ(w') with the measure μ of the strings, η₀ = iπα.  The strip
carries no string, so F is holomorphic, and its imaginary part is given by (5.27), differentiated in the height.  The function 𝒫
of (5.21), (5.24) is holomorphic in the strip and has the same imaginary part.  Both have real part zero at w = iπ, because the
densities are even.  So F = 𝒫 at every point of the strip (11_resonance.tex, 12_endpoints.tex:259-278).

Main results: `cothK_holo`, `calP_holo`, `grad_strings`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Species Raw
open scoped LogQuad

variable {α : ℝ} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

/-! ### The kernel ½ coth -/

/-- 2 sinh v sinh v̄ = cosh a - cos b and 2 cosh v sinh v̄ = sinh a - i sin b for v = (a+ib)/2. -/
theorem half_prod (a b : ℝ) :
    2 * (Complex.sinh (((a:ℂ) + b * Complex.I)/2) * Complex.sinh (((a:ℂ) - b * Complex.I)/2)) =
      ((Real.cosh a - Real.cos b : ℝ) : ℂ) ∧
    2 * (Complex.cosh (((a:ℂ) + b * Complex.I)/2) * Complex.sinh (((a:ℂ) - b * Complex.I)/2)) =
      (Real.sinh a : ℂ) - Complex.I * (Real.sin b : ℂ) := by
  have e1 : ((a:ℂ) + b * Complex.I)/2 + ((a:ℂ) - b * Complex.I)/2 = a := by ring
  have e2 : ((a:ℂ) + b * Complex.I)/2 - ((a:ℂ) - b * Complex.I)/2 = b * Complex.I := by ring
  have c1 := Complex.cosh_add (((a:ℂ) + b * Complex.I)/2) (((a:ℂ) - b * Complex.I)/2)
  have c2 := Complex.cosh_sub (((a:ℂ) + b * Complex.I)/2) (((a:ℂ) - b * Complex.I)/2)
  have s1 := Complex.sinh_add (((a:ℂ) + b * Complex.I)/2) (((a:ℂ) - b * Complex.I)/2)
  have s2 := Complex.sinh_sub (((a:ℂ) + b * Complex.I)/2) (((a:ℂ) - b * Complex.I)/2)
  rw [e1] at c1 s1
  rw [e2, Complex.cosh_mul_I] at c2
  rw [e2, Complex.sinh_mul_I] at s2
  constructor
  · push_cast; linear_combination c2 - c1
  · push_cast; linear_combination s2 - s1

/-- |sinh((a+ib)/2)|² = (cosh a - cos b)/2. -/
theorem half_norm (a b : ℝ) : ‖Complex.sinh (((a:ℂ) + b * Complex.I)/2)‖ ^ 2 = (Real.cosh a - Real.cos b) / 2 := by
  have h1 := (half_prod a b).1
  have h2 : Complex.sinh (((a:ℂ) - b * Complex.I)/2) = starRingEnd ℂ (Complex.sinh (((a:ℂ) + b * Complex.I)/2)) := by
    rw [← Complex.sinh_conj]
    congr 1
    simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [show (starRingEnd ℂ) 2 = 2 from Complex.conj_ofReal 2]
    ring
  rw [h2, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  have h3 : ((2 * ‖Complex.sinh (((a:ℂ) + b * Complex.I)/2)‖ ^ 2 : ℝ) : ℂ) = ((Real.cosh a - Real.cos b : ℝ) : ℂ) := by
    rw [← h1, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h4 := Complex.ofReal_injective h3
  linarith

/-- ½ coth((a+ib)/2) = ∂_a log|sinh| - i ∂_b log|sinh|, that is (sinh a - i sin b)/(2(cosh a - cos b)). -/
theorem coth_eq {a b : ℝ} (h : Real.cosh a - Real.cos b ≠ 0) :
    1/2 * (Complex.cosh (((a:ℂ) + b * Complex.I)/2) / Complex.sinh (((a:ℂ) + b * Complex.I)/2)) =
      (kH (b : Circ) a : ℂ) - Complex.I * (kV (b : Circ) a : ℂ) := by
  obtain ⟨h1, h2⟩ := half_prod a b
  have hs : Complex.sinh (((a:ℂ) + b * Complex.I)/2) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, mul_zero] at h1
    exact h (by exact_mod_cast h1.symm)
  have hs' : Complex.sinh (((a:ℂ) - b * Complex.I)/2) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, mul_zero] at h1
    exact h (by exact_mod_cast h1.symm)
  have hc : ((Real.cosh a - Real.cos b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  rw [kH_coe, kV_coe]
  have e1 : ((Real.sinh a / (2 * (Real.cosh a - Real.cos b)) : ℝ) : ℂ) -
      Complex.I * ((Real.sin b / (2 * (Real.cosh a - Real.cos b)) : ℝ) : ℂ) =
      ((Real.sinh a : ℂ) - Complex.I * (Real.sin b : ℂ)) / (2 * ((Real.cosh a - Real.cos b : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [e1, ← h1, ← h2]
  field_simp

/-- The representative in (0, 2π] of π - πα - θ. -/
def upS (α : ℝ) (θ : Circ) : ℝ := secC (((π - π*α : ℝ) : Circ) - θ)

theorem upS_meas (α : ℝ) : Measurable (upS α) := secC_meas.comp (by fun_prop)

theorem upS_far {c : ℝ} (hc : 0 < c) {θ : Circ} (h : θ ∈ farS α c) :
    π*c ≤ upS α θ ∧ upS α θ ≤ 2*π - π*c ∧ ((π - π*α : ℝ) : Circ) - θ = ((upS α θ : ℝ) : Circ) := by
  have hπ := Real.pi_pos
  have hc' := mul_pos hπ hc
  obtain ⟨t, h1, h2, h3⟩ := h
  have h4 : ((upS α θ : ℝ) : Circ) = (t : Circ) := by unfold upS; rw [secC_coe, h3]
  have h5 : upS α θ ∈ Ioc (0:ℝ) (0 + 2*π) := (AddCircle.equivIoc (2*π) 0 (((π - π*α : ℝ) : Circ) - θ)).2
  rw [zero_add] at h5
  obtain ⟨n, hn⟩ := coe_iff.1 h4
  have h6 : n = 0 := by
    have a1 : -1 < (n:ℝ) := by
      by_contra h
      nlinarith [h5.1, h5.2]
    have a2 : (n:ℝ) < 1 := by
      by_contra h
      nlinarith [h5.1, h5.2]
    have a3 : (-1:ℤ) < n := by exact_mod_cast a1
    have a4 : n < 1 := by exact_mod_cast a2
    omega
  rw [h6, Int.cast_zero, zero_mul, add_zero] at hn
  rw [hn]
  exact ⟨h1, h2, h3⟩

/-- ½ coth((ζ + i(π-πα) - w')/2) at the source w' = x' + iθ'. -/
def cothK (α : ℝ) (ζ : ℂ) (p : Circ × ℝ) : ℂ :=
  1/2 * (Complex.cosh ((ζ - p.2 + upS α p.1 * Complex.I)/2) / Complex.sinh ((ζ - p.2 + upS α p.1 * Complex.I)/2))

theorem cothK_meas (α : ℝ) (ζ : ℂ) : Measurable (cothK α ζ) := by
  have h1 : Measurable fun p : Circ × ℝ => (ζ - p.2 + upS α p.1 * Complex.I)/2 := by
    have h2 : Measurable fun p : Circ × ℝ => ((upS α p.1 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp ((upS_meas α).comp measurable_fst)
    have h3 : Measurable fun p : Circ × ℝ => ((p.2 : ℝ) : ℂ) := Complex.measurable_ofReal.comp measurable_snd
    exact (((measurable_const.sub h3).add (h2.mul_const _)).div_const 2)
  exact ((Complex.continuous_cosh.measurable.comp h1).div (Complex.continuous_sinh.measurable.comp h1)).const_mul _

section Src
variable {c : ℝ} {p : Circ × ℝ} {ζ : ℂ}

theorem arg_ab (α : ℝ) (ζ : ℂ) (p : Circ × ℝ) :
    ζ - p.2 + upS α p.1 * Complex.I = ((ζ.re - p.2 : ℝ) : ℂ) + ((ζ.im + upS α p.1 : ℝ) : ℂ) * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im ζ]
  push_cast; ring

/-- cos b ≤ cos δ for δ ≤ b ≤ 2π - δ. -/
theorem cos_arc {δ b : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ b) (h2 : b ≤ 2*π - δ) : Real.cos b ≤ Real.cos δ := by
  rcases le_total b π with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 h h1
  · rw [← Real.cos_two_pi_sub b]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)

theorem cos_lt {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ π) : Real.cos δ < 1 := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
  rwa [Real.cos_zero] at this

/-- The distance of the strip |Im ζ| ≤ Y to the strings. -/
theorem sinh_far (hc : 0 < c) (hp : p.1 ∈ farS α c) {Y : ℝ} (hY : Y < π*c) (hζ : |ζ.im| ≤ Y) :
    (1 - Real.cos (π*c - Y)) / 2 ≤ ‖Complex.sinh ((ζ - p.2 + upS α p.1 * Complex.I)/2)‖ ^ 2 := by
  obtain ⟨h1, h2, -⟩ := upS_far hc hp
  obtain ⟨h3, h4⟩ := abs_le.1 hζ
  rw [arg_ab, half_norm]
  have h5 := cos_arc (δ := π*c - Y) (b := ζ.im + upS α p.1) (by linarith) (by linarith) (by linarith)
  have h6 := Real.one_le_cosh (ζ.re - p.2)
  linarith

theorem cothK_eq (hc : 0 < c) (hp : p.1 ∈ farS α c) (hζ : |ζ.im| < π*c) :
    cothK α ζ p = (kH (((π + (ζ.im - π*α) : ℝ) : Circ) - p.1) (ζ.re - p.2) : ℂ) -
      Complex.I * (kV (((π + (ζ.im - π*α) : ℝ) : Circ) - p.1) (ζ.re - p.2) : ℂ) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2, h3⟩ := upS_far hc hp
  have h4 := sinh_far (ζ := ζ) hc hp hζ le_rfl
  have h5 := cos_lt (δ := π*c - |ζ.im|) (by linarith) (by nlinarith [abs_nonneg ζ.im])
  rw [arg_ab, half_norm] at h4
  unfold cothK
  rw [arg_ab, coth_eq (by linarith [h4, h5]), far_shift h3, add_comm (upS α p.1) ζ.im]

theorem cothK_deriv (h : Complex.sinh ((ζ - p.2 + upS α p.1 * Complex.I)/2) ≠ 0) :
    HasDerivAt (fun ζ => cothK α ζ p) (-(1/4) / Complex.sinh ((ζ - p.2 + upS α p.1 * Complex.I)/2) ^ 2) ζ := by
  have h0 : HasDerivAt (fun ζ : ℂ => (ζ - p.2 + upS α p.1 * Complex.I)/2) (1/2) ζ :=
    (((hasDerivAt_id ζ).sub_const _).add_const _).div_const 2
  have h1 := (((h0.ccosh).div h0.csinh h).const_mul (1/2 : ℂ))
  refine h1.congr_deriv ?_
  have h2 := Complex.cosh_sq ((ζ - p.2 + upS α p.1 * Complex.I)/2)
  rw [← mul_div_assoc]
  congr 1
  linear_combination (-1/4 : ℂ) * h2

variable (m : Measure (Circ × ℝ)) [IsFiniteMeasure m]

/-- Off the strings the function ∫ ½ coth((ζ + i(π-πα) - w')/2) dm(w') is holomorphic, and the integral converges absolutely. -/
theorem cothK_holo (hc : 0 < c) (hc1 : c ≤ 1) (hm : ∀ᵐ p ∂m, p.1 ∈ farS α c) (hζ : |ζ.im| < π*c) :
    Integrable (cothK α ζ) m ∧ DifferentiableAt ℂ (fun ζ => ∫ p, cothK α ζ p ∂m) ζ := by
  have hπ := Real.pi_pos
  obtain ⟨Y, hY1, hY2⟩ := exists_between hζ
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans hY1.le
  have hκ : 0 < (1 - Real.cos (π*c - Y)) / 2 := by
    have := cos_lt (δ := π*c - Y) (by linarith) (by nlinarith)
    linarith
  set κ := (1 - Real.cos (π*c - Y)) / 2 with hκd
  have hs : {ζ : ℂ | |ζ.im| < Y} ∈ 𝓝 ζ := (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hY1
  have hne : ∀ p : Circ × ℝ, p.1 ∈ farS α c → ∀ ζ : ℂ, |ζ.im| < Y → Complex.sinh ((ζ - p.2 + upS α p.1 * Complex.I)/2) ≠ 0 :=
    fun p hp ζ hζ h0 => by
      have := sinh_far hc hp hY2 hζ.le
      rw [h0, norm_zero] at this
      nlinarith
  have hi : Integrable (cothK α ζ) m := by
    refine Integrable.mono' (integrable_const (2 + 1/κ)) (cothK_meas α ζ).aestronglyMeasurable (hm.mono fun p hp => ?_)
    have h1 := sinh_far hc hp hY2 hY1.le
    rw [← hκd] at h1
    have h2 := norm_pos_iff.2 (hne p hp ζ hY1)
    unfold cothK
    set v := (ζ - p.2 + upS α p.1 * Complex.I)/2 with hv
    have h3 : ‖Complex.cosh v‖ ^ 2 ≤ ‖Complex.sinh v‖ ^ 2 + 1 := by
      rw [← norm_pow, Complex.cosh_sq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow, norm_one]
    have h4 : (‖Complex.cosh v‖ / ‖Complex.sinh v‖) ^ 2 ≤ 1 + 1/κ := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h5 : 1 ≤ 1/κ * ‖Complex.sinh v‖ ^ 2 := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hκ, one_mul]; exact h1
      nlinarith
    have h6 : ‖(1/2 : ℂ)‖ = 1/2 := by simp
    rw [norm_mul, norm_div (Complex.cosh v), h6]
    nlinarith [sq_nonneg (‖Complex.cosh v‖ / ‖Complex.sinh v‖ - 1),
      div_nonneg (norm_nonneg (Complex.cosh v)) (norm_nonneg (Complex.sinh v))]
  refine ⟨hi, ?_⟩
  have h7 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := m) (F := fun (ζ : ℂ) (p : Circ × ℝ) => cothK α ζ p)
    (F' := fun (ζ : ℂ) (p : Circ × ℝ) => -(1/4) / Complex.sinh ((ζ - p.2 + upS α p.1 * Complex.I)/2) ^ 2)
    (bound := fun _ => 1/(4*κ)) hs (Eventually.of_forall fun ζ => (cothK_meas α ζ).aestronglyMeasurable) hi ?_ ?_
    (integrable_const _) ?_
  · exact h7.2.differentiableAt
  · have h1 : Measurable fun p : Circ × ℝ => (ζ - p.2 + upS α p.1 * Complex.I)/2 := by
      have h2 : Measurable fun p : Circ × ℝ => ((upS α p.1 : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp ((upS_meas α).comp measurable_fst)
      have h3 : Measurable fun p : Circ × ℝ => ((p.2 : ℝ) : ℂ) := Complex.measurable_ofReal.comp measurable_snd
      exact (((measurable_const.sub h3).add (h2.mul_const _)).div_const 2)
    exact (measurable_const.div ((Complex.continuous_sinh.measurable.comp h1).pow_const 2)).aestronglyMeasurable
  · refine hm.mono fun p hp ζ hζ => ?_
    have h1 := sinh_far hc hp hY2 (le_of_lt hζ)
    have h2 := norm_pos_iff.2 (hne p hp ζ hζ)
    rw [← hκd] at h1
    rw [norm_div, norm_pow, norm_neg, show ‖(1/4 : ℂ)‖ = 1/4 by simp, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · exact hm.mono fun p hp ζ hζ => cothK_deriv (hne p hp ζ hζ)

/-- Real and imaginary part of the integral. -/
theorem cothK_parts (hc : 0 < c) (hc1 : c ≤ 1) (hm : ∀ᵐ p ∂m, p.1 ∈ farS α c) (hζ : |ζ.im| < π*c) :
    (∫ p, cothK α ζ p ∂m).re = ∫ p, kH (((π + (ζ.im - π*α) : ℝ) : Circ) - p.1) (ζ.re - p.2) ∂m ∧
    (∫ p, cothK α ζ p ∂m).im = -∫ p, kV (((π + (ζ.im - π*α) : ℝ) : Circ) - p.1) (ζ.re - p.2) ∂m := by
  have hi := (cothK_holo m hc hc1 hm hζ).1
  have e : ∀ᵐ p ∂m, (cothK α ζ p).re = kH (((π + (ζ.im - π*α) : ℝ) : Circ) - p.1) (ζ.re - p.2) ∧
      (cothK α ζ p).im = -kV (((π + (ζ.im - π*α) : ℝ) : Circ) - p.1) (ζ.re - p.2) := hm.mono fun p hp => by
    rw [cothK_eq hc hp hζ]
    simp
  constructor
  · rw [show (∫ p, cothK α ζ p ∂m).re = Complex.reCLM (∫ p, cothK α ζ p ∂m) from rfl,
      ← ContinuousLinearMap.integral_comp_comm _ hi]
    exact integral_congr_ae (e.mono fun p hp => hp.1)
  · rw [show (∫ p, cothK α ζ p ∂m).im = Complex.imCLM (∫ p, cothK α ζ p ∂m) from rfl,
      ← ContinuousLinearMap.integral_comp_comm _ hi, ← integral_neg]
    exact integral_congr_ae (e.mono fun p hp => hp.2)

end Src

/-! ### The right side of (5.23) -/

/-- sinh((ζ+iπ)/2) has no zero for |Im ζ| < π. -/
theorem sinh_pi_ne {ζ : ℂ} (h : |ζ.im| < π) : Complex.sinh ((ζ + (π:ℂ) * Complex.I) / 2) ≠ 0 := by
  have h1 := cosh_norm_pos (s := 1) (y := ζ.im) (by rw [one_mul, abs_div, abs_two]; linarith) ζ.re 0
  have e : Complex.sinh ((ζ + (π:ℂ) * Complex.I) / 2) =
      Complex.cosh (((1:ℝ):ℂ) * (wL (ζ.re, ζ.im) - ((0:ℝ):ℂ)) / 2) * Complex.I := by
    rw [show wL (ζ.re, ζ.im) = ζ from Complex.re_add_im ζ,
      show (ζ + (π:ℂ) * Complex.I) / 2 = ζ/2 + (π/2 : ℂ) * Complex.I by ring, Complex.sinh_add, Complex.cosh_mul_I,
      Complex.sinh_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two, mul_zero, zero_add, one_mul]
    norm_num
  rw [e]
  exact mul_ne_zero (norm_pos_iff.1 h1) Complex.I_ne_zero

/-- The derivative in x from the real differential. -/
theorem part_x {h : ℂ → ℝ} {ξ : ℂ} (hd : DifferentiableAt ℝ h ξ) :
    HasDerivAt (fun x' : ℝ => h ((x':ℂ) + (ξ.im:ℂ) * Complex.I)) (fderiv ℝ h ξ 1) ξ.re := by
  have h1 : HasDerivAt (fun x : ℝ => (x:ℂ) + (ξ.im:ℂ) * Complex.I) 1 ξ.re := by
    simpa using (hasDerivAt_id ξ.re).ofReal_comp.add_const ((ξ.im:ℂ) * Complex.I)
  have hf : HasFDerivAt h (fderiv ℝ h ξ) ((ξ.re:ℂ) + (ξ.im:ℂ) * Complex.I) := by
    rw [Complex.re_add_im]; exact hd.hasFDerivAt
  exact hf.comp_hasDerivAt ξ.re h1

/-- The derivative in y from the real differential. -/
theorem part_y {h : ℂ → ℝ} {ξ : ℂ} (hd : DifferentiableAt ℝ h ξ) :
    HasDerivAt (fun y' : ℝ => h ((ξ.re:ℂ) + (y':ℂ) * Complex.I)) (fderiv ℝ h ξ Complex.I) ξ.im := by
  have h2 : HasDerivAt (fun y : ℝ => (ξ.re:ℂ) + (y:ℂ) * Complex.I) Complex.I ξ.im := by
    simpa using ((hasDerivAt_id ξ.im).ofReal_comp.mul_const Complex.I).const_add (ξ.re:ℂ)
  have hf : HasFDerivAt h (fderiv ℝ h ξ) ((ξ.re:ℂ) + (ξ.im:ℂ) * Complex.I) := by
    rw [Complex.re_add_im]; exact hd.hasFDerivAt
  exact hf.comp_hasDerivAt ξ.im h2

theorem harm_pi {ζ : ℂ} (h : |ζ.im| < π) :
    InnerProductSpace.HarmonicAt (fun w : ℂ => Real.log ‖Complex.sinh (wL (w.re, π + w.im) / 2)‖) ζ := by
  have e0 : (fun w : ℂ => Real.log ‖Complex.sinh (wL (w.re, π + w.im) / 2)‖) =
      fun w => Real.log ‖Complex.sinh ((w + (π:ℂ) * Complex.I) / 2)‖ := funext fun w => by
    congr 4
    conv_rhs => rw [← Complex.re_add_im w]
    unfold wL; push_cast; ring
  rw [e0]
  have d : Differentiable ℂ fun w : ℂ => Complex.sinh ((w + (π:ℂ) * Complex.I) / 2) := by fun_prop
  exact (d.analyticAt ζ).harmonicAt_log_norm (sinh_pi_ne h)

/-- U = ∂(ℋ + I_s) is holomorphic in every strip on which I_s is harmonic. -/
theorem calU_holo {I : ℝ → ℝ → ℝ} {c : ℝ} (hc : c ≤ π)
    (hI : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I w.re w.im) {w | |w.im| < c}) {ζ : ℂ} (hζ : |ζ.im| < c) :
    DifferentiableAt ℂ (fun ζ : ℂ => calU I ζ.re ζ.im) ζ := by
  have hh1 : ∀ ξ : ℂ, |ξ.im| < c →
      InnerProductSpace.HarmonicAt (fun w : ℂ => Real.log ‖Complex.sinh (wL (w.re, π + w.im) / 2)‖ + I w.re w.im) ξ := fun ξ hξ =>
    (harm_pi (hξ.trans_le hc)).add (hI ξ hξ)
  have hs : {ξ : ℂ | |ξ.im| < c} ∈ 𝓝 ζ := (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hζ
  refine (_root_.HarmonicAt.differentiableAt_complex_partial (hh1 ζ hζ)).congr_of_eventuallyEq ?_
  filter_upwards [hs] with ξ hξ
  have hd := (hh1 ξ hξ).1.differentiableAt two_ne_zero
  have d1 := (part_x hd).deriv
  have d2 := (part_y hd).deriv
  rw [← d1, ← d2]
  unfold calU
  have r1 : ∀ x' : ℝ, ((x':ℂ) + (ξ.im:ℂ) * Complex.I).re = x' := fun x' => by simp
  have r2 : ∀ x' : ℝ, ((x':ℂ) + (ξ.im:ℂ) * Complex.I).im = ξ.im := fun x' => by simp
  have r3 : ∀ y' : ℝ, ((ξ.re:ℂ) + (y':ℂ) * Complex.I).re = ξ.re := fun y' => by simp
  have r4 : ∀ y' : ℝ, ((ξ.re:ℂ) + (y':ℂ) * Complex.I).im = y' := fun y' => by simp
  simp only [r1, r2, r3, r4]

/-! ### (5.23) for the strings -/

/-- The strings are symmetric under x ↦ -x when the densities are even. -/
theorem mC_neg {ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (h : ∀ (i : Sp (J:ℕ∞)) x, spd ρ τ i.1 (-x) = spd ρ τ i.1 x) :
    (mC (cylT α (J:ℕ∞) ρ τ)).map (fun p : Circ × ℝ => (p.1, -p.2)) = mC (cylT α (J:ℕ∞) ρ τ) := by
  rw [mC_cylT, Measure.map_map (by fun_prop) measurable_swap]
  have h1 : (Plane.target α (J:ℕ∞) ρ τ).map (fun p : ℝ × Circ => (-p.1, p.2)) = Plane.target α (J:ℕ∞) ρ τ := by
    unfold Plane.target
    rw [Asg.strT_map volume _ _ (fun i r => by fun_prop) (by fun_prop)]
    unfold strT
    congr 1
    funext i
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [← Chain.even_density (g := fun x => ENNReal.ofReal (spd ρ τ i.1 x)) fun x => by rw [h i x],
      Measure.map_map (by fun_prop) measurable_neg]
    rfl
  conv_rhs => rw [← h1, Measure.map_map measurable_swap (by fun_prop)]
  rfl

theorem kH_odd (θ : Circ) (v : ℝ) : kH θ (-v) = -kH θ v := by unfold kH; rw [Real.sinh_neg, Real.cosh_neg, neg_div]

/-- An even function has derivative zero at 0. -/
theorem deriv_even {f : ℝ → ℝ} (h : ∀ x, f (-x) = f x) : deriv f 0 = 0 := by
  have h1 := deriv_comp_neg f 0
  rw [show (fun x => f (-x)) = f from funext h, neg_zero] at h1
  linarith

section Main
variable (hJ : Complete α J) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0)
include hJ hI

theorem c_le : (row α J).c ≤ 1 := by rw [hJ.c_eq]; exact (hJ.isLen.A_lt hJ.one_le le_rfl).le

/-- The right side 𝒫 of (5.23) is holomorphic in the strip |y| < π/s, also on the line x = 0. -/
theorem calP_holo {ζ : ℂ} (hζ : |ζ.im| < π * (row α J).c) :
    DifferentiableAt ℂ (fun ζ : ℂ => calP ((row α J).u + (row α J).v : ℕ) (I J)
      (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) ζ.re ζ.im) ζ := by
  have e : (fun ζ : ℂ => calP ((row α J).u + (row α J).v : ℕ) (I J)
      (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) ζ.re ζ.im) =
      fun ζ => (1/2 : ℂ) * (calU (I J) ζ.re ζ.im - oddP α J b z ζ) := funext fun ζ => by
    rw [calP_odd, show wL (ζ.re, ζ.im) = ζ from Complex.re_add_im ζ]
  rw [e]
  have h1 := calU_holo (mul_le_of_le_one_right Real.pi_pos.le (c_le hJ hI)) (hI J hJ.one_le le_rfl) hζ
  have h2 : DifferentiableAt ℂ (oddP α J b z) ζ := by
    exact (oddP_holo hJ.isLen b z).differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds (hζ.trans_eq (strip_width hJ)))
  exact (h1.sub h2).const_mul _

include hI0

/-- 𝒫 has real part zero at the origin. -/
theorem calP_zero : (calP ((row α J).u + (row α J).v : ℕ) (I J)
      (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) 0 0).re = 0 := by
  have hL := hJ.isLen
  rw [calP_odd]
  have h1 : (oddP α J b z (wL (0, 0))) = 0 := by
    have e : wL ((0:ℝ), (0:ℝ)) = ((0:ℝ) : ℂ) := by unfold wL; simp
    rw [e, oddP_real]
    have hW : ∀ x, WE α J b z (-x) = WE α J b z x := fun x => by
      unfold WE
      rw [TE_even hL b z hJ.one_le le_rfl, rhoE_even hL b z hJ.one_le le_rfl, tauE_even hL]
    have h2 := integral_neg_eq_self (fun x => WE α J b z x * Real.tanh (per α J * (0 - x) / 2)) volume
    have h3 : ∀ x, WE α J b z (-x) * Real.tanh (per α J * (0 - -x) / 2) =
        -(WE α J b z x * Real.tanh (per α J * (0 - x) / 2)) := fun x => by
      rw [hW, show per α J * (0 - -x) / 2 = -(per α J * (0 - x) / 2) by ring, Real.tanh_neg, mul_neg]
    simp only [h3, integral_neg] at h2
    rw [show ∫ x, WE α J b z x * Real.tanh (per α J * (0 - x) / 2) = 0 by linarith, mul_zero, Complex.ofReal_zero]
  have h2 : deriv (fun x' => Real.log ‖Complex.sinh (wL (x', π + 0) / 2)‖ + I J x' 0) 0 = 0 := by
    refine deriv_even fun x => ?_
    rw [hI0 J hJ.one_le le_rfl, hI0 J hJ.one_le le_rfl]
    have h3 : ∀ x : ℝ, Real.log ‖Complex.sinh (wL (x, π + 0) / 2)‖ = Th x 0 := fun x => log_sinh_Th x 0
    rw [h3, h3]
    unfold Th
    rw [Real.cosh_neg]
  rw [h1, sub_zero]
  unfold calU
  rw [h2]
  simp

include hId

/-- **(5.23) for the strings.**  Let α = p/s, 0 < α ≤ 1/2, with a table of J rows, let (T,ρ_±) be the solution of (4.22) at (b,z),
and let I_{D_j} be the functions of (4.28).  At every point of the strip |y| < π/s the function ∫ ½ coth((w-η₀-w')/2) dμ(w') of
the measure μ of the strings, w = x + i(π+y), has the value 𝒫(w) of (5.21), (5.24). -/
theorem grad_strings {ζ : ℂ} (hζ : |ζ.im| < π * (row α J).c) :
    ∫ p, cothK α ζ p ∂(mC (cylT α (J:ℕ∞) (rhoE J α b z) (tauE J α b z))) = calP ((row α J).u + (row α J).v : ℕ) (I J)
      (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) ζ.re ζ.im := by
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  have C := eqComp hL b z
  have hreg := eq_reg hL b z
  have := cylT_fin hL C
  have hc0 := hL.c_pos hJ.one_le le_rfl
  have hc1 := c_le hJ hI
  have hf := cylT_far (ρ := rhoE J α b z) (τ := tauE J α b z) hJ
  have hprim := eq_prim hL b z hI hI0 hId
  obtain ⟨hcs, -⟩ := hJ.rational
  have hs0 : (0:ℝ) < (((row α J).u + (row α J).v : ℕ) : ℝ) := by
    have := (hJ.inv J le_rfl).v_pos
    exact_mod_cast (by omega : 0 < (row α J).u + (row α J).v)
  have hW : Integrable fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x :=
    ((C.int_T J hJ.one_le le_rfl).sub (C.int_ρ J hJ.one_le le_rfl)).sub (C.int_τ J rfl)
  have dP := fun (ζ : ℂ) (hζ : |ζ.im| < π * (row α J).c) => calP_holo hJ b z hI hζ
  have dG := fun (ζ : ℂ) (hζ : |ζ.im| < π * (row α J).c) => (cothK_holo _ hc0 hc1 hf hζ).2
  have hz := calP_zero hJ b z hI hI0
  set F : ℂ → ℂ := fun ζ => ∫ p, cothK α ζ p ∂(mC (cylT α (J:ℕ∞) (rhoE J α b z) (tauE J α b z))) with hF
  set G : ℂ → ℂ := fun ζ => calP ((row α J).u + (row α J).v : ℕ) (I J)
      (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) ζ.re ζ.im with hG
  have hU : IsOpen {ζ : ℂ | |ζ.im| < π * (row α J).c} := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hUc : IsPreconnected {ζ : ℂ | |ζ.im| < π * (row α J).c} := by
    have h1 : Convex ℝ {ζ : ℂ | |ζ.im| < π * (row α J).c} := by
      have h2 : {ζ : ℂ | |ζ.im| < π * (row α J).c} = Complex.imLm ⁻¹' Ioo (-(π * (row α J).c)) (π * (row α J).c) := by
        ext w
        simp only [mem_ofPred_eq, mem_preimage, mem_Ioo, Complex.imLm_coe, abs_lt]
      rw [h2]
      exact (convex_Ioo _ _).linear_preimage _
    exact h1.isPreconnected
  have dF : DifferentiableOn ℂ (fun ζ => F ζ - G ζ) {ζ : ℂ | |ζ.im| < π * (row α J).c} := fun ζ hζ =>
    ((dG ζ hζ).sub (dP ζ hζ)).differentiableWithinAt
  -- the imaginary parts agree
  have im0 : ∀ ζ : ℂ, |ζ.im| < π * (row α J).c → (F ζ - G ζ).im = 0 := fun ζ hζ => by
    have r1 : ∀ x : ℝ, ((x:ℂ) + (ζ.im:ℂ) * Complex.I).re = x := fun x => by simp
    have r2 : ∀ x : ℝ, ((x:ℂ) + (ζ.im:ℂ) * Complex.I).im = ζ.im := fun x => by simp
    have cl : Continuous fun x : ℝ => (F ((x:ℂ) + (ζ.im:ℂ) * Complex.I) - G ((x:ℂ) + (ζ.im:ℂ) * Complex.I)).im := by
      refine Complex.continuous_im.comp (continuous_iff_continuousAt.2 fun x => ?_)
      have h1 : ContinuousAt (fun ζ => F ζ - G ζ) ((x:ℂ) + (ζ.im:ℂ) * Complex.I) :=
        ((dG _ (by rw [r2]; exact hζ)).sub (dP _ (by rw [r2]; exact hζ))).continuousAt
      exact h1.comp (f := fun x : ℝ => (x:ℂ) + (ζ.im:ℂ) * Complex.I) (by fun_prop)
    have ha : ∀ᵐ x : ℝ, (F ((x:ℂ) + (ζ.im:ℂ) * Complex.I) - G ((x:ℂ) + (ζ.im:ℂ) * Complex.I)).im = 0 := by
      filter_upwards [edge_strings hJ C hreg hζ, Measure.ae_ne volume (0:ℝ)] with x hx h0
      have h1 := (cothK_parts (ζ := (x:ℂ) + (ζ.im:ℂ) * Complex.I) _ hc0 hc1 hf (by rw [r2]; exact hζ)).2
      have h2 := calP_im hs0 hW h0 (by rw [← hcs]; exact hζ) (hprim.deriv J hJ.one_le le_rfl x ζ.im hζ)
      rw [r1, r2] at h1
      have h3 : (F ((x:ℂ) + (ζ.im:ℂ) * Complex.I)).im =
          -KV (cylT α (J:ℕ∞) (rhoE J α b z) (tauE J α b z)) ((π + (ζ.im - π*α) : ℝ) : Circ) x := h1
      have h4 : (G ((x:ℂ) + (ζ.im:ℂ) * Complex.I)).im = (calP ((row α J).u + (row α J).v : ℕ) (I J)
          (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) x ζ.im).im := by rw [hG]; beta_reduce; rw [r1, r2]
      rw [Complex.sub_im, h3, h4, hx, ← neg_neg (calP _ _ _ _ _).im, h2, hcs]
      generalize (((row α J).u + (row α J).v : ℕ) : ℝ) = s at hs0 ⊢
      have e1 : ∀ u, (x - u) / (1 / s) = s * (x - u) := fun u => by field_simp
      have e2 : ζ.im / (1 / s) = s * ζ.im := by field_simp
      have e3 : 1 / (4 * (1 / s)) = s / 4 := by field_simp
      simp only [e1, e2, e3]
      unfold hE
      ring
    have h5 := congrFun ((Continuous.ae_eq_iff_eq volume cl continuous_const).1 ha) ζ.re
    beta_reduce at h5
    rwa [Complex.re_add_im] at h5
  -- the real parts agree at the origin
  have h00 : |(0:ℂ).im| < π * (row α J).c := by rw [Complex.zero_im, abs_zero]; exact mul_pos hπ hc0
  have re0 : (F 0 - G 0).re = 0 := by
    have h1 := (cothK_parts (ζ := 0) _ hc0 hc1 hf h00).1
    rw [Complex.sub_re]
    have h2 : (G 0).re = 0 := hz
    have h3 : (F 0).re = 0 := by
      refine h1.trans ?_
      have hs := mC_neg (α := α) (J := J) (ρ := rhoE J α b z) (τ := tauE J α b z) fun i x => spd_even hL b z i x
      have hk : Measurable fun p : Circ × ℝ => kH (((π + ((0:ℂ).im - π*α) : ℝ) : Circ) - p.1) ((0:ℂ).re - p.2) := by
        unfold kH
        have m1 : Measurable fun p : Circ × ℝ => (AddCircle.toCircle ((((π + ((0:ℂ).im - π*α) : ℝ)) : Circ) - p.1) : ℂ) :=
          (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (by fun_prop))).measurable
        exact ((Real.continuous_sinh.comp (by fun_prop)).measurable).div
          ((((Real.continuous_cosh.comp (by fun_prop)).measurable).sub (Complex.measurable_re.comp m1)).const_mul 2)
      have h4 := integral_map (μ := mC (cylT α (J:ℕ∞) (rhoE J α b z) (tauE J α b z))) (φ := fun p : Circ × ℝ => (p.1, -p.2))
        (by fun_prop) hk.aestronglyMeasurable
      rw [hs] at h4
      have h5 : ∀ p : Circ × ℝ, kH (((π + ((0:ℂ).im - π*α) : ℝ) : Circ) - p.1) ((0:ℂ).re - -p.2) =
          -kH (((π + ((0:ℂ).im - π*α) : ℝ) : Circ) - p.1) ((0:ℂ).re - p.2) := fun p => by
        rw [← kH_odd]; congr 1; rw [Complex.zero_re]; ring
      simp only [h5, integral_neg] at h4
      linarith
    rw [h2, h3, sub_zero]
  rcases (dF.analyticOnNhd hU).is_constant_or_isOpen hUc with ⟨w, hw⟩ | ho
  · have h1 := hw ζ hζ
    have h2 := hw 0 h00
    have h3 : w = 0 := Complex.ext (by rw [← h2, re0, Complex.zero_re]) (by rw [← h2, im0 0 h00, Complex.zero_im])
    rw [h3] at h1
    exact sub_eq_zero.1 h1
  · exfalso
    have h1 := ho _ subset_rfl hU
    obtain ⟨ε, h2, h3⟩ := Metric.isOpen_iff.1 h1 (F 0 - G 0) ⟨0, h00, rfl⟩
    have h4 : F 0 - G 0 + ((ε/2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (F 0 - G 0) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨ξ, h5, h6⟩ := h3 h4
    have h7 := congrArg Complex.im h6
    beta_reduce at h7
    rw [im0 ξ h5, Complex.add_im, im0 0 h00] at h7
    simp at h7
    linarith

end Main

#print axioms cothK_holo
#print axioms calP_holo
#print axioms grad_strings
end XXZ.AnnalsGibbs.TBA.Ang
end
