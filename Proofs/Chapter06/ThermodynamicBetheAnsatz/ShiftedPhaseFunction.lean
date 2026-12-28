import AnnalsGibbs.ClaudeTBAPsi
import AnnalsGibbs.ClaudeTBAXiP
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
The first equality of (6.1) (13b_precision.tex:14-75): the limit of 𝔇Ψ_U = (πrL)⁻¹ ∂_y log|Ψ_U| on a real interval.

Ψ_U is a product of functions F_ij of (eq:finite) and of edge factors h_i of (eq:edge):

  F_{0,u} F_{-v,u+v} F_{u+1,u+v+1}/(h_u h_{u+v} F_{-v,0})  for an ordinary row of the easy plane,
  ω_* F_{0,u}/F_{u,s}                                      for the terminal pair,
  F_{0,j} F_{-1,j+1} h_{j+1}/(h_j h_{j+1} h_{-1})          for Δ ≥ 1, that is u = j and v = 1.

In the first and third case the indices are shifted by v, so that they are natural numbers.  Such a shift does not change Ψ_U,
see `PsiO_shift`.

Assumptions: (3.15) in measure for the product of the law and area (`LimitABp`, `LimitAB`), convergence of the density of the
roots in probability, for Δ < 1 their invariance under complex conjugation, and `ZeroFree`: with probability tending to one the
functions F_ij in Ψ_U are holomorphic and have no zeros on a fixed rectangle about the interval.  Convergence in measure does not
exclude single zeros, so the last assumption does not follow from (3.15).  In the paper the functions F_ij are eigenvalues of
transfer matrices, and the absence of zeros follows from the estimate p_D = 1 + O(e^{-γL}) for the finite chain
(04_inversion.tex:161-168), see `ne_of_p`.

Proof: along a sequence of samples (rL)⁻¹ log|F_ij| converges almost everywhere, and its positive part is bounded in mean on
discs.  For harmonic functions this gives uniform convergence of the derivatives on compact sets (`nlim_of_ae`).  The normal
derivative of the limit is the combination of S_A, S_c, a_j and X in (6.1), and the second equality is proved in `ClaudeTBAPsi`.

Main results: `DPsi_ordinary`, `DPsi_terminal`, `DPsi_isotropic`, `DPsi_easyAxis`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Har
open Seg

/-! ### Harmonic functions -/

/-- The mean value property over a disc. -/
theorem area_mean {h : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hh : HarmonicOnNhd h (closedBall c R)) :
    ∫ w in closedBall c R, h w = π * R^2 * h c := by
  have hπ := Real.pi_pos
  have hc : ContinuousOn h (closedBall c R) := hh.continuousOn
  have h1 : ∫ w in closedBall c R, h w = ∫ w : ℂ, (closedBall c R).indicator h (c + w) := by
    rw [← integral_indicator measurableSet_closedBall, integral_add_left_eq_self (fun w => (closedBall c R).indicator h w) c]
  let g : ℝ × ℝ → ℝ := fun p => p.1 * h (circleMap c p.1 p.2)
  have hmem : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 R → circleMap c p.1 p.2 ∈ closedBall c R := fun p hp => by
    rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hp.1]; exact hp.2
  have h2 : ∫ p in polarCoord.target, p.1 • (closedBall c R).indicator h (c + Complex.polarCoord.symm p) =
      ∫ p in Ioc 0 R ×ˢ Ioo (-π) π, g p := by
    have e1 : ∀ p : ℝ × ℝ, c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := fun p => by
      rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]; push_cast; ring
    have e2 : (Ioc 0 R ×ˢ Ioo (-π) π : Set (ℝ × ℝ)) = polarCoord.target ∩ {p : ℝ × ℝ | p.1 ≤ R} := by
      ext p; simp only [polarCoord, mem_prod, mem_Ioc, mem_Ioo, mem_inter_iff, mem_Ioi]; tauto
    rw [e2, ← setIntegral_indicator (measurableSet_le measurable_fst measurable_const)]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hp0 : 0 < p.1 := hp.1
    rw [e1]
    by_cases hR' : p.1 ≤ R
    · rw [indicator_of_mem (hmem p ⟨hp0.le, hR'⟩), indicator_of_mem (by exact hR')]; rfl
    · rw [indicator_of_notMem (by
        rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hp0]; exact hR'),
        indicator_of_notMem (by exact hR'), smul_zero]
  have hg : ContinuousOn g (Icc 0 R ×ˢ Icc (-π) π) := by
    refine continuousOn_fst.mul (hc.comp (Continuous.continuousOn ?_) fun p hp => hmem p hp.1)
    unfold circleMap; fun_prop
  have hi : IntegrableOn g (Ioc 0 R ×ˢ Ioo (-π) π) :=
    (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [h1, ← Complex.integral_comp_polarCoord_symm, h2]
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod g hi]
  have h3 : ∀ r ∈ Ioc 0 R, ∫ θ in Ioo (-π) π, g (r, θ) = r * (2 * π * h c) := fun r hr => by
    have a1 : ∫ θ in Ioo (-π) π, g (r, θ) = r * ∫ θ in (-π)..π, h (circleMap c r θ) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    have a2 := (hh.mono (closedBall_subset_closedBall (by rw [abs_of_pos hr.1]; exact hr.2) :
      closedBall c |r| ⊆ closedBall c R)).circleAverage_eq
    rw [Real.circleAverage_eq_integral_add (-π), intervalIntegral.integral_comp_add_right (fun θ => h (circleMap c r θ)),
      zero_add, show 2 * π + -π = π by ring, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by positivity)] at a2
    rw [a1, a2]
  rw [setIntegral_congr_fun measurableSet_Ioc h3, integral_mul_const, ← intervalIntegral.integral_of_le hR.le, integral_id]
  ring

theorem hasDerivAt_line {F : ℂ → ℂ} {c : ℂ} (hF : DifferentiableAt ℂ F c) :
    HasDerivAt (fun y : ℝ => (F (c + y * Complex.I)).re) ((deriv F c * Complex.I).re) 0 := by
  have h1 : HasDerivAt (fun y : ℝ => c + (y:ℂ) * Complex.I) Complex.I 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const Complex.I).const_add c
    simpa using this
  have h2 : HasDerivAt F (deriv F c) (c + ((0:ℝ):ℂ) * Complex.I) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]; exact hF.hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h2.comp (0:ℝ) h1)

/-- A harmonic function bounded by m on a disc of radius ρ has a normal derivative at most 8m/ρ at the centre. -/
theorem deriv_small {h : ℂ → ℝ} {c : ℂ} {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hh : HarmonicOnNhd h (ball c ρ))
    (hb : ∀ w ∈ ball c ρ, |h w| ≤ m) : |deriv (fun y : ℝ => h (c + y * Complex.I)) 0| ≤ 8 * m / ρ := by
  obtain ⟨F, hF, he⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have hc : c ∈ ball c ρ := mem_ball_self hρ
  have hz : ∀ z ∈ ball (0:ℂ) ρ, c + z ∈ ball c ρ := fun z hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hz
  let f : ℂ → ℂ := fun z => F (c + z) - F c
  have hf : DifferentiableOn ℂ f (ball 0 ρ) := fun z h1 =>
    ((((hF _ (hz z h1)).differentiableAt).comp z
      (by fun_prop : DifferentiableAt ℂ (fun z => c + z) z)).sub_const _).differentiableWithinAt
  have f0 : f 0 = 0 := by simp [f]
  have f1 : MapsTo f (ball 0 ρ) {z | z.re ≤ 2 * m} := fun z h1 => by
    have a1 := he (hz z h1)
    have a2 := he hc
    beta_reduce at a1 a2
    change (F (c + z) - F c).re ≤ 2 * m
    rw [Complex.sub_re, a1, a2]
    linarith [(abs_le.1 (hb _ (hz z h1))).2, (abs_le.1 (hb _ hc)).1]
  have f2 : ∀ z : ℂ, ‖z‖ ≤ ρ/2 → ‖f z‖ ≤ 4 * m := fun z h1 => by
    refine (Complex.borelCaratheodory_zero (by linarith) hf f1 hρ (mem_ball_zero_iff.2 (by linarith)) f0).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg z]
  have f3 : ‖deriv f 0‖ ≤ 4 * m / (ρ/2) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hρ) ?_ fun z h1 => f2 z (mem_sphere_zero_iff_norm.1 h1).le
    refine (hf.mono ?_).diffContOnCl
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have f4 : deriv f 0 = deriv F c := by
    have a1 : HasDerivAt F (deriv F c) (c + 0) := by rw [add_zero]; exact (hF _ hc).differentiableAt.hasDerivAt
    exact ((a1.comp_const_add c 0).sub_const _).deriv
  have h5 : (fun y : ℝ => h (c + y * Complex.I)) =ᶠ[𝓝 0] fun y : ℝ => (F (c + y * Complex.I)).re := by
    have a1 : Tendsto (fun y : ℝ => c + (y:ℂ) * Complex.I) (𝓝 0) (𝓝 c) := by
      have : Continuous fun y : ℝ => c + (y:ℂ) * Complex.I := by fun_prop
      simpa using this.tendsto 0
    exact (a1.eventually (isOpen_ball.mem_nhds hc)).mono fun y hy => (he hy).symm
  rw [h5.deriv_eq, (hasDerivAt_line (hF _ hc).differentiableAt).deriv]
  calc |(deriv F c * Complex.I).re| ≤ ‖deriv F c * Complex.I‖ := Complex.abs_re_le_norm _
    _ = ‖deriv f 0‖ := by rw [norm_mul, Complex.norm_I, mul_one, f4]
    _ ≤ 4 * m / (ρ/2) := f3
    _ = 8 * m / ρ := by field_simp; ring

theorem harmonic_line {h : ℂ → ℝ} {c : ℂ} (hh : HarmonicAt h c) : DifferentiableAt ℝ (fun y : ℝ => h (c + y * Complex.I)) 0 := by
  have h1 : DifferentiableAt ℝ h (c + ((0:ℝ):ℂ) * Complex.I) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]; exact hh.1.differentiableAt two_ne_zero
  exact h1.comp (0:ℝ) (by fun_prop : DifferentiableAt ℝ (fun y : ℝ => c + (y:ℂ) * Complex.I) 0)

theorem harmonic_lg {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (h0 : ∀ w ∈ U, f w ≠ 0) (N : ℝ) :
    HarmonicOnNhd (fun w => lg N (f w)) U := fun w hw => by
  have h1 := (((hf.analyticAt (hU.mem_nhds hw)).harmonicAt_log_norm (h0 w hw)).const_smul (c := N⁻¹))
  refine (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 h1
  simp only [Pi.smul_apply, smul_eq_mul, lg]
  rw [div_eq_inv_mul]

/-- The functions f_k are holomorphic and zero-free on U and the normal derivatives of N_k⁻¹ log|f_k| converge to that of ψ,
uniformly on compact subsets of U. -/
structure NLim (U : Set ℂ) (N : ℕ → ℝ) (f : ℕ → ℂ → ℂ) (ψ : ℂ → ℝ) : Prop where
  ne : ∀ k, ∀ w ∈ U, f k w ≠ 0
  hol : ∀ k, DifferentiableOn ℂ (f k) U
  har : HarmonicOnNhd ψ U
  lim : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ w ∈ K,
    |deriv (fun y : ℝ => lg (N k) (f k (w + y * Complex.I))) 0 - deriv (fun y : ℝ => ψ (w + y * Complex.I)) 0| < ε

section NLim
variable {U : Set ℂ} {N : ℕ → ℝ} {f g : ℕ → ℂ → ℂ} {ψ χ : ℂ → ℝ}

theorem NLim.diff (h : NLim U N f ψ) (hU : IsOpen U) (k : ℕ) {w : ℂ} (hw : w ∈ U) :
    DifferentiableAt ℝ (fun y : ℝ => lg (N k) (f k (w + y * Complex.I))) 0 :=
  harmonic_line (harmonic_lg hU (h.hol k) (h.ne k) (N k) w hw)

theorem line_mem (hU : IsOpen U) {w : ℂ} (hw : w ∈ U) : ∀ᶠ y : ℝ in 𝓝 0, w + y * Complex.I ∈ U := by
  have a1 : Tendsto (fun y : ℝ => w + (y:ℂ) * Complex.I) (𝓝 0) (𝓝 w) := by
    have : Continuous fun y : ℝ => w + (y:ℂ) * Complex.I := by fun_prop
    simpa using this.tendsto 0
  exact a1.eventually (hU.mem_nhds hw)

theorem NLim.mul (h : NLim U N f ψ) (h' : NLim U N g χ) (hU : IsOpen U) :
    NLim U N (fun k w => f k w * g k w) fun w => ψ w + χ w := by
  refine ⟨fun k w hw => mul_ne_zero (h.ne k w hw) (h'.ne k w hw), fun k => (h.hol k).mul (h'.hol k),
    h.har.add h'.har, fun K hK hKU ε hε => ?_⟩
  filter_upwards [h.lim K hK hKU (ε/2) (half_pos hε), h'.lim K hK hKU (ε/2) (half_pos hε)] with k a1 a2 w hw
  have hw' := hKU hw
  have e1 : (fun y : ℝ => lg (N k) (f k (w + y * Complex.I) * g k (w + y * Complex.I))) =ᶠ[𝓝 0]
      fun y : ℝ => lg (N k) (f k (w + y * Complex.I)) + lg (N k) (g k (w + y * Complex.I)) :=
    (line_mem hU hw').mono fun y hy => lg_mul (h.ne k _ hy) (h'.ne k _ hy)
  rw [e1.deriv_eq, deriv_fun_add (h.diff hU k hw') (h'.diff hU k hw'),
    deriv_fun_add (harmonic_line (h.har w hw')) (harmonic_line (h'.har w hw'))]
  have b1 := abs_lt.1 (a1 w hw)
  have b2 := abs_lt.1 (a2 w hw)
  rw [abs_lt]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

theorem NLim.div (h : NLim U N f ψ) (h' : NLim U N g χ) (hU : IsOpen U) :
    NLim U N (fun k w => f k w / g k w) fun w => ψ w - χ w := by
  refine ⟨fun k w hw => div_ne_zero (h.ne k w hw) (h'.ne k w hw), fun k => (h.hol k).div (h'.hol k) (h'.ne k),
    h.har.sub h'.har, fun K hK hKU ε hε => ?_⟩
  filter_upwards [h.lim K hK hKU (ε/2) (half_pos hε), h'.lim K hK hKU (ε/2) (half_pos hε)] with k a1 a2 w hw
  have hw' := hKU hw
  have e1 : (fun y : ℝ => lg (N k) (f k (w + y * Complex.I) / g k (w + y * Complex.I))) =ᶠ[𝓝 0]
      fun y : ℝ => lg (N k) (f k (w + y * Complex.I)) - lg (N k) (g k (w + y * Complex.I)) :=
    (line_mem hU hw').mono fun y hy => lg_div (h.ne k _ hy) (h'.ne k _ hy)
  rw [e1.deriv_eq, deriv_fun_sub (h.diff hU k hw') (h'.diff hU k hw'),
    deriv_fun_sub (harmonic_line (h.har w hw')) (harmonic_line (h'.har w hw'))]
  have b1 := abs_lt.1 (a1 w hw)
  have b2 := abs_lt.1 (a2 w hw)
  rw [abs_lt]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- Harmonic functions u_k ≤ M on a disc converge in mean if they converge almost everywhere there and at the centre. -/
theorem mean_small {h : ℕ → ℂ → ℝ} {p : ℂ} {R M : ℝ} (hR : 0 < R) (hh : ∀ k, HarmonicOnNhd (h k) (closedBall p R))
    (hM : ∀ k, ∀ w ∈ closedBall p R, h k w ≤ M) (hp : Tendsto (fun k => h k p) atTop (𝓝 0))
    (hae : ∀ᵐ w, w ∈ closedBall p R → Tendsto (fun k => h k w) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ w in closedBall p R, |h k w|) atTop (𝓝 0) := by
  have hc : ∀ k, ContinuousOn (h k) (closedBall p R) := fun k => (hh k).continuousOn
  have hi : ∀ k, IntegrableOn (h k) (closedBall p R) := fun k => (hc k).integrableOn_compact (isCompact_closedBall p R)
  have hc' : ∀ k, ContinuousOn (fun w => max (h k w) 0) (closedBall p R) := fun k => (hc k).sup continuousOn_const
  have hi' : ∀ k, IntegrableOn (fun w => max (h k w) 0) (closedBall p R) := fun k =>
    (hc' k).integrableOn_compact (isCompact_closedBall p R)
  have h1 : Tendsto (fun k => ∫ w in closedBall p R, max (h k w) 0) atTop (𝓝 0) := by
    have h2 := tendsto_integral_of_dominated_convergence (μ := volume.restrict (closedBall p R)) (F := fun k w => max (h k w) 0)
      (f := fun _ => 0) (fun _ => max M 0) (fun k => (hi' k).aestronglyMeasurable)
      (integrableOn_const (isCompact_closedBall p R).measure_lt_top.ne)
      (fun k => (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun w hw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact max_le_max (hM k w hw) le_rfl))
      ((ae_restrict_iff' measurableSet_closedBall).2 (hae.mono fun w hw h3 => by
        have := (hw h3).max (tendsto_const_nhds (x := (0:ℝ)))
        rwa [max_self] at this))
    simpa using h2
  have h3 : ∀ k, ∫ w in closedBall p R, |h k w| = 2 * (∫ w in closedBall p R, max (h k w) 0) - π * R^2 * h k p := fun k => by
    rw [← area_mean hR (hh k), ← integral_const_mul, ← integral_sub ((hi' k).const_mul 2) (hi k)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    beta_reduce
    rcases le_total 0 (h k w) with h4 | h4
    · rw [abs_of_nonneg h4, max_eq_left h4]; ring
    · rw [abs_of_nonpos h4, max_eq_right h4]; ring
  have h5 := (h1.const_mul 2).sub (hp.const_mul (π * R^2))
  rw [mul_zero, mul_zero, sub_zero] at h5
  exact h5.congr fun k => (h3 k).symm

theorem ofReal_mean_le {u : ℂ → ℝ} {S : Set ℂ} (hu : IntegrableOn u S) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∫⁻ w in S, ENNReal.ofReal (u w) ≤ C) : ∫ w in S, u w ≤ C.toReal := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hC h)

/-- Convergence almost everywhere of the normalized logarithms of holomorphic zero-free functions to a harmonic function, with
bounds of their positive parts in mean, implies uniform convergence of the normal derivatives on compact sets. -/
theorem nlim_of_ae (hU : IsOpen U) (ne : ∀ k, ∀ w ∈ U, f k w ≠ 0) (hol : ∀ k, DifferentiableOn ℂ (f k) U)
    (har : HarmonicOnNhd ψ U)
    (hae : ∀ᵐ w, w ∈ U → Tendsto (fun k => lg (N k) (f k w)) atTop (𝓝 (ψ w)))
    (hbd : ∀ (c : ℂ) (R : ℝ), R ≤ 1 → closedBall c R ⊆ U →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, ∫⁻ w in closedBall c R, ENNReal.ofReal (lg (N k) (f k w)) ≤ C) : NLim U N f ψ := by
  refine ⟨ne, hol, har, fun K hK hKU ε hε => ?_⟩
  have hu : ∀ k, HarmonicOnNhd (fun w => lg (N k) (f k w)) U := fun k => harmonic_lg hU (hol k) (ne k) (N k)
  refine hK.induction_on (p := fun S => ∀ᶠ k in atTop, ∀ w ∈ S, |deriv (fun y : ℝ => lg (N k) (f k (w + y * Complex.I))) 0 -
    deriv (fun y : ℝ => ψ (w + y * Complex.I)) 0| < ε) (Eventually.of_forall fun k w hw => absurd hw (notMem_empty w))
    (fun s t hst h => h.mono fun k hk w hw => hk w (hst hw)) (fun s t h1 h2 => (h1.and h2).mono fun k hk w hw =>
      hw.elim (hk.1 w) (hk.2 w)) fun x hx => ?_
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x (hKU hx)
  obtain ⟨R, hR, hR1, hR2⟩ : ∃ R : ℝ, 0 < R ∧ 4 * R < r ∧ 4 * R ≤ 1 :=
    ⟨min (r/8) (1/8), lt_min (by linarith) (by norm_num), by linarith [min_le_left (r/8) (1/8)],
      by linarith [min_le_right (r/8) (1/8)]⟩
  obtain ⟨p, hp1, hp2⟩ := (Measure.dense_of_ae hae).exists_mem_open (isOpen_ball (x := x) (ε := R/8))
    ⟨x, mem_ball_self (by linarith)⟩
  have hB : ∀ {q : ℂ} {s : ℝ}, dist q p ≤ R → s ≤ R → closedBall q s ⊆ closedBall p (2*R) := fun {q s} h1 h2 =>
    closedBall_subset_closedBall' (by linarith)
  have hBU : closedBall p (2*R) ⊆ U := (closedBall_subset_ball' (by linarith [mem_ball.1 hp2])).trans hrU
  have hpU : p ∈ U := hBU (mem_closedBall_self (by linarith))
  obtain ⟨C, hC, hC'⟩ := hbd p (2*R) (by linarith) hBU
  have hB1 : closedBall p R ⊆ closedBall p (2*R) := hB (by rw [dist_self]; linarith) le_rfl
  -- the upper bound
  have b1 : ∀ k, ∀ w ∈ closedBall p R, lg (N k) (f k w) ≤ C.toReal / (π * R^2) := fun k w hw => by
    have a1 := hB (mem_closedBall.1 hw) le_rfl
    have a2 := (hu k).mono (a1.trans hBU)
    rw [le_div_iff₀ (by positivity), mul_comm, ← area_mean hR a2]
    exact ofReal_mean_le (a2.continuousOn.integrableOn_compact (isCompact_closedBall w R)) hC
      ((lintegral_mono_set a1).trans (hC' k))
  obtain ⟨S, hS⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn ((har.mono (hB1.trans hBU)).continuousOn)
  let h : ℕ → ℂ → ℝ := fun k w => lg (N k) (f k w) - ψ w
  have hh : ∀ k, HarmonicOnNhd (h k) U := fun k => (hu k).sub har
  have m1 := mean_small (h := h) (M := C.toReal / (π * R^2) + S) hR (fun k => (hh k).mono (hB1.trans hBU))
    (fun k w hw => by
      have a1 := b1 k w hw
      have a2 := (abs_le.1 (hS w hw)).1
      change lg (N k) (f k w) - ψ w ≤ _
      linarith)
    (by have := (hp1 hpU).sub_const (ψ p); rwa [sub_self] at this)
    (hae.mono fun w h1 hw => by have := (h1 (hBU (hB1 hw))).sub_const (ψ w); rwa [sub_self] at this)
  have hπ := Real.pi_pos
  have hm0 : 0 < ε * R / 64 := by positivity
  refine ⟨ball x (R/8), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by linarith)), ?_⟩
  filter_upwards [m1.eventually (gt_mem_nhds (show 0 < ε * R / 64 * (π * (R/2)^2) by positivity))] with k hk w hw
  have hwp : dist w p < R/4 := by
    have a1 := dist_triangle w x p
    have a2 : dist x p < R/8 := by rw [dist_comm]; exact mem_ball.1 hp2
    linarith [mem_ball.1 hw]
  have hwU : w ∈ U := hBU (hB1 (mem_closedBall.2 (by linarith)))
  have c1 : ∀ v ∈ ball w (R/4), |h k v| ≤ ε * R / 64 := fun v hv => by
    have a0 : dist v p ≤ R/2 := by linarith [dist_triangle v w p, mem_ball.1 hv]
    have a1 : closedBall v (R/2) ⊆ closedBall p R := closedBall_subset_closedBall' (by linarith)
    have a2 : HarmonicOnNhd (h k) (closedBall v (R/2)) := (hh k).mono (a1.trans (hB1.trans hBU))
    have a3 := area_mean (half_pos hR) a2
    have a4 : IntegrableOn (fun w => |h k w|) (closedBall p R) :=
      (((hh k).mono (hB1.trans hBU)).continuousOn.abs).integrableOn_compact (isCompact_closedBall p R)
    have a5 : |π * (R/2)^2 * h k v| ≤ ∫ w in closedBall p R, |h k w| := by
      rw [← a3]
      exact (abs_integral_le_integral_abs).trans
        (setIntegral_mono_set a4 (Eventually.of_forall fun w => abs_nonneg _) (Eventually.of_forall a1))
    rw [abs_mul, abs_of_pos (by positivity)] at a5
    have a6 : 0 < π * (R/2)^2 := by positivity
    by_contra a7
    have a8 := mul_lt_mul_of_pos_left (not_le.1 a7) a6
    linarith
  have c2 := deriv_small (by linarith) hm0 ((hh k).mono (fun v hv => hBU (hB1 (mem_closedBall.2 (by
    linarith [dist_triangle v w p, mem_ball.1 hv]))))) c1
  have c3 : deriv (fun y : ℝ => h k (w + y * Complex.I)) 0 = deriv (fun y : ℝ => lg (N k) (f k (w + y * Complex.I))) 0 -
      deriv (fun y : ℝ => ψ (w + y * Complex.I)) 0 := deriv_fun_sub (harmonic_line (hu k w hwU)) (harmonic_line (har w hwU))
  rw [← c3]
  refine c2.trans_lt ?_
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end NLim

/-! ### Potentials are bounded in mean on discs -/

open Lim Axis
open scoped LogQuad

section Mean
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {lam : Measure X} [IsFiniteMeasure lam]
  {k : X → Y → ℝ} {kr : ℕ → X → Y → ℝ} {η : ℕ → ℝ≥0∞} {B : ℕ → ℝ}

theorem pot_mean (hk : Measurable fun p : X × Y => k p.1 p.2) (hkr : ∀ n, Measurable fun p : X × Y => kr n p.1 p.2)
    (hb : ∀ n, ∀ᵐ x ∂lam, ∀ p, |kr n x p| ≤ B n) (he : ∀ n p, ∫⁻ x, ENNReal.ofReal |k x p - kr n x p| ∂lam ≤ η n)
    (hn : ∀ n, η n ≠ ⊤) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ν : Measure Y) [IsFiniteMeasure ν],
      ∫⁻ x, ENNReal.ofReal |∫ p, k x p ∂ν| ∂lam ≤ C * ν univ := by
  refine ⟨η 0 + ENNReal.ofReal (B 0) * lam univ,
    ENNReal.add_ne_top.2 ⟨hn 0, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩, fun ν _ => ?_⟩
  have h1 := (pot_err hk hkr hb he (hn 0) ν).2
  have m1 : Measurable fun x => ENNReal.ofReal |∫ p, k x p ∂ν - ∫ p, kr 0 x p ∂ν| :=
    (continuous_abs.measurable.comp ((meas_pot hk ν).sub (meas_pot (hkr 0) ν))).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal |∫ p, k x p ∂ν| ∂lam
      ≤ ∫⁻ x, (ENNReal.ofReal |∫ p, k x p ∂ν - ∫ p, kr 0 x p ∂ν| + ENNReal.ofReal (B 0) * ν univ) ∂lam := by
        refine lintegral_mono_ae ((hb 0).mono fun x hx => ?_)
        have a1 : |∫ p, kr 0 x p ∂ν| ≤ B 0 * ν.real univ := by
          have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun p => kr 0 x p) (C := B 0)
            (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hx p)
          rwa [Real.norm_eq_abs] at this
        have a2 : |∫ p, k x p ∂ν| ≤ |∫ p, k x p ∂ν - ∫ p, kr 0 x p ∂ν| + B 0 * ν.real univ := by
          have := abs_sub_abs_le_abs_sub (∫ p, k x p ∂ν) (∫ p, kr 0 x p ∂ν)
          linarith
        refine (ENNReal.ofReal_le_ofReal a2).trans (ENNReal.ofReal_add_le.trans_eq ?_)
        rw [ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal]
    _ ≤ (η 0 + ENNReal.ofReal (B 0) * lam univ) * ν univ := by
        rw [lintegral_add_left m1, lintegral_const, add_mul]
        exact add_le_add h1 (le_of_eq (by ring))

end Mean

theorem VC_mean (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (μ : Measure Cyl) [IsFiniteMeasure μ],
    ∫⁻ q, ENNReal.ofReal |VC μ q.1 q.2| ∂(boxC R) ≤ C * μ univ := by
  obtain ⟨C, hC, h1⟩ := pot_mean (lam := boxC R) (k := kC0) (kr := kCr) (kC_meas LogQuad.measurable_ker)
    (fun n => kC_meas (kerR_meas (eps n))) (kCr_bound R) (kC_err R) (etaC_ne R)
  refine ⟨C, hC, fun μ _ => le_trans (le_of_eq (lintegral_congr_ae ?_)) (h1 μ)⟩
  filter_upwards [VC_ae μ R] with q hq
  rw [hq]

theorem VL_mean (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ],
    ∫⁻ q, ENNReal.ofReal |VL μ q.1 q.2| ∂(box R) ≤ C * μ univ :=
  pot_mean (lam := box R) (k := kL0) (kr := kLr) kL0_meas kLr_meas (kLr_bound R) (kL_err R) (etaL_ne R)

/-- The functions W_k are bounded in mean on every disc of radius one, uniformly in k. -/
def LB (W : ℕ → ℂ → ℝ) : Prop := ∀ c : ℂ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, ∫⁻ w in closedBall c 1, ENNReal.ofReal |W k w| ≤ C

theorem ball_rect (c : ℂ) :
    closedBall c 1 ⊆ Complex.measurableEquivRealProd ⁻¹' (Icc (c.re - 1) (c.re + 1) ×ˢ Icc (c.im - 1) (c.im + 1)) := by
  intro w hw
  have h1 : ‖w - c‖ ≤ 1 := by rw [← dist_eq_norm]; exact hw
  have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans h1)
  have h3 := abs_le.1 ((Complex.abs_im_le_norm _).trans h1)
  rw [Complex.sub_re] at h2
  rw [Complex.sub_im] at h3
  exact ⟨⟨by change c.re - 1 ≤ w.re; linarith, by change w.re ≤ c.re + 1; linarith⟩,
    ⟨by change c.im - 1 ≤ w.im; linarith, by change w.im ≤ c.im + 1; linarith⟩⟩

theorem ball_lint (c : ℂ) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in closedBall c 1, g (w.re, w.im) ≤ ∫⁻ p in Icc (c.re - 1) (c.re + 1) ×ˢ Icc (c.im - 1) (c.im + 1), g p := by
  rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage (measurableSet_Icc.prod measurableSet_Icc) hg]
  exact lintegral_mono_set (ball_rect c)

theorem cyl_lint {G : Circ × ℝ → ℝ≥0∞} (hG : Measurable G) (a b : ℝ) {R : ℝ} (hR : |b| + 1 ≤ R) :
    ∫⁻ y in Icc (b - 1) (b + 1), ∫⁻ s in Icc (a - 1) (a + 1), G ((s : Circ), y) ≤ ∫⁻ q, G q ∂(boxC R) := by
  have hπ := Real.two_le_pi
  unfold boxC
  rw [lintegral_prod_symm' _ hG]
  refine le_trans (lintegral_mono fun y => ?_) (lintegral_mono_set fun y hy => ?_)
  · rw [← AddCircle.lintegral_preimage (2*π) (a - π) fun θ => G (θ, y)]
    exact lintegral_mono_set fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have := abs_le.1 (le_refl |b|)
    exact ⟨by linarith [hy.1, this.1], by linarith [hy.2, this.2]⟩

theorem mass_bdd {X : Type*} [MeasurableSpace X] {m : ℕ → Measure X} [∀ k, IsFiniteMeasure (m k)] {ν : ℝ}
    (hm : Tendsto (fun k => (m k).real univ) atTop (𝓝 ν)) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, m k univ ≤ C := by
  obtain ⟨C, hC⟩ := hm.bddAbove_range
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun k => ?_⟩
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hC (mem_range_self k))

theorem LB_plane {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)] {ν : ℝ}
    (hm : Tendsto (fun k => (m k).real univ) atTop (𝓝 ν)) : LB fun k w => VC (m k) ((w.im : ℝ) : Circ) w.re := fun c => by
  obtain ⟨C, hC, h1⟩ := VC_mean (|c.re| + 1)
  obtain ⟨C', hC', h2⟩ := mass_bdd hm
  refine ⟨C * C', ENNReal.mul_ne_top hC hC', fun k => ?_⟩
  have m1 : Measurable fun q : Circ × ℝ => ENNReal.ofReal |VC (m k) q.1 q.2| :=
    (continuous_abs.measurable.comp (Lim.VC_meas (m k))).ennreal_ofReal
  have m2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal |VC (m k) ((p.2 : ℝ) : Circ) p.1| :=
    m1.comp (g := fun q : Circ × ℝ => ENNReal.ofReal |VC (m k) q.1 q.2|) (f := fun p : ℝ × ℝ => (((p.2 : ℝ) : Circ), p.1))
      ((AddCircle.measurable_mk'.comp measurable_snd).prodMk measurable_fst)
  refine (ball_lint c m2).trans (le_trans ?_ ((h1 (m k)).trans (mul_le_mul_right (h2 k) C)))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ m2.aemeasurable]
  exact cyl_lint m1 c.im c.re le_rfl

theorem LB_circ {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)] {ν : ℝ}
    (hm : Tendsto (fun k => (m k).real univ) atTop (𝓝 ν)) : LB fun k w => VC (m k) ((w.re : ℝ) : Circ) w.im := fun c => by
  obtain ⟨C, hC, h1⟩ := VC_mean (|c.im| + 1)
  obtain ⟨C', hC', h2⟩ := mass_bdd hm
  refine ⟨C * C', ENNReal.mul_ne_top hC hC', fun k => ?_⟩
  have m1 : Measurable fun q : Circ × ℝ => ENNReal.ofReal |VC (m k) q.1 q.2| :=
    (continuous_abs.measurable.comp (Lim.VC_meas (m k))).ennreal_ofReal
  have m2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal |VC (m k) ((p.1 : ℝ) : Circ) p.2| :=
    m1.comp (g := fun q : Circ × ℝ => ENNReal.ofReal |VC (m k) q.1 q.2|) (f := fun p : ℝ × ℝ => (((p.1 : ℝ) : Circ), p.2))
      ((AddCircle.measurable_mk'.comp measurable_fst).prodMk measurable_snd)
  refine (ball_lint c m2).trans (le_trans ?_ ((h1 (m k)).trans (mul_le_mul_right (h2 k) C)))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ m2.aemeasurable]
  exact cyl_lint m1 c.re c.im le_rfl

theorem LB_line {m : ℕ → Measure (OnePoint ℂ)} [∀ k, IsFiniteMeasure (m k)] {ν : ℝ}
    (hm : Tendsto (fun k => (m k).real univ) atTop (𝓝 ν)) : LB fun k w => VL (m k) w.re w.im := fun c => by
  obtain ⟨C, hC, h1⟩ := VL_mean (|c.re| + |c.im| + 1)
  obtain ⟨C', hC', h2⟩ := mass_bdd hm
  refine ⟨C * C', ENNReal.mul_ne_top hC hC', fun k => ?_⟩
  have m2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal |VL (m k) p.1 p.2| :=
    (continuous_abs.measurable.comp (VL_meas (m k))).ennreal_ofReal
  refine (ball_lint c m2).trans (le_trans ?_ ((h1 (m k)).trans (mul_le_mul_right (h2 k) C)))
  unfold box
  rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have a1 := abs_le.1 (le_refl |c.re|)
  have a2 := abs_le.1 (le_refl |c.im|)
  have a3 := abs_nonneg c.re
  have a4 := abs_nonneg c.im
  exact lintegral_mono_set (prod_mono (fun x hx => ⟨by linarith [hx.1, a1.1], by linarith [hx.2, a1.2]⟩)
    fun x hx => ⟨by linarith [hx.1, a2.1], by linarith [hx.2, a2.2]⟩)

/-! ### The fused products -/

/-- log|F_ij|/N ≤ log(j-i) + Σ_l (|V_i| + |V_j| + |log|h_l||/N + |V_l| + |V_{l+1}|) if log|Q_l|/N = V_l + κ. -/
theorem lg_Fu_le {N κ : ℝ} (hN : 1 ≤ N) {h q : ℕ → ℂ} {v : ℕ → ℝ} (hh : ∀ l, h l ≠ 0) (hq : ∀ l, q l ≠ 0 ∧ lg N (q l) = v l + κ)
    {i j : ℕ} (hij : i < j) : lg N (Fu h q i j) ≤ Real.log ((j - i : ℕ) : ℝ) +
      ∑ l ∈ Finset.Ico i j, (|v i| + |v j| + |lg N (h l)| + |v l| + |v (l+1)|) := by
  have hN0 : 0 < N := by linarith
  set S := ∑ l ∈ Finset.Ico i j, (|v i| + |v j| + |lg N (h l)| + |v l| + |v (l+1)|) with hS
  have hc : 1 ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - i)
  have h0 : ∀ l ∈ Finset.Ico i j, 0 ≤ |v i| + |v j| + |lg N (h l)| + |v l| + |v (l+1)| := fun l _ => by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg h0
  have hlog : 0 ≤ Real.log ((j - i : ℕ) : ℝ) := Real.log_nonneg hc
  by_cases hF : Fu h q i j = 0
  · rw [hF]; unfold lg; rw [norm_zero, Real.log_zero, zero_div]; linarith
  have h1 : ∀ l ∈ Finset.Ico i j, ‖q i * q j * Yr h q l‖ ≤ Real.exp (N * S) := fun l hl => by
    have a0 : q i * q j * Yr h q l ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hq i).1 (hq j).1) (div_ne_zero (hh l) (mul_ne_zero (hq l).1 (hq (l+1)).1))
    have a1 : lg N (q i * q j * Yr h q l) = v i + v j + lg N (h l) - v l - v (l+1) := by
      unfold Yr
      rw [lg_mul (mul_ne_zero (hq i).1 (hq j).1) (div_ne_zero (hh l) (mul_ne_zero (hq l).1 (hq (l+1)).1)),
        lg_mul (hq i).1 (hq j).1, lg_div (hh l) (mul_ne_zero (hq l).1 (hq (l+1)).1), lg_mul (hq l).1 (hq (l+1)).1,
        (hq i).2, (hq j).2, (hq l).2, (hq (l+1)).2]
      ring
    have a2 : lg N (q i * q j * Yr h q l) ≤ S := by
      rw [a1]
      refine le_trans ?_ (Finset.single_le_sum h0 hl)
      linarith [le_abs_self (v i), le_abs_self (v j), le_abs_self (lg N (h l)), neg_abs_le (v l), neg_abs_le (v (l+1))]
    unfold lg at a2
    rw [div_le_iff₀ hN0] at a2
    rw [← Real.log_le_iff_le_exp (norm_pos_iff.2 a0)]
    linarith
  have h2 : ‖Fu h q i j‖ ≤ ((j - i : ℕ) : ℝ) * Real.exp (N * S) := by
    unfold Fu
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans_eq ?_)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have h3 : Real.log ‖Fu h q i j‖ ≤ Real.log ((j - i : ℕ) : ℝ) + N * S := by
    refine (Real.log_le_log (norm_pos_iff.2 hF) h2).trans_eq ?_
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  unfold lg
  rw [div_le_iff₀ hN0]
  nlinarith

theorem ae_shiftC {P : ℂ → Prop} (h : ∀ᵐ w, P w) (a : ℂ) : ∀ᵐ w, P (w + a) :=
  (measurePreserving_add_right (volume : Measure ℂ) a).quasiMeasurePreserving.ae h

theorem lint_shift {g : ℂ → ℝ≥0∞} (hg : Measurable g) (c a : ℂ) :
    ∫⁻ w in closedBall c 1, g (w + a) = ∫⁻ w in closedBall (c + a) 1, g w := by
  rw [← (measurePreserving_add_right (volume : Measure ℂ) a).setLIntegral_comp_preimage measurableSet_closedBall hg,
    preimage_add_right_closedBall, add_sub_cancel_right]

/-- Let F_k be holomorphic and zero-free on U and equal to the fused sum F_ij wherever the Baxter polynomials at its vertices
do not vanish.  Convergence of the normalized logarithms almost everywhere on U then implies convergence of the normal
derivatives. -/
theorem nlim_fused {U : Set ℂ} (hU : IsOpen U) {N κ : ℕ → ℝ} (hN : ∀ k, 1 ≤ N k) {e : ℕ → ℕ → ℂ → ℂ} {Q : ℕ → ℂ → ℂ}
    {W : ℕ → ℂ → ℝ}
    {t : ℝ} (hW : ∀ k, Measurable (W k)) (hLB : LB W) (hQ : ∀ k, ∀ᵐ w, Q k w ≠ 0 ∧ lg (N k) (Q k w) = W k w + κ k)
    (he : ∀ l k, ∀ w ∈ U, e k l w ≠ 0)
    (heb : ∀ (l : ℕ) (c : ℂ) (R : ℝ), closedBall c R ⊆ U → ∃ M : ℝ, ∀ k, ∀ w ∈ closedBall c R, |lg (N k) (e k l w)| ≤ M)
    {i j : ℕ} (hij : i < j) {F : ℕ → ℂ → ℂ} (ne : ∀ k, ∀ w ∈ U, F k w ≠ 0) (hol : ∀ k, DifferentiableOn ℂ (F k) U)
    (hF : ∀ k, ∀ w ∈ U, (∀ l : ℕ, Q k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0) → F k w = fused (e k) (Q k) t i j w)
    {ψ : ℂ → ℝ} (har : HarmonicOnNhd ψ U)
    (hae : ∀ᵐ w, w ∈ U → Tendsto (fun k => lg (N k) (fused (e k) (Q k) t i j w)) atTop (𝓝 (ψ w))) : NLim U N F ψ := by
  have hQ' : ∀ᵐ w, ∀ l k : ℕ, Q k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 ∧
      lg (N k) (Q k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) = W k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) + κ k :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun k => ae_shiftC (hQ k) _
  refine nlim_of_ae hU ne hol har ?_ fun c R hR hcR => ?_
  · filter_upwards [hQ', hae] with w a1 a2 hw
    exact (a2 hw).congr fun k => by rw [hF k w hw fun l => (a1 l k).1]
  · choose M hM using fun l => heb l c R hcR
    choose C hC hC' using fun l : ℕ => hLB (c + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)
    let D : ℝ := Real.log ((j - i : ℕ) : ℝ) + ∑ l ∈ Finset.Ico i j, |M l|
    let n : ℕ := j - i
    refine ⟨ENNReal.ofReal D * volume (closedBall c R) + ENNReal.ofReal (4 * n) * ∑ l ∈ Finset.range (j+1), C l,
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall c R).measure_lt_top.ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun l _ => hC l)⟩, fun k => ?_⟩
    have mW : ∀ l : ℕ, Measurable fun w : ℂ => ENNReal.ofReal |W k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)| := fun l =>
      (continuous_abs.measurable.comp ((hW k).comp (measurable_add_const _))).ennreal_ofReal
    have b1 : ∀ᵐ w ∂(volume.restrict (closedBall c R)), ENNReal.ofReal (lg (N k) (F k w)) ≤ ENNReal.ofReal D +
        ENNReal.ofReal (4 * n) * ∑ l ∈ Finset.range (j+1), ENNReal.ofReal |W k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)| := by
      refine (ae_restrict_iff' measurableSet_closedBall).2 (hQ'.mono fun w a1 hw => ?_)
      rw [hF k w (hcR hw) fun l => (a1 l k).1]
      have a2 := lg_Fu_le (hN k) (fun l => he l k w (hcR hw)) (fun l => a1 l k) hij
      set A := ∑ l ∈ Finset.range (j+1), |W k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)| with hA
      have a3 : ∀ l ∈ Finset.range (j+1), |W k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)| ≤ A := fun l hl =>
        Finset.single_le_sum (f := fun l : ℕ => |W k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)|) (fun _ _ => abs_nonneg _) hl
      have a4 : lg (N k) (fused (e k) (Q k) t i j w) ≤ D + 4 * n * A := by
        refine a2.trans ?_
        have a5 : ∑ l ∈ Finset.Ico i j, (|W k (w + ((2*(i:ℝ) - 1) * t : ℝ) * Complex.I)| +
            |W k (w + ((2*(j:ℝ) - 1) * t : ℝ) * Complex.I)| + |lg (N k) (e k l w)| +
            |W k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)| + |W k (w + ((2*((l+1:ℕ):ℝ) - 1) * t : ℝ) * Complex.I)|) ≤
            ∑ l ∈ Finset.Ico i j, (|M l| + 4 * A) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hl' := Finset.mem_Ico.1 hl
          have c1 := a3 i (Finset.mem_range.2 (by omega))
          have c2 := a3 j (Finset.mem_range.2 (by omega))
          have c3 := a3 l (Finset.mem_range.2 (by omega))
          have c4 := a3 (l+1) (Finset.mem_range.2 (by omega))
          have c5 := (hM l k w hw).trans (le_abs_self (M l))
          linarith
        have a6 : ∑ l ∈ Finset.Ico i j, (|M l| + 4 * A) = ∑ l ∈ Finset.Ico i j, |M l| + ((j - i : ℕ) : ℝ) * (4 * A) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [a6] at a5
        change _ ≤ Real.log ((j - i : ℕ) : ℝ) + ∑ l ∈ Finset.Ico i j, |M l| + 4 * ((j - i : ℕ) : ℝ) * A
        linarith
      refine (ENNReal.ofReal_le_ofReal a4).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (le_of_eq ?_)))
      rw [ENNReal.ofReal_mul (by positivity), hA, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine (lintegral_mono_ae b1).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ (Finset.measurable_sum _ fun l _ => mW l),
      lintegral_finsetSum _ fun l _ => mW l]
    refine add_le_add le_rfl (mul_le_mul_right (Finset.sum_le_sum fun l _ => ?_) _)
    refine (lintegral_mono_set (closedBall_subset_closedBall hR)).trans ?_
    rw [lint_shift (g := fun w => ENNReal.ofReal |W k w|) (continuous_abs.measurable.comp (hW k)).ennreal_ofReal]
    exact hC' l k

/-- The factors c(w) φ(w)^{n_k} with exponents n_k → ∞. -/
theorem nlim_edge {U : Set ℂ} (hU : IsOpen U) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k) {c φ : ℂ → ℂ}
    (hc : DifferentiableOn ℂ c U) (hφ : DifferentiableOn ℂ φ U) (c0 : ∀ w ∈ U, c w ≠ 0) (φ0 : ∀ w ∈ U, φ w ≠ 0) :
    NLim U (fun k => (n k : ℝ)) (fun k w => c w * φ w ^ n k) (fun w => Real.log ‖φ w‖) ∧
    ∀ (p : ℂ) (R : ℝ), closedBall p R ⊆ U → ∃ M : ℝ, ∀ k, ∀ w ∈ closedBall p R, |lg (n k) (c w * φ w ^ n k)| ≤ M := by
  have e1 : ∀ k, ∀ w ∈ U, lg (n k) (c w * φ w ^ n k) = Real.log ‖c w‖ / n k + Real.log ‖φ w‖ := fun k w hw => by
    have hL : (n k : ℝ) ≠ 0 := by have := hn1 k; positivity
    unfold lg
    rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 (c0 w hw)) (pow_ne_zero _ (norm_ne_zero_iff.2 (φ0 w hw))),
      Real.log_pow]
    field_simp
  have h2 : ∀ (p : ℂ) (R : ℝ), closedBall p R ⊆ U →
      ∃ M : ℝ, ∀ k, ∀ w ∈ closedBall p R, |lg (n k) (c w * φ w ^ n k)| ≤ M := fun p R hp => by
    have k1 : ContinuousOn (fun w => Real.log ‖c w‖) (closedBall p R) :=
      ((hc.continuousOn.mono hp).norm).log fun w hw => norm_ne_zero_iff.2 (c0 w (hp hw))
    have k2 : ContinuousOn (fun w => Real.log ‖φ w‖) (closedBall p R) :=
      ((hφ.continuousOn.mono hp).norm).log fun w hw => norm_ne_zero_iff.2 (φ0 w (hp hw))
    obtain ⟨M1, h3⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn k1
    obtain ⟨M2, h4⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn k2
    refine ⟨M1 + M2, fun k w hw => ?_⟩
    rw [e1 k w (hp hw)]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h4 w hw))
    have hL : (1:ℝ) ≤ n k := by exact_mod_cast hn1 k
    have a1 := h3 w hw
    rw [Real.norm_eq_abs] at a1
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < n k)]
    exact (div_le_self (abs_nonneg _) hL).trans a1
  refine ⟨nlim_of_ae hU (fun k w hw => mul_ne_zero (c0 w hw) (pow_ne_zero _ (φ0 w hw))) (fun k => hc.mul (hφ.pow _)) ?_ ?_ ?_, h2⟩
  · exact fun w hw => (hφ.analyticAt (hU.mem_nhds hw)).harmonicAt_log_norm (φ0 w hw)
  · exact Eventually.of_forall fun w hw => (edge_lim hn (c := fun _ => c w) (φ0 w hw) (fun _ => c0 w hw) (edge_fixed hn _)).2
  · intro p R _ hp
    obtain ⟨M, hM⟩ := h2 p R hp
    refine ⟨ENNReal.ofReal M * volume (closedBall p R),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall p R).measure_lt_top.ne, fun k => ?_⟩
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_closedBall fun w hw => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM k w hw))

/-! ### The limits are harmonic -/

theorem harm_shift {h : ℂ → ℝ} {S : Set ℂ} (hh : HarmonicOnNhd h S) (a : ℂ) :
    HarmonicOnNhd (fun w => h (w + a)) {w | w + a ∈ S} := by
  intro w hw
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt h) (w + a) (hh _ hw)
  obtain ⟨F, hF, he⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := h) (z := w + a) (R := ε) fun v hv => h1 hv
  have h2 : AnalyticAt ℂ (fun v => F (v + a)) w := (hF (w + a) (mem_ball_self hε)).comp_of_eq (by fun_prop) rfl
  refine (harmonicAt_congr_nhds ?_).1 h2.harmonicAt_re
  have h3 : ∀ᶠ v in 𝓝 w, v + a ∈ ball (w + a) ε :=
    (continuous_add_const a).continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
  exact h3.mono fun v hv => he hv

theorem harm_height {G : ℝ → ℝ → ℝ} {b : ℝ} (h : HarmonicOnNhd (fun w : ℂ => G w.re w.im) {w | |w.im| < b}) (C : ℝ) :
    HarmonicOnNhd (fun w : ℂ => G w.re (w.im + C)) {w | |w.im + C| < b} := by
  have h1 := harm_shift h (C * Complex.I)
  simpa using h1

/-- Re(cosh v · conj(sinh v)) = sinh(Re v) cosh(Re v). -/
theorem cosh_sinh_re (v : ℂ) : (Complex.cosh v * starRingEnd ℂ (Complex.sinh v)).re = Real.sinh v.re * Real.cosh v.re := by
  have h1 : Complex.cosh v =
      ((Real.cosh v.re * Real.cos v.im : ℝ) : ℂ) + ((Real.sinh v.re * Real.sin v.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im v, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast; ring
  have h2 : Complex.sinh v =
      ((Real.sinh v.re * Real.cos v.im : ℝ) : ℂ) + ((Real.cosh v.re * Real.sin v.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im v, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast; ring
  rw [h1, h2, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im]
  linear_combination (Real.sinh v.re * Real.cosh v.re) * Real.sin_sq_add_cos_sq v.im

/-- Re(cos v · conj(sin v)) = sin(Re v) cos(Re v). -/
theorem cos_sin_re (v : ℂ) : (Complex.cos v * starRingEnd ℂ (Complex.sin v)).re = Real.sin v.re * Real.cos v.re := by
  have h1 : Complex.cos v =
      ((Real.cos v.re * Real.cosh v.im : ℝ) : ℂ) - ((Real.sin v.re * Real.sinh v.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im v, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast; ring
  have h2 : Complex.sin v =
      ((Real.sin v.re * Real.cosh v.im : ℝ) : ℂ) + ((Real.cos v.re * Real.sinh v.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im v, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast; ring
  rw [h1, h2, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  linear_combination (Real.sin v.re * Real.cos v.re) * Real.cosh_sq_sub_sinh_sq v.im

/-! ### The edge factors have no zeros and poles off the exceptional lines -/

section Edges
variable {s c : ℂ → ℂ} {η : ℂ}

/-- b(v) = 𝖼(v) - 2g𝗌(v)/[1] with 𝗌(η) imaginary vanishes only where Re(𝖼(v) conj 𝗌(v)) = 0. -/
theorem bEnd_ne (hη : (s η).re = 0) (g : ℝ) {v : ℂ} (h : (c v * starRingEnd ℂ (s v)).re ≠ 0) :
    bEnd s c η g v ≠ 0 := fun h0 => h (by
  unfold bEnd at h0
  have h1 : c v * starRingEnd ℂ (s v) = ((2 * g * Complex.normSq (s v) : ℝ) : ℂ) * (s η)⁻¹ := by
    rw [sub_eq_zero.1 h0, div_mul_eq_mul_div, mul_assoc, Complex.mul_conj, div_eq_mul_inv]; push_cast; ring
  rw [h1, Complex.re_ofReal_mul, Complex.inv_re, hη, zero_div, mul_zero])

/-- The condition on a point w: at ±(w/2 + jη) the numbers Re(𝖼 conj 𝗌) do not vanish, and 𝗌(w + 2jη) ≠ 0. -/
def EdgeReg (s c : ℂ → ℂ) (η w : ℂ) : Prop :=
  ∀ j : ℕ, (c (w/2 + j*η) * starRingEnd ℂ (s (w/2 + j*η))).re ≠ 0 ∧ (c (-(w/2 + j*η)) * starRingEnd ℂ (s (-(w/2 + j*η)))).re ≠ 0 ∧
    s (2 * (w/2 + j*η)) ≠ 0

theorem EdgeReg.s_ne {w : ℂ} (h : EdgeReg s c η w) (j : ℕ) : s (w/2 + j*η) ≠ 0 := fun h0 =>
  (h j).1 (by rw [h0, map_zero, mul_zero, Complex.zero_re])

theorem c₀_good (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0) {U : Set ℂ}
    (h : ∀ w ∈ U, EdgeReg s c η w) (j : ℕ) : (∀ w ∈ U, e.c₀ s c η j w ≠ 0) ∧ DifferentiableOn ℂ (e.c₀ s c η j) U := by
  cases e with
  | per tw h0 => exact ⟨fun w _ => inv_ne_zero (pow_ne_zero _ h0), differentiableOn_const _⟩
  | op gm gp =>
    have b1 : ∀ w ∈ U, ∀ l : ℕ, BEnd s c η gm gp (w/2 + l*η) ≠ 0 := fun w hw l =>
      mul_ne_zero (bEnd_ne hη _ (h w hw l).1) (bEnd_ne hη _ (h w hw l).1)
    have b2 : ∀ w ∈ U, ∀ l : ℕ, BEnd s c η gm gp (-(w/2 + l*η)) ≠ 0 := fun w hw l =>
      mul_ne_zero (bEnd_ne hη _ (h w hw l).2.1) (bEnd_ne hη _ (h w hw l).2.1)
    have d := BEnd_diff η gm gp hs hc
    constructor
    · intro w hw
      change cOpen s c η gm gp j w ≠ 0
      unfold cOpen rEnd
      exact div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => div_ne_zero (b1 w hw l) (b2 w hw l))
        (h w hw j).2.2) (b2 w hw j)
    · change DifferentiableOn ℂ (cOpen s c η gm gp j) U
      have d1 : ∀ l : ℕ, DifferentiableOn ℂ (fun w : ℂ => BEnd s c η gm gp (w/2 + l*η)) U := fun l =>
        (d.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*η)).differentiableOn
      have d2 : ∀ l : ℕ, DifferentiableOn ℂ (fun w : ℂ => BEnd s c η gm gp (-(w/2 + l*η))) U := fun l =>
        (d.comp (by fun_prop : Differentiable ℂ fun w : ℂ => -(w/2 + l*η))).differentiableOn
      have d3 : DifferentiableOn ℂ (fun w : ℂ => s (2 * (w/2 + j*η))) U :=
        (hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => 2 * (w/2 + j*η))).differentiableOn
      have d4 : DifferentiableOn ℂ (rEnd s c η gm gp j) U := by
        unfold rEnd
        exact DifferentiableOn.fun_finsetProd fun l _ => (d1 l).fun_div (d2 l) fun w hw => b2 w hw l
      unfold cOpen
      exact (d4.fun_mul d3).fun_div (d2 j) fun w hw => b2 w hw j

theorem nlim_h (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0) {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ w ∈ U, EdgeReg s c η w) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hφ1 : ∀ k, 1 ≤ φ k) (j : ℕ) :
    NLim U (fun k => ((e.r * φ k : ℕ) : ℝ)) (fun k => e.h s c η (φ k) j) (fun w => Real.log ‖s (w/2 + j*η)‖) ∧
    ∀ (p : ℂ) (R : ℝ), closedBall p R ⊆ U →
      ∃ M : ℝ, ∀ k, ∀ w ∈ closedBall p R, |lg ((e.r * φ k : ℕ) : ℝ) (e.h s c η (φ k) j w)| ≤ M := by
  obtain ⟨g1, g2⟩ := c₀_good e hs hc hη h j
  have a1 : Tendsto (fun k => e.r * φ k) atTop atTop := e.tendsto_rL.comp hφ
  have a2 : DifferentiableOn ℂ (fun w : ℂ => s (w/2 + j*η)) U :=
    (hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + j*η)).differentiableOn
  have a3 : ∀ w ∈ U, s (w/2 + j*η) ≠ 0 := fun w hw => (h w hw).s_ne j
  have a4 : ∀ k, 1 ≤ e.r * φ k := fun k => Nat.mul_pos e.r_pos (hφ1 k)
  have h1 := nlim_edge hU a1 a4 g2 a2 g1 a3
  have e1 : (fun k => e.h s c η (φ k) j) = fun k w => e.c₀ s c η j w * s (w/2 + j*η) ^ (e.r * φ k) :=
    funext fun k => funext fun w => e.h_eq s c η (φ k) j w
  refine ⟨by rw [e1]; exact h1.1, fun p R hp => ?_⟩
  obtain ⟨M, hM⟩ := h1.2 p R hp
  exact ⟨M, fun k w hw => by rw [e.h_eq]; exact hM k w hw⟩

theorem reg_plane {t : ℝ} {w : ℂ} (hw : w.re ≠ 0) : EdgeReg Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) w := fun j => by
  have h1 : (w/2 + j * ((t : ℝ) * Complex.I)).re = w.re / 2 := by simp
  have h2 : ∀ x : ℝ, x ≠ 0 → Real.sinh x * Real.cosh x ≠ 0 := fun x hx =>
    mul_ne_zero (Real.sinh_ne_zero.2 hx) (Real.cosh_pos x).ne'
  have h3 : w.re / 2 ≠ 0 := div_ne_zero hw two_ne_zero
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · rw [cosh_sinh_re, h1]; exact h2 _ h3
  · rw [cosh_sinh_re, Complex.neg_re, h1]; exact h2 _ (neg_ne_zero.2 h3)
  · have h4 := cosh_sinh_re (2 * (w/2 + j * ((t : ℝ) * Complex.I)))
    rw [h0, map_zero, mul_zero, Complex.zero_re] at h4
    refine h2 _ ?_ h4.symm
    rw [show (2 * (w/2 + j * ((t : ℝ) * Complex.I))).re = 2 * (w/2 + j * ((t : ℝ) * Complex.I)).re by simp, h1]
    exact mul_ne_zero two_ne_zero h3

theorem reg_circ {t : ℝ} {w : ℂ} (hw : Real.sin w.re ≠ 0) : EdgeReg Complex.sin Complex.cos ((t : ℝ) * Complex.I) w := fun j => by
  have h1 : (w/2 + j * ((t : ℝ) * Complex.I)).re = w.re / 2 := by simp
  have h2 : ∀ x : ℝ, Real.sin (2 * x) ≠ 0 → Real.sin x * Real.cos x ≠ 0 := fun x hx h =>
    hx (by rw [Real.sin_two_mul, mul_assoc, h, mul_zero])
  have h3 : Real.sin (2 * (w.re / 2)) ≠ 0 := by rwa [show 2 * (w.re / 2) = w.re by ring]
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · rw [cos_sin_re, h1]; exact h2 _ h3
  · rw [cos_sin_re, Complex.neg_re, h1]; exact h2 _ (by rw [mul_neg, Real.sin_neg]; exact neg_ne_zero.2 h3)
  · have h4 := cos_sin_re (2 * (w/2 + j * ((t : ℝ) * Complex.I)))
    have h5 : (2 * (w/2 + j * ((t : ℝ) * Complex.I))).re = w.re := by
      rw [show (2 * (w/2 + j * ((t : ℝ) * Complex.I))).re = 2 * (w/2 + j * ((t : ℝ) * Complex.I)).re by simp, h1]; ring
    have h6 : Complex.sin (2 * (w/2 + j * ((t : ℝ) * Complex.I))) =
        ((Real.sin w.re * Real.cosh (2 * (w/2 + j * ((t : ℝ) * Complex.I))).im : ℝ) : ℂ) +
        ((Real.cos w.re * Real.sinh (2 * (w/2 + j * ((t : ℝ) * Complex.I))).im : ℝ) : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im (2 * (w/2 + j * ((t : ℝ) * Complex.I))), Complex.sin_add, Complex.cos_mul_I,
        Complex.sin_mul_I, h5]
      push_cast; ring
    have h7 := congrArg Complex.re (h6.symm.trans h0)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, add_zero, Complex.zero_re] at h7
    exact mul_ne_zero hw (Real.cosh_pos _).ne' h7

theorem reg_line {w : ℂ} (hw : w.re ≠ 0) : EdgeReg id (fun _ => 1) Complex.I w := fun j => by
  have h1 : (w/2 + j * Complex.I).re = w.re / 2 := by simp
  have h3 : w.re / 2 ≠ 0 := div_ne_zero hw two_ne_zero
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · rw [one_mul, Complex.conj_re, id, h1]; exact h3
  · rw [one_mul, Complex.conj_re, id, Complex.neg_re, h1]; exact neg_ne_zero.2 h3
  · have h4 := congrArg Complex.re h0
    rw [id, show (2 * (w/2 + j * Complex.I)).re = 2 * (w/2 + j * Complex.I).re by simp, h1, Complex.zero_re] at h4
    exact mul_ne_zero two_ne_zero h3 h4

end Edges

/-! ### Ψ_U and its normal derivative -/

/-- Ψ_U = L_U L_Z W₊/(h_u h_{u+v} W₋) of an ordinary row, L_U = F_{0,u}, L_Z = F_{-v,u+v}, W₊ = F_{u+1,u+v+1}, W₋ = F_{-v,0}.  The
indices are shifted by v, so that w is the spectral parameter of the edge -v. -/
def PsiO (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (u v : ℕ) (w : ℂ) : ℂ :=
  F v (u+v) w * F 0 (u+2*v) w * F (u+v+1) (u+2*v+1) w / (h (u+v) w * h (u+2*v) w * F 0 v w)

/-- The four arcs of Ψ_U for an ordinary row, with the same shift of the indices. -/
def arcsO (u v : ℕ) : Finset (ℕ × ℕ) := {(v, u+v), (0, u+2*v), (u+v+1, u+2*v+1), (0, v)}

/-- (eq:edge) after a shift of the index by k: h_{l+k}(w) = r_k(w) h_l(w+2kη) for open ends, with 𝔱^{-k} in place of r_k(w) for
periodic ends. -/
theorem h_shift (e : Ends) (s c : ℂ → ℂ) (t : ℝ) (L k l : ℕ) (w : ℂ) :
    e.h s c ((t : ℝ) * Complex.I) L (l+k) w =
      Ang.Edge.fac s c ((t : ℝ) * Complex.I) e k w * e.h s c ((t : ℝ) * Complex.I) L l (w + (2 * k * t : ℝ) * Complex.I) := by
  have e1 : w/2 + ((l + k : ℕ) : ℂ) * ((t : ℝ) * Complex.I) =
      (w + (2 * k * t : ℝ) * Complex.I)/2 + l * ((t : ℝ) * Complex.I) := by push_cast; ring
  cases e with
  | per tw _ =>
    change (tw ^ (l+k))⁻¹ * _ = (tw ^ k)⁻¹ * ((tw ^ l)⁻¹ * _)
    rw [e1, pow_add, mul_inv]; ring
  | op gm gp =>
    have e2 : w + 2 * k * ((t : ℝ) * Complex.I) = w + (2 * k * t : ℝ) * Complex.I := by push_cast; ring
    change rEnd s c _ gm gp (l+k) w * _ / _ = rEnd s c _ gm gp k w * (rEnd s c _ gm gp l _ * _ / _)
    rw [Ang.Edge.rEnd_add, e1, e2]; ring

/-- Ψ_U does not depend on the numbering of the edges: a shift of all indices by k is the shift of w by 2kη, because the common
factor of the functions h_l and F_ij cancels. -/
theorem PsiO_shift (e : Ends) (s c : ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (L k u v : ℕ) {w : ℂ}
    (hg : Ang.Edge.fac s c ((t : ℝ) * Complex.I) e k w ≠ 0) :
    PsiO (fun l => e.h s c ((t : ℝ) * Complex.I) L (l+k))
      (fun i j => fused (e.h s c ((t : ℝ) * Complex.I) L) Q t (i+k) (j+k)) u v w =
    PsiO (e.h s c ((t : ℝ) * Complex.I) L) (fused (e.h s c ((t : ℝ) * Complex.I) L) Q t) u v
      (w + (2 * k * t : ℝ) * Complex.I) := by
  set g := Ang.Edge.fac s c ((t : ℝ) * Complex.I) e k w with hgd
  set h := e.h s c ((t : ℝ) * Complex.I) L with hh
  set w' := w + (2 * k * t : ℝ) * Complex.I with hw
  have e1 : ∀ l, h (l+k) w = g * h l w' := fun l => h_shift e s c t L k l w
  have e2 : ∀ i j, fused h Q t (i+k) (j+k) w = g * fused h Q t i j w' := fun i j => by
    unfold fused
    rw [Ang.Fu_shift, ← Ang.Fu_mul]
    simp only [e1]
    congr 1
    funext l
    rw [hw]
    congr 1
    push_cast; ring
  unfold PsiO
  beta_reduce
  rw [e2, e2, e2, e2, e1, e1]
  rw [show g * fused h Q t v (u+v) w' * (g * fused h Q t 0 (u+2*v) w') * (g * fused h Q t (u+v+1) (u+2*v+1) w') =
    g^3 * (fused h Q t v (u+v) w' * fused h Q t 0 (u+2*v) w' * fused h Q t (u+v+1) (u+2*v+1) w') by ring,
    show g * h (u+v) w' * (g * h (u+2*v) w') * (g * fused h Q t 0 v w') =
      g^3 * (h (u+v) w' * h (u+2*v) w' * fused h Q t 0 v w') by ring,
    mul_div_mul_left _ _ (pow_ne_zero 3 hg)]

/-- Ψ_U = ω_* L_U/L_V of the terminal pair, L_U = F_{0,u}, L_V = F_{u,s}, s = u+v. -/
def PsiT (ς : ℂ) (F : ℕ → ℕ → ℂ → ℂ) (u v : ℕ) (w : ℂ) : ℂ := ς * F 0 u w / F u (u+v) w

/-- The two arcs of Ψ_U for the terminal pair. -/
def arcsT (u v : ℕ) : Finset (ℕ × ℕ) := {(0, u), (u, u+v)}

/-- 𝔇F = (πN)⁻¹ ∂_y log|F(w+iy)| at y = 0. -/
def DD (N : ℝ) (f : ℂ → ℂ) (w : ℂ) : ℝ := (π * N)⁻¹ * deriv (fun y : ℝ => Real.log ‖f (w + y * Complex.I)‖) 0

theorem DD_eq (N : ℝ) (f : ℂ → ℂ) (w : ℂ) : DD N f w = π⁻¹ * deriv (fun y : ℝ => lg N (f (w + y * Complex.I))) 0 := by
  unfold DD lg
  rw [deriv_div_const, mul_inv, div_eq_inv_mul]; ring

/-- The open rectangle x₁-τ < Re w < x₂+τ, |Im w + s| < τ about the segment [x₁,x₂] - is. -/
def Rect (x₁ x₂ s τ : ℝ) : Set ℂ := {w | w.re ∈ Ioo (x₁ - τ) (x₂ + τ) ∧ |w.im + s| < τ}

theorem Rect_open (x₁ x₂ s τ : ℝ) : IsOpen (Rect x₁ x₂ s τ) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.add continuous_const)) continuous_const)

theorem Rect_mono {x₁ x₂ s τ τ' : ℝ} (h : τ' ≤ τ) : Rect x₁ x₂ s τ' ⊆ Rect x₁ x₂ s τ := fun w hw =>
  ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2.trans_le h⟩

/-- For the listed arcs (i,j) the functions F_ij are holomorphic and zero-free on U, and they are equal to the sums
Q_iQ_j Σ_l h_l/(Q_lQ_{l+1}) of (eq:finite) wherever the Baxter polynomials at the vertices do not vanish. -/
def ZeroFree (h : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (S : Finset (ℕ × ℕ)) (U : Set ℂ) (F : ℕ → ℕ → ℂ → ℂ) : Prop :=
  ∀ a ∈ S, DifferentiableOn ℂ (F a.1 a.2) U ∧ ∀ w ∈ U, F a.1 a.2 w ≠ 0 ∧
    ((∀ l : ℕ, Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0) → F a.1 a.2 w = fused h Q t a.1 a.2 w)

theorem ZeroFree.mono {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t : ℝ} {S : Finset (ℕ × ℕ)} {U U' : Set ℂ} {F : ℕ → ℕ → ℂ → ℂ}
    (hZ : ZeroFree h Q t S U F) (hU : U' ⊆ U) : ZeroFree h Q t S U' F := fun a ha =>
  ⟨(hZ a ha).1.mono hU, fun w hw => (hZ a ha).2 w (hU hw)⟩

/-- If p = F_ijF_{i+1,j+1}/(h_ih_j) satisfies |p - 1| < 1 at a point, then neither of the two factors vanishes there. -/
theorem ne_of_p {A B a b : ℂ} (h : ‖A * B / (a * b) - 1‖ < 1) : A ≠ 0 ∧ B ≠ 0 := by
  constructor <;> rintro rfl <;> simp at h

/-- Uniform convergence of the normal derivatives on [x₁,x₂] - is excludes the events ε ≤ |𝔇Ψ - D|. -/
theorem NLim.contra {x₁ x₂ s τ : ℝ} {N : ℕ → ℝ} {f : ℕ → ℂ → ℂ} {ψ : ℂ → ℝ} (h : NLim (Rect x₁ x₂ s τ) N f ψ) (hτ : 0 < τ)
    {D : ℝ → ℝ}
    (hD : ∀ x ∈ Icc x₁ x₂, HasDerivAt (fun y : ℝ => ψ ((x : ℂ) - s * Complex.I + y * Complex.I)) (π * D x) 0) {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ k, ∃ x ∈ Icc x₁ x₂, ε ≤ |DD (N k) (f k) ((x : ℂ) - s * Complex.I) - D x|) : False := by
  have hK : IsCompact ((fun x : ℝ => (x : ℂ) - s * Complex.I) '' Icc x₁ x₂) := isCompact_Icc.image (by fun_prop)
  have hKU : (fun x : ℝ => (x : ℂ) - s * Complex.I) '' Icc x₁ x₂ ⊆ Rect x₁ x₂ s τ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · have e : ((x : ℂ) - s * Complex.I).re = x := by simp
      rw [e]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · have e : ((x : ℂ) - s * Complex.I).im + s = 0 := by simp
      rw [e, abs_zero]; exact hτ
  obtain ⟨k, hk⟩ := (h.lim _ hK hKU (π * ε) (by positivity)).exists
  obtain ⟨x, hx, h1⟩ := hB k
  have h2 := hk _ ⟨x, hx, rfl⟩
  rw [(hD x hx).deriv] at h2
  rw [DD_eq] at h1
  have h3 : π⁻¹ * deriv (fun y : ℝ => lg (N k) (f k ((x : ℂ) - s * Complex.I + y * Complex.I))) 0 - D x =
      π⁻¹ * (deriv (fun y : ℝ => lg (N k) (f k ((x : ℂ) - s * Complex.I + y * Complex.I))) 0 - π * D x) := by
    have := Real.pi_ne_zero
    field_simp
  rw [h3, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos), ← div_eq_inv_mul, le_div_iff₀ Real.pi_pos] at h1
  linarith

/-- An event B has probability tending to zero if B ∩ G does and G has probability tending to one. -/
theorem prob_split {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) {B G : ∀ L, Set (Ω L)}
    (h1 : Tendsto (fun L => P L (B L ∩ G L)) atTop (𝓝 0)) (h2 : Tendsto (fun L => P L (G L)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun L => P L (B L)) atTop (𝓝 0) := by
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun L => zero_le) fun L => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases h4 : ω ∈ G L
  · exact .inl ⟨hω, h4⟩
  · exact .inr h4

/-! ### The easy plane -/

section Plane
open Ang Plane Smooth
variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

theorem ae_toC {P : ℝ × ℝ → Prop} (h : ∀ᵐ p : ℝ × ℝ, P p) (a : ℝ) : ∀ᵐ w : ℂ, P (w.re, w.im + a) := by
  rw [Measure.volume_eq_prod] at h
  have h1 := Lim.ae_shift h a
  rw [← Measure.volume_eq_prod] at h1
  have h2 := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h1
  filter_upwards [h2] with w hw
  have e : Complex.measurableEquivRealProd w = (w.re, w.im) := rfl
  rwa [e] at hw

theorem wL_eq (w : ℂ) : wL (w.re, w.im) = w := Complex.re_add_im w

theorem sinh_ne {v : ℂ} (h : v.re ≠ 0) : Complex.sinh v ≠ 0 := fun h0 => by
  have h1 := cosh_sinh_re v
  rw [h0, map_zero, mul_zero, Complex.zero_re] at h1
  exact mul_ne_zero (Real.sinh_ne_zero.2 h) (Real.cosh_pos _).ne' h1.symm

theorem harm_Th (C : ℝ) : HarmonicOnNhd (fun w : ℂ => Th w.re (w.im + C)) {w | w.re ≠ 0} := fun w hw => by
  have e : (fun w : ℂ => Th w.re (w.im + C)) = fun w =>
      Real.log ‖Complex.sinh ((w + (π + C : ℝ) * Complex.I) / 2)‖ := funext fun w => by
    rw [← log_sinh_Th]
    congr 4
    conv_rhs => rw [← Complex.re_add_im w]
    push_cast; ring
  rw [e]
  have d : Differentiable ℂ fun w : ℂ => Complex.sinh ((w + (π + C : ℝ) * Complex.I) / 2) := by fun_prop
  refine (d.analyticAt w).harmonicAt_log_norm (sinh_ne ?_)
  have e1 : ((w + (π + C : ℝ) * Complex.I) / 2).re = w.re / 2 := by simp
  rw [e1]; exact div_ne_zero hw two_ne_zero

/-- log|𝗌(u_l)| at u_l = w/2 + lη. -/
theorem edge_Th (α : ℝ) (w : ℂ) (l : ℕ) :
    Real.log ‖Complex.sinh (w/2 + l * ((π * α : ℝ) * Complex.I))‖ = Th w.re (w.im + 2 * l * (π*α) - π) := by
  rw [← log_sinh_Th]
  congr 3
  conv_lhs => rw [← Complex.re_add_im w]
  push_cast; ring

/-- The functions I at the lengths u_r and v_r are harmonic in the strips |y| < πc_r and |y| < πA_r. -/
theorem harm_UV (hL : IsLen α Λ) (b z : ℝ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) :
    HarmonicOnNhd (fun w : ℂ => JU α (hE Λ α b z) r w.re w.im) {w | |w.im| < π * (row α r).c} ∧
    HarmonicOnNhd (fun w : ℂ => JV α (hE Λ α b z) r w.re w.im) {w | |w.im| < π * (row α r).A} := by
  induction r, h1 using Nat.le_induction with
  | base =>
    simp only [Ptw.JU_one, Ptw.JV_one]
    exact ⟨fun _ _ => harmonicAt_const _, fun _ _ => harmonicAt_const _⟩
  | succ r h1 ih =>
    have h3 := (lt_of_succ h2).le
    obtain ⟨-, iV⟩ := ih h3
    have iD := (exists_I hL b z h1 h3).1
    obtain ⟨hc, hd, hA, -⟩ := row_data hL h1 h3
    have hπ := Real.pi_pos
    have hw : π * (row α r).d ≤ π * (row α r).A := mul_le_mul_of_nonneg_left (by linarith) hπ.le
    by_cases hs : (row α r).d < (row α r).c
    · obtain ⟨⟨-, -, r3, r4, -⟩, ⟨e1, e2⟩, -⟩ := nxt_sw (H := hE Λ α b z) (V := fun _ => 0) h1 hs
      rw [e1, e2, r3, r4]
      exact ⟨iV.mono fun w hw' => lt_of_lt_of_le hw' hw, iD⟩
    · obtain ⟨⟨-, -, r3, r4, -⟩, ⟨e1, e2⟩, -⟩ := nxt_not (H := hE Λ α b z) (V := fun _ => 0) h1 hs
      rw [e1, e2, r3, r4]
      exact ⟨iD, iV.mono fun w hw' => lt_of_lt_of_le hw' hw⟩

/-- D_{r+1} = D_r + v_r, and the offset of its two end edges is σ_rπ(d_r - c_r). -/
theorem next_D (α : ℝ) {r : ℕ} (h1 : 1 ≤ r) : (row α (r+1)).u + (row α (r+1)).v = (row α r).u + 2 * (row α r).v ∧
    (row α (r+1)).σ * π * (row α (r+1)).d = (row α r).σ * π * (row α r).d - (row α r).σ * π * (row α r).c := by
  by_cases hs : (row α r).d < (row α r).c
  · obtain ⟨⟨e1, e2, e3, e4, e5⟩, -⟩ := nxt_sw (H := fun _ _ => 0) (V := fun _ => 0) h1 hs
    have e6 : (row α (r+1)).d = (row α r).c - (row α r).d := by rw [← e3, ← e4]; rfl
    exact ⟨by omega, by rw [e5, e6]; ring⟩
  · obtain ⟨⟨e1, e2, e3, e4, e5⟩, -⟩ := nxt_not (H := fun _ _ => 0) (V := fun _ => 0) h1 hs
    have e6 : (row α (r+1)).d = (row α r).d - (row α r).c := by rw [← e3, ← e4]; rfl
    exact ⟨by omega, by rw [e5, e6]; ring⟩

/-- (3.15) at the four arcs of Ψ_U for an ordinary row, at the height y above the midline. -/
theorem arcs_lim (hL : IsLen α Λ) {H : ℕ → ℝ → ℝ} {x s : ℝ} {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} (h : PtF α H Λ x s N e q)
    {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| < π * (row α r).c) (hy' : |y| < π * (row α (r+1)).c)
    (hs : s = y - (π * (1 - (row α r).σ * (row α r).A) + 2 * (row α r).v * (π*α)) - π) :
    Tendsto (fun k => lg (N k) (Fu (e k) (q k) (row α r).v ((row α r).u + (row α r).v))) atTop
      (𝓝 (Th x (y + (row α r).σ * π * (row α r).A) + JU α H r x y)) ∧
    Tendsto (fun k => lg (N k) (Fu (e k) (q k) 0 ((row α r).u + 2 * (row α r).v))) atTop
      (𝓝 (Th x (y + ((row α r).σ * π * (row α r).d - (row α r).σ * π * (row α r).c)) + JD α H (r+1) x y)) ∧
    Tendsto (fun k => lg (N k) (Fu (e k) (q k) ((row α r).u + (row α r).v + 1) ((row α r).u + 2 * (row α r).v + 1))) atTop
      (𝓝 (Th x (y - ((row α r).σ * π * (row α r).d - (row α r).σ * π * (row α r).c)) -
        JV α H r x (y - (row α r).σ * π * (row α r).d))) ∧
    Tendsto (fun k => lg (N k) (Fu (e k) (q k) 0 (row α r).v)) atTop
      (𝓝 (Th x (y + ((row α r).σ * π * (row α r).d - (row α r).σ * π * (row α r).c)) +
        JV α H r x (y + (row α r).σ * π * (row α r).d))) := by
  have hr := (lt_of_succ h2).le
  obtain ⟨tU, tV⟩ := Ptw.ty_row hL h h1 hr
  have tD := Ptw.ty_D h (show 1 ≤ r+1 by omega) h2
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := phase_int α r
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h1 hr
  have hπ := Real.pi_pos
  obtain ⟨n1, n2⟩ := next_D α h1
  have hdd : (row α r).d = (row α r).A - (row α r).c := rfl
  have bd : |(row α r).σ * π * (row α r).d| = π * (row α r).d := by
    rw [mul_assoc, sg_abs', abs_of_nonneg (by positivity)]
  have b1 : |y - (row α r).σ * π * (row α r).d| < π * (row α r).A := by
    refine (abs_sub _ _).trans_lt ?_
    rw [bd, hA, mul_add]; linarith
  have b2 : |y + (row α r).σ * π * (row α r).d| < π * (row α r).A := by
    refine (abs_add_le _ _).trans_lt ?_
    rw [bd, hA, mul_add]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (tU.ab (row α r).v (-1) y hy (by rw [hs]; push_cast; ring)).1.2
    rwa [add_comm (row α r).v] at this
  · have := (tD.ab 0 (-(1 + k)) y hy' (by rw [hs, n2, hdd]; push_cast; linear_combination (-(2 * π)) * hk)).1.2
    rwa [n1, n2, zero_add] at this
  · have := (tV.ab ((row α r).u + (row α r).v) (m - 1) _ b1 (by rw [hs, hdd]; push_cast; linear_combination (2 * π) * hm)).2.2
    rw [show (row α r).u + (row α r).v + (row α r).v + 1 = (row α r).u + 2 * (row α r).v + 1 by omega] at this
    convert this using 3
    congr 1; ring
  · have := (tV.ab 0 (-(1 + k)) _ b2 (by rw [hs, hdd]; push_cast; linear_combination (-(2 * π)) * hk)).1.2
    rw [zero_add] at this
    convert this using 3
    congr 1; ring

/-- (3.15) at the two arcs of the terminal pair, at the height y above the midline. -/
theorem arcsT_lim (hL : IsLen α Λ) {H : ℕ → ℝ → ℝ} {x s : ℝ} {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} (h : PtF α H Λ x s N e q)
    (hJ : Complete α J) (h2 : (J:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| < π * (row α J).c)
    (hs : s = y - π * (1 - (row α J).σ * (row α J).A) - π) :
    Tendsto (fun k => lg (N k) (Fu (e k) (q k) 0 (row α J).u)) atTop
      (𝓝 (Th x (y + (row α J).σ * π * (row α J).A) + JU α H J x y)) ∧
    Tendsto (fun k => lg (N k) (Fu (e k) (q k) (row α J).u ((row α J).u + (row α J).v))) atTop
      (𝓝 (Th x (y - (row α J).σ * π * (row α J).c) + JV α H J x y)) := by
  obtain ⟨tU, tV⟩ := Ptw.ty_row hL h hJ.one_le h2
  obtain ⟨⟨m, hm⟩, -⟩ := phase_int α J
  have hA : (row α J).A = (row α J).c := by rw [(row_data hL hJ.one_le h2).2.2.1, hJ.d_last, add_zero]
  constructor
  · have := (tU.ab 0 (-1) y hy (by rw [hs]; push_cast; ring)).1.2
    rwa [zero_add] at this
  · have := (tV.ab (row α J).u (m - 1) y (by rwa [hA]) (by
      rw [hs, hA]; rw [hA] at hm; push_cast; linear_combination (2 * π) * hm)).1.2
    rwa [← sub_eq_add_neg] at this

end Plane

/-! ### (6.1) in the easy plane -/

section PlaneProb
open Ang Plane Smooth
variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

/-- The height t_u + 2v_ra of the real line of (6.1) above the spectral parameter of the edge -v_r, t_u = π(1-σ_rA_r), a = πα. -/
def hgtO (α : ℝ) (r : ℕ) : ℝ := π * (1 - (row α r).σ * (row α r).A) + 2 * (row α r).v * (π*α)

/-- The height t_u = π(1-σA) of the real line above the spectral parameter of the edge 0 for the terminal pair. -/
def hgtT (α : ℝ) (J : ℕ) : ℝ := π * (1 - (row α J).σ * (row α J).A)

/-- -2σS_A + X_u + X_{D+v} - 2C_dX_v at x, for the row r and the hole functions H. -/
def rowO (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  -(2 * (row α r).σ * KK (row α r).A x) + (mulC (XUh α H r) 0 x).re + (mulC (XDh α H (r+1)) 0 x).re -
    2 * (mulC (XVh α H r) (π * (row α r).d) x).re

/-- -2σS_c + X_u - X_v at x, for the last row J and the hole functions H. -/
def rowT (α : ℝ) (H : ℕ → ℝ → ℝ) (J : ℕ) (x : ℝ) : ℝ :=
  -(2 * (row α J).σ * KK (row α J).c x) + (mulC (XUh α H J) 0 x).re - (mulC (XVh α H J) 0 x).re

/-- The second equality of (6.1) for an ordinary row: -2σS_A + X_u + X_{D+v} - 2C_dX_v = -2σT_r at every real x. -/
theorem rowO_eq (hL : IsLen α Λ) (b z : ℝ) {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) (x : ℝ) :
    rowO α (hE Λ α b z) r x = -(2 * (row α r).σ * TE α b z r x) := by
  have a := (psO_deriv hL (eq_reg hL b z) h1 h2 x).unique (psi_ordinary hL b z h1 h2 x).2
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  unfold rowO
  linear_combination a - π * ((mulC (XUh α (hE Λ α b z) r) 0 x).re + (mulC (XDh α (hE Λ α b z) (r+1)) 0 x).re -
    2 * (mulC (XVh α (hE Λ α b z) r) (π * (row α r).d) x).re) * sg_sq α r

/-- The second equality of (6.1) for the terminal pair: -2σS_c + X_u - X_v = -2σT_J at every real x. -/
theorem rowT_eq (hJ : Complete α J) (b z : ℝ) (x : ℝ) :
    rowT α (hE J α b z) J x = -(2 * (row α J).σ * TE α b z J x) := by
  have a := (psT_deriv hJ (eq_reg hJ.isLen b z) x).unique (psi_terminal hJ b z x).2
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  unfold rowT
  linear_combination a - π * ((mulC (XUh α (hE J α b z) J) 0 x).re - (mulC (XVh α (hE J α b z) J) 0 x).re) * sg_sq α J

theorem sph_mass (ρ : Measure Cyl) [IsFiniteMeasure ρ] : (((sph ρ).mass : NNReal) : ℝ) = ρ.real univ := by
  rw [measureReal_def, ← sph_univ, ← FiniteMeasure.ennreal_mass]; rfl

theorem mass_lim {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)] {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (m k)) atTop (𝓝 (sph m₀))) : Tendsto (fun k => (m k).real univ) atTop (𝓝 (m₀.real univ)) := by
  have h8 := NNReal.tendsto_coe.2 h.mass
  rw [sph_mass m₀] at h8
  exact h8.congr fun k => sph_mass _

theorem sinh_eta (t : ℝ) : (Complex.sinh ((t : ℝ) * Complex.I)).re = 0 := by
  rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

theorem VC_meas_plane (μ : Measure Cyl) [IsFiniteMeasure μ] : Measurable fun w : ℂ => VC μ ((w.im : ℝ) : Circ) w.re := by
  have h1 : Measurable fun w : ℂ => (((w.im : ℝ) : Circ), w.re) :=
    ((AddCircle.continuous_mk' (2*π)).measurable.comp Complex.measurable_im).prodMk Complex.measurable_re
  have h2 := (Lim.VC_meas μ).comp h1
  exact h2

theorem Qplane_ae (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) : ∀ᵐ w : ℂ, Qplane r w ≠ 0 ∧
    lg N (Qplane r w) = VC (rootM N (cylP ∘ r)) ((w.im : ℝ) : Circ) w.re + κplane N r := by
  filter_upwards [ae_toC (ae_not_rootP r) 0] with w hw
  have h1 := Qplane_lg_wL N r (u := w.im) hw
  rw [wL_eq] at h1
  exact h1

/-- One arc of Ψ_U along a sequence of samples whose root measures converge. -/
theorem arc_plane (e : Ends) {n : ℕ → ℕ} (r : ∀ k, Fin (n k) → ℂ ⊕ Bool) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hφ1 : ∀ k, 1 ≤ φ k) {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h3 : Tendsto (fun k => sph (rootM (e.r * φ k) (cylP ∘ r k))) atTop (𝓝 (sph m₀)))
    {U : Set ℂ} (hU : IsOpen U) (h0 : ∀ w ∈ U, w.re ≠ 0) {F : ℕ → ℕ → ℕ → ℂ → ℂ} {S : Finset (ℕ × ℕ)}
    (hZ : ∀ k, ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r k)) (π*α) S U (F k))
    {i j : ℕ} (hij : i < j) (hS : (i,j) ∈ S) {ψ : ℂ → ℝ} (har : HarmonicOnNhd ψ U)
    (hae : ∀ᵐ w : ℂ, w ∈ U → Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ)
      (fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r k)) (π*α) i j w)) atTop (𝓝 (ψ w))) :
    NLim U (fun k => ((e.r * φ k : ℕ) : ℝ)) (fun k => F k i j) ψ := by
  have hh := fun l => nlim_h e Complex.differentiable_sinh Complex.differentiable_cosh (sinh_eta (π*α)) hU
    (fun w hw => reg_plane (h0 w hw)) hφ hφ1 l
  refine nlim_fused hU (fun k => ?_) (W := fun k w => VC (rootM (e.r * φ k) (cylP ∘ r k)) ((w.im : ℝ) : Circ) w.re)
    (κ := fun k => κplane (e.r * φ k) (r k)) (fun k => ?_) (LB_plane (mass_lim h3)) (fun k => ?_)
    (fun l k w hw => (hh l).1.ne k w hw) (fun l c R hc => (hh l).2 c R hc) hij (fun k w hw => ((hZ k _ hS).2 w hw).1)
    (fun k => (hZ k _ hS).1) (fun k w hw => ((hZ k _ hS).2 w hw).2) har hae
  · exact_mod_cast Nat.mul_pos e.r_pos (hφ1 k)
  · exact VC_meas_plane _
  · exact Qplane_ae _ _

theorem harm_Th2 (s C : ℝ) {U : Set ℂ} (hU : ∀ w ∈ U, w.re ≠ 0) : HarmonicOnNhd (fun w : ℂ => Th w.re (w.im + s + C)) U := by
  have h := (harm_Th (s + C)).mono (show U ⊆ {w | w.re ≠ 0} from hU)
  simpa only [add_assoc] using h

theorem harm_Th3 (s C : ℝ) {U : Set ℂ} (hU : ∀ w ∈ U, w.re ≠ 0) : HarmonicOnNhd (fun w : ℂ => Th w.re (w.im + s - C)) U := by
  simpa only [sub_eq_add_neg] using harm_Th2 s (-C) hU

theorem harm_h2 {G : ℝ → ℝ → ℝ} {b : ℝ} (h : HarmonicOnNhd (fun w : ℂ => G w.re w.im) {w | |w.im| < b}) (s C : ℝ) {U : Set ℂ}
    (hU : ∀ w ∈ U, |w.im + s + C| < b) : HarmonicOnNhd (fun w : ℂ => G w.re (w.im + s + C)) U := by
  have h1 := (harm_height h (s + C)).mono (show U ⊆ {w | |w.im + (s + C)| < b} from fun w hw => by
    rw [mem_ofPred_eq, ← add_assoc]; exact hU w hw)
  simpa only [add_assoc] using h1

theorem line_re (x s y : ℝ) : ((x : ℂ) - s * Complex.I + y * Complex.I).re = x := by simp

theorem line_im (x s y : ℝ) : ((x : ℂ) - s * Complex.I + y * Complex.I).im = y - s := by simp; ring

theorem DD_unit {ς : ℂ} (hς : ‖ς‖ = 1) (N : ℝ) (F : ℕ → ℕ → ℂ → ℂ) (u v : ℕ) (w : ℂ) :
    DD N (PsiT ς F u v) w = DD N (fun w => F 0 u w / F u (u+v) w) w := by
  unfold DD PsiT
  simp only [mul_div_assoc, norm_mul, hς, one_mul]

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] (hL : IsLen α Λ) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
  (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
  (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, I j x 0 = 0)
  (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
  {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  (h315 : LimitABp Λ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
    fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
include hL hI hI0 hId hr hν h315

/-- Events about Ψ_U whose arcs satisfy `ZeroFree` with probability tending to one have probability tending to zero if they are
excluded along every sequence of samples with the limits (3.15) at almost every point. -/
theorem prob_seq {S : Finset (ℕ × ℕ)} {U : Set ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      S U (F L ω)}) atTop (𝓝 0)) {B : ∀ L, Set (Ω L)}
    (hB : ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)) (m₀ : Measure Cyl) (_ : IsFiniteMeasure m₀), Tendsto φ atTop atTop → (∀ k, 1 ≤ φ k) →
      (∀ k, ω k ∈ B (φ k)) → (∀ k, ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r (φ k) (ω k)))
        (π*α) S U (F (φ k) (ω k))) →
      Tendsto (fun k => sph (rootM (e.r * φ k) (cylP ∘ r (φ k) (ω k)))) atTop (𝓝 (sph m₀)) →
      (∀ᵐ w : ℂ, PtF α (hE Λ α b z) Λ w.re (w.im - π) (fun k => ((e.r * φ k : ℕ) : ℝ))
        (fun k l => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k) l w)
        (fun k l => Qplane (r (φ k) (ω k)) (w + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I))) → False) :
    Tendsto (fun L => P L (B L)) atTop (𝓝 0) := by
  refine prob_split P (G := fun L => {ω | 1 ≤ L ∧ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
    (Qplane (r L ω)) (π*α) S U (F L ω)}) ?_ (hZ.congr' ?_)
  · refine XiP.seq_core P hL b z hI hI0 hId e r hr hν h315 fun φ ω m₀ hm₀ hφ h3 _ _ _ h7 => ?_
    by_contra hcon
    have h : ∀ k, ω k ∈ B (φ k) ∩ {ω | 1 ≤ φ k ∧ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k))
      (Qplane (r (φ k) ω)) (π*α) S U (F (φ k) ω)} := fun k => by_contra fun h => hcon ⟨k, h⟩
    refine hB φ ω m₀ hm₀ hφ.tendsto_atTop (fun k => (h k).2.1) (fun k => (h k).1) (fun k => (h k).2.2) h3 ?_
    filter_upwards [ae_toC h7 (-π)] with w hw
    have ew : wL (w.re, π + (w.im + -π)) = w := by rw [show π + (w.im + -π) = w.im by ring]; exact wL_eq w
    rw [ew] at hw
    exact hw.toPtF
  · filter_upwards [eventually_ge_atTop 1] with L hL1
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_and, hL1, true_implies]

/-- **(6.1), ordinary rows, 0 < α < 1/2**: if 0 ∉ (x₁-τ,x₂+τ), if (3.15) holds, and if the four products F_ij of Ψ_U are
holomorphic and zero-free on the rectangle of half-width τ about [x₁,x₂] with probability tending to one, then
𝔇Ψ_U = (πrL)⁻¹ ∂_y log|Ψ_U| tends in probability to -2σS_A + X_u + X_{D+v} - 2C_dX_v = -2σT_R, uniformly on [x₁,x₂]. -/
theorem DPsi_ordinary {R : ℕ} (h1 : 1 ≤ R) (h2 : ((R+1:ℕ):ℕ∞) ≤ Λ) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {x₁ x₂ τ : ℝ} (hτ : 0 < τ)
    (h0 : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsO (row α R).u (row α R).v) (Rect x₁ x₂ (hgtO α R) τ) (F L ω)}) atTop (𝓝 0)) :
    (∀ x, rowO α (hE Λ α b z) R x = -(2 * (row α R).σ * TE α b z R x)) ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ)
        (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α R).u (row α R).v)
        ((x : ℂ) - hgtO α R * Complex.I) - rowO α (hE Λ α b z) R x|}) atTop (𝓝 0) := by
  refine ⟨rowO_eq hL b z h1 h2, fun ε hε => ?_⟩
  refine prob_seq P hL b z hI hI0 hId e r hr hν h315 hZ fun φ ω m₀ hm₀ hφ hφ1 hB hZ' h3 h7 => ?_
  have hπ := Real.pi_pos
  obtain ⟨hc, hd, hA, hA1⟩ := row_data hL h1 (lt_of_succ h2).le
  have hc' := (row_data hL (show 1 ≤ R+1 by omega) h2).1
  have hr' := eq_reg hL b z
  have hv : 1 ≤ (row α R).v := ((hL.adm h1 (lt_of_succ h2).le).inv R le_rfl).v_pos
  have hu : 1 ≤ (row α R).u := u_pos α R h1
  obtain ⟨⟨m, hm⟩, ⟨k₀, hk₀⟩⟩ := phase_int α R
  set s₀ := hgtO α R with hs₀
  have es : s₀ = π * (1 - (row α R).σ * (row α R).A) + 2 * (row α R).v * (π*α) := rfl
  have hdd : (row α R).d = (row α R).A - (row α R).c := rfl
  set τ' := min τ (min (π * (row α R).c) (π * (row α (R+1)).c)) with hτ'
  have t0 : 0 < τ' := lt_min hτ (lt_min (by positivity) (by positivity))
  have t1 : τ' ≤ τ := min_le_left _ _
  have t2 : τ' ≤ π * (row α R).c := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : τ' ≤ π * (row α (R+1)).c := (min_le_right _ _).trans (min_le_right _ _)
  set U := Rect x₁ x₂ s₀ τ' with hUdef
  have hU : IsOpen U := Rect_open _ _ _ _
  have hU0 : ∀ w ∈ U, w.re ≠ 0 := fun w hw => h0 w.re ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  have hUZ : ∀ k, ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r (φ k) (ω k))) (π*α)
      (arcsO (row α R).u (row α R).v) U (F (φ k) (ω k)) := fun k => (hZ' k).mono (Rect_mono t1)
  have bd : |(row α R).σ * π * (row α R).d| = π * (row α R).d := by rw [mul_assoc, sg_abs', abs_of_nonneg (by positivity)]
  have hlim := h7.mono fun w hw (hwU : w ∈ U) => arcs_lim hL hw h1 h2 (y := w.im + s₀) (hwU.2.trans_le t2) (hwU.2.trans_le t3)
    (by rw [es]; ring)
  obtain ⟨hJU, hJV⟩ := harm_UV hL b z h1 (lt_of_succ h2).le
  have hJD := (exists_I hL b z (show 1 ≤ R+1 by omega) h2).1
  have nU := arc_plane e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := (row α R).v) (j := (row α R).u + (row α R).v)
    (by omega) (by simp [arcsO])
    (ψ := fun w => Th w.re (w.im + s₀ + (row α R).σ * π * (row α R).A) + JU α (hE Λ α b z) R w.re (w.im + s₀))
    ((harm_Th2 s₀ _ hU0).add ((harm_height hJU s₀).mono fun w hw => hw.2.trans_le t2)) (hlim.mono fun w hw hwU => (hw hwU).1)
  have nZ := arc_plane e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := 0) (j := (row α R).u + 2 * (row α R).v)
    (by omega) (by simp [arcsO])
    (ψ := fun w => Th w.re (w.im + s₀ + ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) +
      JD α (hE Λ α b z) (R+1) w.re (w.im + s₀))
    ((harm_Th2 s₀ _ hU0).add ((harm_height hJD s₀).mono fun w hw => hw.2.trans_le t3)) (hlim.mono fun w hw hwU => (hw hwU).2.1)
  have nP := arc_plane e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := (row α R).u + (row α R).v + 1)
    (j := (row α R).u + 2 * (row α R).v + 1) (by omega) (by simp [arcsO])
    (ψ := fun w => Th w.re (w.im + s₀ - ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) -
      JV α (hE Λ α b z) R w.re (w.im + s₀ - (row α R).σ * π * (row α R).d))
    ((harm_Th3 s₀ _ hU0).sub (by
      have h := harm_h2 hJV s₀ (-((row α R).σ * π * (row α R).d)) (U := U) fun w hw => by
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_neg, bd, hA, mul_add]; linarith [hw.2]
      simpa only [sub_eq_add_neg] using h)) (hlim.mono fun w hw hwU => (hw hwU).2.2.1)
  have nM := arc_plane e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := 0) (j := (row α R).v) (by omega) (by simp [arcsO])
    (ψ := fun w => Th w.re (w.im + s₀ + ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) +
      JV α (hE Λ α b z) R w.re (w.im + s₀ + (row α R).σ * π * (row α R).d))
    ((harm_Th2 s₀ _ hU0).add (harm_h2 hJV s₀ _ fun w hw => by
      refine (abs_add_le _ _).trans_lt ?_
      rw [bd, hA, mul_add]; linarith [hw.2])) (hlim.mono fun w hw hwU => (hw hwU).2.2.2)
  have hh := fun l => (nlim_h e Complex.differentiable_sinh Complex.differentiable_cosh (sinh_eta (π*α)) hU
    (fun w hw => reg_plane (hU0 w hw)) hφ hφ1 l).1
  have tot := ((nU.mul nZ hU).mul nP hU).div
    (((hh ((row α R).u + (row α R).v)).mul (hh ((row α R).u + 2 * (row α R).v)) hU).mul nM hU) hU
  refine NLim.contra tot t0 (D := rowO α (hE Λ α b z) R) (fun x _ => ?_) hε hB
  have hdv := (psO_deriv hL hr' h1 h2 x).congr_deriv (g' := π * rowO α (hE Λ α b z) R x) (by
    unfold rowO
    linear_combination (π * ((mulC (XUh α (hE Λ α b z) R) 0 x).re + (mulC (XDh α (hE Λ α b z) (R+1)) 0 x).re -
      2 * (mulC (XVh α (hE Λ α b z) R) (π * (row α R).d) x).re)) * sg_sq α R)
  refine hdv.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  have e1 : Th x (y - s₀ + 2 * (((row α R).u + (row α R).v : ℕ) : ℝ) * (π*α) - π) =
      Th x (y - π * ((row α R).σ * (row α R).A)) := by
    rw [← Th_per x (y - π * ((row α R).σ * (row α R).A)) (m - 1)]
    congr 1; rw [es]; push_cast; linear_combination (2 * π) * hm
  have e2 : Th x (y - s₀ + 2 * (((row α R).u + 2 * (row α R).v : ℕ) : ℝ) * (π*α) - π) =
      Th x (y - ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) := by
    rw [← Th_per x (y - ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) (m - 1 + k₀)]
    congr 1; rw [es, hdd]; push_cast; linear_combination (2 * π) * hm + (2 * π) * hk₀
  beta_reduce
  simp only [edge_Th, line_re, line_im, sub_add_cancel]
  rw [e1, e2]
  unfold psO
  rw [show π * ((row α R).σ * (row α R).A) = (row α R).σ * π * (row α R).A by ring]
  ring

/-- **(6.1), the terminal pair, α = p/s ≤ 1/2**: under the same premises for the two products F_{0,u}, F_{u,s} of
Ψ_U = ω_*F_{0,u}/F_{u,s}, |ω_*| = 1, 𝔇Ψ_U tends in probability to -2σS_c + X_u - X_v = -2σT_J, uniformly on [x₁,x₂]. -/
theorem DPsi_terminal (hΛ : Λ = J) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {ς : ∀ L, Ω L → ℂ} (hς : ∀ L ω, ‖ς L ω‖ = 1)
    {x₁ x₂ τ : ℝ} (hτ : 0 < τ) (h0 : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsT (row α J).u (row α J).v) (Rect x₁ x₂ (hgtT α J) τ) (F L ω)}) atTop (𝓝 0)) :
    (∀ x, rowT α (hE Λ α b z) J x = -(2 * (row α J).σ * TE α b z J x)) ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ) (PsiT (ς L ω) (F L ω) (row α J).u (row α J).v)
        ((x : ℂ) - hgtT α J * Complex.I) - rowT α (hE Λ α b z) J x|}) atTop (𝓝 0) := by
  subst hΛ
  have hJ := hL.complete
  refine ⟨rowT_eq hJ b z, fun ε hε => ?_⟩
  refine prob_seq P hL b z hI hI0 hId e r hr hν h315 hZ fun φ ω m₀ hm₀ hφ hφ1 hB hZ' h3 h7 => ?_
  have hπ := Real.pi_pos
  obtain ⟨hc, hd, hA', hA1⟩ := row_data hL hJ.one_le le_rfl
  have hA : (row α J).A = (row α J).c := by rw [hA', hJ.d_last, add_zero]
  have hv : 1 ≤ (row α J).v := (hJ.inv J le_rfl).v_pos
  have hu : 1 ≤ (row α J).u := u_pos α J hJ.one_le
  set s₀ := hgtT α J with hs₀
  have es : s₀ = π * (1 - (row α J).σ * (row α J).A) := rfl
  set τ' := min τ (π * (row α J).c) with hτ'
  have t0 : 0 < τ' := lt_min hτ (by positivity)
  have t1 : τ' ≤ τ := min_le_left _ _
  have t2 : τ' ≤ π * (row α J).c := min_le_right _ _
  set U := Rect x₁ x₂ s₀ τ' with hUdef
  have hU : IsOpen U := Rect_open _ _ _ _
  have hU0 : ∀ w ∈ U, w.re ≠ 0 := fun w hw => h0 w.re ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  have hUZ : ∀ k, ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r (φ k) (ω k))) (π*α)
      (arcsT (row α J).u (row α J).v) U (F (φ k) (ω k)) := fun k => (hZ' k).mono (Rect_mono t1)
  have hlim := h7.mono fun w hw (hwU : w ∈ U) => arcsT_lim hL hw hJ le_rfl (y := w.im + s₀) (hwU.2.trans_le t2) (by rw [es]; ring)
  obtain ⟨hJU, hJV⟩ := harm_UV hL b z hJ.one_le le_rfl
  have nU := arc_plane e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := 0) (j := (row α J).u) (by omega) (by simp [arcsT])
    (ψ := fun w => Th w.re (w.im + s₀ + (row α J).σ * π * (row α J).A) + JU α (hE J α b z) J w.re (w.im + s₀))
    ((harm_Th2 s₀ _ hU0).add ((harm_height hJU s₀).mono fun w hw => hw.2.trans_le t2)) (hlim.mono fun w hw hwU => (hw hwU).1)
  have nV := arc_plane e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := (row α J).u) (j := (row α J).u + (row α J).v)
    (by omega) (by simp [arcsT])
    (ψ := fun w => Th w.re (w.im + s₀ - (row α J).σ * π * (row α J).c) + JV α (hE J α b z) J w.re (w.im + s₀))
    ((harm_Th3 s₀ _ hU0).add ((harm_height hJV s₀).mono fun w hw => by rw [hA]; exact hw.2.trans_le t2))
    (hlim.mono fun w hw hwU => (hw hwU).2)
  refine NLim.contra (nU.div nV hU) t0 (D := rowT α (hE J α b z) J) (fun x _ => ?_) hε fun k => ?_
  · have hdv := (psT_deriv hJ (eq_reg hL b z) x).congr_deriv (g' := π * rowT α (hE J α b z) J x) (by
      unfold rowT
      linear_combination (π * ((mulC (XUh α (hE J α b z) J) 0 x).re - (mulC (XVh α (hE J α b z) J) 0 x).re)) * sg_sq α J)
    refine hdv.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    beta_reduce
    simp only [line_re, line_im, sub_add_cancel]
    unfold psT
    rw [show π * ((row α J).σ * (row α J).c) = (row α J).σ * π * (row α J).c by ring, hA]
    ring
  · obtain ⟨x, hx, h1⟩ := hB k
    rw [DD_unit (hς _ _)] at h1
    exact ⟨x, hx, h1⟩

end PlaneProb

/-! ### (6.1) for Δ ≥ 1 -/

section Axis
open Lim Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Axis.Chars X μ}
  (h : Axis.Heights M Γ)
  {mX : Measure ℝ} [SFinite mX] [IsFiniteMeasureOnCompacts (mX.prod (volume : Measure ℝ))] {pr : ℝ → X}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- Events have probabilities tending to zero if they are excluded along every sequence of samples for which the densities of
the roots converge and (3.15) holds at almost every point of the strip, for all arcs. -/
theorem seq_AB {I : ℕ → X → ℝ → ℝ} {N : ℕ → ℝ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : LimitAB h P I pr mX N F)
    {mass : ∀ L, Ω L → ℝ} {ν : ℝ} (hmass : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |mass L ω - ν|}) atTop (𝓝 0))
    {B : ∀ L, Set (Ω L)}
    (hB : ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)), StrictMono φ → Tendsto (fun k => mass (φ k) (ω k)) atTop (𝓝 ν) →
      (∀ i j : ℕ, i < j → ∀ᵐ p ∂(mX.prod volume), |p.2| < h.t →
        Tendsto (fun k => lg (N (φ k)) (F (φ k) (ω k) i j (wL (p.1, p.2 - (i+j)*h.t)))) atTop
          (𝓝 (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2))) → ∃ k, ω k ∉ B (φ k)) :
    Tendsto (fun L => P L (B L)) atTop (𝓝 0) := by
  classical
  have ht := h.t_pos
  let a : (ℕ × ℕ × ℕ) ⊕ ℕ → ∀ L, Ω L → ℝ≥0∞ := Sum.elim
    (fun s L ω => if s.1 < s.2.1 then
      (mX.prod volume) (Fail h I pr (N L) (F L ω) s.1 s.2.1 (Kbox h.t s.2.2) (1/((s.2.2:ℝ)+1))) else 0)
    (fun n L ω => {ω | 1/((n:ℝ)+1) ≤ |mass L ω - ν|}.indicator 1 ω)
  have ha : ∀ i, Tendsto (fun L => ∫⁻ ω, a i L ω ∂P L) atTop (𝓝 0) := by
    rintro (⟨i, j, n⟩ | n)
    · by_cases hij : i < j
      · have h1 := hF i j hij (Kbox h.t n) (Kbox_compact _ _) (fun p hp => Kbox_lt ht hp) (1/((n:ℝ)+1)) (by positivity)
        refine h1.congr fun L => ?_
        simp only [a, Sum.elim_inl, ite_eq_left hij]
      · refine tendsto_const_nhds.congr fun L => ?_
        simp only [a, Sum.elim_inl, ite_eq_right hij, lintegral_zero]
    · refine (hmass (1/((n:ℝ)+1)) (by positivity)).congr fun L => ?_
      simp only [a, Sum.elim_inr]
      rw [lintegral_indicator_one (MeasurableSet.of_discrete)]
  have hf : ∀ i L ω, a i L ω ≠ ⊤ := by
    rintro (⟨i, j, n⟩ | n) L ω
    · simp only [a, Sum.elim_inl]
      split_ifs
      · refine ne_top_of_le_ne_top (Kbox_compact h.t n).measure_lt_top.ne (measure_mono fun p hp => hp.1)
      · simp
    · simp only [a, Sum.elim_inr]
      by_cases hω : ω ∈ {ω | 1/((n:ℝ)+1) ≤ |mass L ω - ν|}
      · rw [indicator_of_mem hω]; simp
      · rw [indicator_of_notMem hω]; simp
  refine prob_core' P ha hf fun φ ω hφ hsum => hB φ ω hφ ?_ fun i j hij => ?_
  · rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hsum (.inr n))
    have h2 := h1.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ≥0∞) < 1))
    obtain ⟨k₀, h3⟩ := eventually_atTop.1 h2
    refine ⟨k₀, fun k hk => ?_⟩
    have h4 := h3 k (by omega)
    rw [Real.dist_eq]
    refine lt_trans (not_le.1 fun h5 => ?_) hn
    simp only [a, Sum.elim_inr] at h4
    rw [indicator_of_mem (by exact h5)] at h4
    exact lt_irrefl _ h4
  · have h1 : ∀ᵐ p ∂(mX.prod volume), ∀ n : ℕ, ∀ᶠ k in atTop,
        p ∉ Fail h I pr (N (φ k)) (F (φ k) (ω k)) i j (Kbox h.t n) (1/((n:ℝ)+1)) := by
      refine ae_all_iff.2 fun n => ae_eventually_notMem ?_
      have h2 := hsum (.inl (i, j, n))
      simp only [a, Sum.elim_inl, ite_eq_left hij] at h2
      exact h2
    filter_upwards [h1] with p hp hpt
    have h2 : ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop,
        |lg (N (φ k)) (F (φ k) (ω k) i j (wL (p.1, p.2 - (i+j)*h.t))) -
          (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2)| < 1/((n:ℝ)+1) := by
      filter_upwards [Kbox_mem ht hpt] with n hn
      filter_upwards [hp n] with k hk
      by_contra h3
      exact hk ⟨hn, fun h4 => h3 h4.2⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, h3, h4⟩ := (h2.and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))).exists
    filter_upwards [h3] with k hk
    rw [Real.dist_eq]
    exact hk.trans h4

section Core
variable {s c : ℂ → ℂ} {η : ℂ}

theorem h_lim (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {w : ℂ} (hw : EdgeReg s c η w) (l : ℕ) :
    Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (e.h s c η (φ k) l w)) atTop (𝓝 (Real.log ‖s (w/2 + l*η)‖)) := by
  have h1 := (c₀_good e hs hc hη (U := {w}) (by rintro _ rfl; exact hw) l).1 w rfl
  have h2 : Tendsto (fun k => e.r * φ k) atTop atTop := e.tendsto_rL.comp hφ
  refine (edge_lim h2 (c := fun _ => e.c₀ s c η l w) (hw.s_ne l) (fun _ => h1) (edge_fixed h2 _)).2.congr fun k => ?_
  rw [e.h_eq]

/-- The product Ψ_U for Δ ≥ 1, u = j and v = 1, along a sequence of samples. -/
theorem axis_core (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0) {U : Set ℂ} (hU : IsOpen U)
    (hreg : ∀ w ∈ U, EdgeReg s c η w) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hφ1 : ∀ k, 1 ≤ φ k) {Q : ℕ → ℂ → ℂ}
    {W : ℕ → ℂ → ℝ} {κ : ℕ → ℝ} (hW : ∀ k, Measurable (W k)) (hLB : LB W)
    (hQ : ∀ k, ∀ᵐ w, Q k w ≠ 0 ∧ lg ((e.r * φ k : ℕ) : ℝ) (Q k w) = W k w + κ k) {t : ℝ} {j : ℕ} (hj : 1 ≤ j)
    {F : ℕ → ℕ → ℕ → ℂ → ℂ} (hZ : ∀ k, ZeroFree (e.h s c η (φ k)) (Q k) t (arcsO j 1) U (F k)) {ψ₁ ψ₂ : ℂ → ℝ}
    (h1 : HarmonicOnNhd ψ₁ U) (h2 : HarmonicOnNhd ψ₂ U)
    (a1 : ∀ᵐ w, w ∈ U → Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (fused (e.h s c η (φ k)) (Q k) t 1 (j+1) w)) atTop
      (𝓝 (Real.log ‖s (w/2 + (1:ℕ)*η)‖ + ψ₁ w)))
    (a2 : ∀ᵐ w, w ∈ U → Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (fused (e.h s c η (φ k)) (Q k) t 0 (j+2) w)) atTop
      (𝓝 (Real.log ‖s (w/2 + (0:ℕ)*η)‖ + ψ₂ w))) :
    NLim U (fun k => ((e.r * φ k : ℕ) : ℝ)) (fun k => PsiO (e.h s c η (φ k)) (F k) j 1)
      (fun w => Real.log ‖s (w/2 + (1:ℕ)*η)‖ - Real.log ‖s (w/2 + (j+1:ℕ)*η)‖ + ψ₁ w + ψ₂ w) := by
  have hh := fun l => nlim_h e hs hc hη hU hreg hφ hφ1 l
  have hQ' : ∀ᵐ w, ∀ l k : ℕ, Q k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun k => (ae_shiftC (hQ k) _).mono fun w hw => hw.1
  have gen : ∀ {i i' : ℕ}, i < i' → (i, i') ∈ arcsO j 1 → ∀ {ψ : ℂ → ℝ}, HarmonicOnNhd ψ U →
      (∀ᵐ w, w ∈ U → Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (fused (e.h s c η (φ k)) (Q k) t i i' w)) atTop (𝓝 (ψ w))) →
      NLim U (fun k => ((e.r * φ k : ℕ) : ℝ)) (fun k => F k i i') ψ := fun {i i'} hii hS {ψ} har hae =>
    nlim_fused hU (fun k => by exact_mod_cast Nat.mul_pos e.r_pos (hφ1 k)) hW hLB hQ (fun l k w hw => (hh l).1.ne k w hw)
      (fun l c R hc => (hh l).2 c R hc) hii (fun k w hw => ((hZ k _ hS).2 w hw).1) (fun k => (hZ k _ hS).1)
      (fun k w hw => ((hZ k _ hS).2 w hw).2) har hae
  have one : ∀ i : ℕ, ∀ᵐ w, w ∈ U → Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (fused (e.h s c η (φ k)) (Q k) t i (i+1) w)) atTop
      (𝓝 (Real.log ‖s (w/2 + i*η)‖)) := fun i => by
    filter_upwards [hQ'] with w hw hwU
    refine (h_lim e hs hc hη hφ (hreg w hwU) i).congr fun k => ?_
    unfold fused
    rw [Fu_succ fun l => hw l k]
  have nU := gen (i := 1) (i' := j+1) (by omega) (by simp [arcsO]) ((hh 1).1.har.add h1) a1
  have nZ := gen (i := 0) (i' := j+2*1) (by omega) (by simp [arcsO]) ((hh 0).1.har.add h2) a2
  have nP := gen (i := j+1+1) (i' := j+2*1+1) (by omega) (by simp [arcsO]) (hh (j+1+1)).1.har (one (j+1+1))
  have nM := gen (i := 0) (i' := 1) (by omega) (by simp [arcsO]) (hh 0).1.har (one 0)
  have tot := ((nU.mul nZ hU).mul nP hU).div (((hh (j+1)).1.mul (hh (j+2*1)).1 hU).mul nM hU) hU
  have e1 : ((fun w => Real.log ‖s (w/2 + (1:ℕ)*η)‖ - Real.log ‖s (w/2 + (j+1:ℕ)*η)‖ + ψ₁ w + ψ₂ w) : ℂ → ℝ) = fun w =>
      Real.log ‖s (w/2 + (1:ℕ)*η)‖ + ψ₁ w + (Real.log ‖s (w/2 + (0:ℕ)*η)‖ + ψ₂ w) + Real.log ‖s (w/2 + (j+1+1:ℕ)*η)‖ -
        (Real.log ‖s (w/2 + (j+1:ℕ)*η)‖ + Real.log ‖s (w/2 + (j+2*1:ℕ)*η)‖ + Real.log ‖s (w/2 + (0:ℕ)*η)‖) := by
    funext w
    rw [show j+2*1 = j+1+1 by omega]; ring
  rw [e1]
  exact tot

end Core

/-- (6.1) for Δ ≥ 1 in the setting of the heights: the event that 𝔇Ψ_U differs from D by at least ε at some point of [x₁,x₂]
has probability tending to zero, if πD is the normal derivative of the limit of (rL)⁻¹log|Ψ_U|. -/
theorem DPsi_axis {s c : ℂ → ℂ} {η : ℂ} (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0)
    (hE : ∀ (w : ℂ) (l : ℕ), Real.log ‖s (w/2 + l*η)‖ = h.U (pr w.re) (w.im + 2*l*h.t)) (hU : ∀ x u, h.U x (-u) = h.U x u)
    {x₁ x₂ τ : ℝ} (hτ : 0 < τ) (hreg : ∀ w : ℂ, w.re ∈ Ioo (x₁ - τ) (x₂ + τ) → EdgeReg s c η w)
    (hmX : (volume.restrict (Ioo (x₁ - τ) (x₂ + τ))).prod (volume : Measure ℝ) ≪ mX.prod volume)
    {I : ℕ → X → ℝ → ℝ} (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+1) (pr w.re) w.im) {w | |w.im| < h.t})
    {Q : ∀ L, Ω L → ℂ → ℂ} {W : ∀ L, Ω L → ℂ → ℝ} {κ : ∀ L, Ω L → ℝ}
    (hQ : ∀ L ω, ∀ᵐ w, Q L ω w ≠ 0 ∧ lg ((e.r * L : ℕ) : ℝ) (Q L ω w) = W L ω w + κ L ω) (hW : ∀ L ω, Measurable (W L ω))
    {mass : ∀ L, Ω L → ℝ} {ν : ℝ} (hmass : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |mass L ω - ν|}) atTop (𝓝 0))
    (hLB : ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)), Tendsto (fun k => mass (φ k) (ω k)) atTop (𝓝 ν) → LB fun k => W (φ k) (ω k))
    (h315 : LimitAB h P I pr mX (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => fused (e.h s c η L) (Q L ω) h.t) (j : ℕ)
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h s c η L) (Q L ω) h.t (arcsO (j+1) 1) (Rect x₁ x₂ ((j+3:ℕ)*h.t) τ) (F L ω)})
      atTop (𝓝 0)) {D : ℝ → ℝ} (hD : ∀ x, HasDerivAt (psA h I (j+1) (pr x)) (π * D x) 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ) (PsiO (e.h s c η L) (F L ω) (j+1) 1)
      ((x : ℂ) - ((j+3:ℕ)*h.t : ℝ) * Complex.I) - D x|}) atTop (𝓝 0) := by
  refine prob_split P (G := fun L => {ω | 1 ≤ L ∧ ZeroFree (e.h s c η L) (Q L ω) h.t (arcsO (j+1) 1) (Rect x₁ x₂ ((j+3:ℕ)*h.t) τ)
    (F L ω)}) ?_ (hZ.congr' ?_)
  swap
  · filter_upwards [eventually_ge_atTop 1] with L hL1
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_and, hL1, true_implies]
  refine seq_AB h P h315 hmass fun φ ω hφ hm h3 => ?_
  by_contra hcon
  have hB : ∀ k, ω k ∈ {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * φ k : ℕ) : ℝ) (PsiO (e.h s c η (φ k)) (F (φ k) ω) (j+1) 1)
      ((x : ℂ) - ((j+3:ℕ)*h.t : ℝ) * Complex.I) - D x|} ∩
      {ω | 1 ≤ φ k ∧ ZeroFree (e.h s c η (φ k)) (Q (φ k) ω) h.t (arcsO (j+1) 1) (Rect x₁ x₂ ((j+3:ℕ)*h.t) τ) (F (φ k) ω)} :=
    fun k => by_contra fun h => hcon ⟨k, h⟩
  have ht := h.t_pos
  set s₀ : ℝ := (j+3:ℕ)*h.t with hs₀
  have es : s₀ = (j+3)*h.t := by rw [hs₀]; push_cast; ring
  set τ' := min τ h.t with hτ'
  have t0 : 0 < τ' := lt_min hτ ht
  have t1 : τ' ≤ τ := min_le_left _ _
  have t2 : τ' ≤ h.t := min_le_right _ _
  set U := Rect x₁ x₂ s₀ τ' with hUdef
  have hUo : IsOpen U := Rect_open _ _ _ _
  have hU1 : ∀ w ∈ U, w.re ∈ Ioo (x₁ - τ) (x₂ + τ) := fun w hw => ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  have lim : ∀ i i' : ℕ, i < i' → ((i:ℝ) + i')*h.t = s₀ → ∀ᵐ w : ℂ, w ∈ U →
      Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (fused (e.h s c η (φ k)) (Q (φ k) (ω k)) h.t i i' w)) atTop
        (𝓝 (Real.log ‖s (w/2 + i*η)‖ + I (i'-i) (pr w.re) (w.im + s₀))) := fun i i' hii hs' => by
    have b1 := hmX.ae_le (h3 i i' hii)
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.restrict_restrict_of_subset (subset_univ _),
      Measure.prod_restrict, ← Measure.volume_eq_prod] at b1
    have b2 := (ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).1 b1
    filter_upwards [ae_toC b2 s₀] with w hw hwU
    have b3 := hw ⟨hU1 w hwU, mem_univ _⟩ (hwU.2.trans_le t2)
    rw [hs', add_sub_cancel_right, wL_eq, show w.im + s₀ + ((i:ℝ) - i')*h.t = w.im + 2*i*h.t by rw [← hs']; ring, ← hE] at b3
    exact b3
  have hIU : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+1) (pr w.re) (w.im + s₀)) U := fun n =>
    (harm_height (G := fun x y => I (n+1) (pr x) y) (hI n) s₀).mono fun w hw => hw.2.trans_le t2
  have tot := axis_core (t := h.t) e hs hc hη hUo (fun w hw => hreg w (hU1 w hw)) hφ.tendsto_atTop (fun k => (hB k).2.1)
    (fun k => hW (φ k) (ω k)) (hLB φ ω hm) (fun k => hQ (φ k) (ω k)) (j := j+1) (by omega)
    (fun k => (hB k).2.2.mono (Rect_mono t1)) (hIU j) (hIU (j+2))
    (lim 1 (j+1+1) (by omega) (by rw [es]; push_cast; ring)) (lim 0 (j+1+2) (by omega) (by rw [es]; push_cast; ring))
  refine NLim.contra tot t0 (D := D) (fun x _ => ?_) hε fun k => (hB k).1
  refine (hD x).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [hE, hE, line_re, line_im, sub_add_cancel]
  unfold psA
  rw [← hU _ (((j+1:ℕ):ℝ) * h.t - y), show -(((j+1:ℕ):ℝ) * h.t - y) = y - s₀ + 2*((1:ℕ):ℝ)*h.t by rw [es]; push_cast; ring,
    show y - s₀ + 2*((j+1+1:ℕ):ℝ)*h.t = ((j+1:ℕ):ℝ) * h.t + y by rw [es]; push_cast; ring]

/-! ### Δ = 1 -/

theorem Qline_ae (N : ℕ) {n : ℕ} (r : Fin n → OnePoint ℂ) : ∀ᵐ w : ℂ, Qline r w ≠ 0 ∧
    lg N (Qline r w) = VL (rootM N r) w.re w.im + κline N r := by
  have h1 : ∀ᵐ w : ℂ, ∀ i, r i ≠ (w : OnePoint ℂ) := ae_all_iff.2 fun i => by
    generalize r i = p
    induction p using OnePoint.rec with
    | infty => exact Eventually.of_forall fun w => OnePoint.infty_ne_coe w
    | coe w' =>
      filter_upwards [Measure.ae_ne volume w'] with w hw h2
      exact hw (OnePoint.coe_injective h2).symm
  filter_upwards [h1] with w hw
  have h2 := Qline_lg N r hw
  have e : VL (rootM N r) w.re w.im = LogQuad.V (rootM N r) w := by unfold VL; rw [Complex.re_add_im]
  rw [e]
  exact h2

theorem VL_meas_line (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] : Measurable fun w : ℂ => VL μ w.re w.im := by
  have h2 := (VL_meas μ).comp (Complex.measurable_re.prodMk Complex.measurable_im)
  exact h2

theorem id_edge (w : ℂ) (l : ℕ) : Real.log ‖id (w/2 + l*Complex.I)‖ = ULine w.re (w.im + 2*l*1) := by
  unfold ULine
  congr 2
  conv_lhs => rw [← Complex.re_add_im w]
  rw [id]; push_cast; ring

/-- **(6.1), Δ = 1**, for the solution l, T of (4.2)-(4.4) and the functions I_n of (3.16): if 0 ∉ (x₁-τ,x₂+τ), if (3.15) holds,
and if the products F_ij of Ψ_U, u = j+1, v = 1, are holomorphic and zero-free on the rectangle of half-width τ about [x₁,x₂]
with probability tending to one, then 𝔇Ψ_U tends in probability to -2a_{j+1} + X_{j+1} + X_{j+3} = -2T_{j+1}, uniformly on
[x₁,x₂]. -/
theorem DPsi_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0) (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) w.re w.im) {w | |w.im| < 1})
    (h0 : ∀ n x, I (n+2) x 0 = 0) (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * lineModel.XAx (holes l T) (n+2) x) 0) (e : Ends)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1) (j : ℕ) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {x₁ x₂ τ : ℝ} (hτ : 0 < τ)
    (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 (arcsO (j+1) 1)
      (Rect x₁ x₂ ((j+3:ℕ)*1) τ) (F L ω)}) atTop (𝓝 0)) :
    (∀ x, -2 * lineModel.a (j+1) x + lineModel.XAx (holes l T) (j+1) x + lineModel.XAx (holes l T) (j+3) x = -2 * T (j+1) x) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ)
      (PsiO (e.h id (fun _ => 1) Complex.I L) (F L ω) (j+1) 1) ((x : ℂ) - ((j+3:ℕ)*1 : ℝ) * Complex.I) -
        (-2 * lineModel.a (j+1) x + lineModel.XAx (holes l T) (j+1) x + lineModel.XAx (holes l T) (j+3) x)|}) atTop (𝓝 0) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  have C := comp_solution lineModel hl hT
  refine ⟨fun x => X_psi C j x, fun ε hε => ?_⟩
  refine DPsi_axis (pr := id) (mX := volume) (s := id) (c := fun _ => 1) (η := Complex.I) lineHeights P e differentiable_id
    (differentiable_const _) Complex.I_re id_edge ULine_even hτ (fun w hw => reg_line (hx _ hw))
    (Measure.AbsolutelyContinuous.prod Measure.restrict_le_self.absolutelyContinuous Measure.AbsolutelyContinuous.rfl)
    (fun m => ?_) (fun L ω => Qline_ae (e.r * L) (r L ω)) (fun L ω => VL_meas_line _) hν
    (fun φ ω hm => LB_line (m := fun k => rootM (e.r * φ k) (r (φ k) (ω k))) (hm.congr fun k => (rootM_univ _ _).symm)) h315 j hZ
    (fun x => (psA_deriv lineHeights C h1 h0 hd j x).2.congr_deriv ?_) hε
  · cases m with
    | zero =>
      have e1 : (fun w : ℂ => I (0+1) (id w.re) w.im) = fun _ => 0 := funext fun w => h1 _ _
      rw [e1]; exact fun _ _ => harmonicAt_const _
    | succ m => exact hI m
  · linear_combination (-π) * X_psi C j x

/-! ### Δ > 1 -/

theorem Qcirc_ae (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) : ∀ᵐ w : ℂ, Qcirc r w ≠ 0 ∧
    lg N (Qcirc r w) = VC (rootM N (cyl ∘ r)) ((w.re : ℝ) : Circ) w.im + κcirc N r := by
  have h1 : ∀ᵐ p : ℝ × ℝ, ∀ i, p.2 ≠ Sum.elim Complex.im (fun _ => p.2 + 1) (r i) := by
    refine ae_all_iff.2 fun i => ?_
    rcases r i with w' | b
    · exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume w'.im)
    · exact ae_of_all _ fun p => (lt_add_one p.2).ne
  filter_upwards [ae_toC h1 0] with w hw
  have h2 := Qcirc_lg N r (p := (w.re, w.im)) (meas_kerCyl _ _) (by simpa using hw)
  rw [wL_eq] at h2
  exact h2

theorem VC_meas_circ (μ : Measure Cyl) [IsFiniteMeasure μ] : Measurable fun w : ℂ => VC μ ((w.re : ℝ) : Circ) w.im := by
  have h1 : Measurable fun w : ℂ => (((w.re : ℝ) : Circ), w.im) :=
    ((AddCircle.continuous_mk' (2*π)).measurable.comp Complex.measurable_re).prodMk Complex.measurable_im
  have h2 := (Lim.VC_meas μ).comp h1
  exact h2

theorem sin_edge (t : ℝ) (w : ℂ) (l : ℕ) :
    Real.log ‖Complex.sin (w/2 + l*(t*Complex.I))‖ = UCirc ((w.re : ℝ) : Circ) (w.im + 2*l*t) := by
  rw [UCirc_coe]
  unfold USin
  congr 3
  conv_lhs => rw [← Complex.re_add_im w]
  push_cast; ring

theorem sin_eta (t : ℝ) : (Complex.sin ((t : ℝ) * Complex.I)).re = 0 := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

theorem sin_ne {x : ℝ} (h0 : 0 < x) (h1 : x < 2*π) (h2 : x ≠ π) : Real.sin x ≠ 0 := by
  rcases lt_or_gt_of_ne h2 with h | h
  · exact (Real.sin_pos_of_pos_of_lt_pi h0 h).ne'
  · have h3 := Real.sin_pos_of_pos_of_lt_pi (x := x - π) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h3
    linarith

/-- **(6.1), Δ > 1**: the statement of `DPsi_isotropic` on the circle ℝ/2πℤ, with t = arcosh Δ, φ(w) = sin(w/2) and an interval
(x₁-τ,x₂+τ) in (0,2π) that does not contain π. -/
theorem DPsi_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) (w.re : Circ) w.im) {w | |w.im| < Real.arcosh Δ})
    (h0 : ∀ n x, I (n+2) x 0 = 0) (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * (circleModel Δ hΔ).XAx (holes l T) (n+2) x) 0)
    (e : Ends)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ))
    (j : ℕ) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {x₁ x₂ τ : ℝ} (hτ : 0 < τ)
    (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), 0 < x ∧ x < 2*π ∧ x ≠ π)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω))
      (Real.arcosh Δ) (arcsO (j+1) 1) (Rect x₁ x₂ ((j+3:ℕ)*Real.arcosh Δ) τ) (F L ω)}) atTop (𝓝 0)) :
    (∀ x : ℝ, -2 * (circleModel Δ hΔ).a (j+1) (x : Circ) + (circleModel Δ hΔ).XAx (holes l T) (j+1) (x : Circ) +
      (circleModel Δ hΔ).XAx (holes l T) (j+3) (x : Circ) = -2 * T (j+1) (x : Circ)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ)
      (PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (j+1) 1)
        ((x : ℂ) - ((j+3:ℕ)*Real.arcosh Δ : ℝ) * Complex.I) -
        (-2 * (circleModel Δ hΔ).a (j+1) (x : Circ) + (circleModel Δ hΔ).XAx (holes l T) (j+1) (x : Circ) +
          (circleModel Δ hΔ).XAx (holes l T) (j+3) (x : Circ))|}) atTop (𝓝 0) := by
  have C := comp_solution (circleModel Δ hΔ) hl hT
  refine ⟨fun x => X_psi C j _, fun ε hε => ?_⟩
  have hsub : Ioo (x₁ - τ) (x₂ + τ) ⊆ Ioc 0 (2*π) := fun x hx' => ⟨(hx x hx').1, (hx x hx').2.1.le⟩
  refine DPsi_axis (pr := fun x : ℝ => (x : Circ)) (mX := volume.restrict (Ioc (0:ℝ) (2*π))) (s := Complex.sin) (c := Complex.cos)
    (η := Real.arcosh Δ * Complex.I) (circHeights Δ hΔ) P e Complex.differentiable_sin Complex.differentiable_cos (sin_eta _)
    (sin_edge _) (fun x u => Lim.UCirc_even x u) hτ (fun w hw => reg_circ (sin_ne (hx _ hw).1 (hx _ hw).2.1 (hx _ hw).2.2))
    (Measure.AbsolutelyContinuous.prod (Measure.restrict_mono hsub le_rfl).absolutelyContinuous Measure.AbsolutelyContinuous.rfl)
    (fun m => ?_) (fun L ω => Qcirc_ae (e.r * L) (r L ω)) (fun L ω => VC_meas_circ _) hν
    (fun φ ω hm => LB_circ (m := fun k => rootM (e.r * φ k) (cyl ∘ r (φ k) (ω k))) (hm.congr fun k => (rootM_univ _ _).symm))
    h315 j hZ
    (fun x => (psA_deriv (circHeights Δ hΔ) C h1 h0 hd j (x : Circ)).2.congr_deriv ?_) hε
  · cases m with
    | zero =>
      have e1 : (fun w : ℂ => I (0+1) ((w.re : ℝ) : Circ) w.im) = fun _ => 0 := funext fun w => h1 _ _
      rw [e1]; exact fun _ _ => harmonicAt_const _
    | succ m => exact hI m
  · linear_combination (-π) * X_psi C j (x : Circ)

end Axis

#print axioms area_mean
#print axioms deriv_small
#print axioms nlim_of_ae
#print axioms nlim_fused
#print axioms PsiO_shift
#print axioms ne_of_p
#print axioms rowO_eq
#print axioms rowT_eq
#print axioms DPsi_ordinary
#print axioms DPsi_terminal
#print axioms seq_AB
#print axioms DPsi_axis
#print axioms DPsi_isotropic
#print axioms DPsi_easyAxis

end XXZ.AnnalsGibbs.TBA.Har
end
