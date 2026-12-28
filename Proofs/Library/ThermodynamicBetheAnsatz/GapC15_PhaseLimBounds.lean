import AnnalsGibbs.ClaudeTBASplitC5
import AnnalsGibbs.ClaudeTBAPairs
import Mathlib.Analysis.Calculus.LogDeriv

/-!
The derivative of the phase p_U = σ log Ψ_U/(2πi rL) near a real interval, for complex w (13b_precision.tex:60-61 and 76-78).

`Har.DPsi_ordinary` and its companions give the limit of 𝔇Ψ_U = -2σ Re p_U' on the real interval.  Here the same premises give
more: on a rectangle about the interval p_U' converges in probability, uniformly on compact subsets, to a holomorphic function
which on the real line is T_j (`PhaseLim`).  Consequently Re p_U' ≥ c₁ > 0 and |p_U'| ≤ C on a smaller closed rectangle, with
probability tending to one (`PhaseLim.bounds`).  This is the form in which the phases enter the count of the zeros of 1 + Ψ_U.

Proof: along a sequence of samples the normal derivatives of (rL)⁻¹ log|Ψ_U| converge uniformly on compact sets, that is, the
imaginary parts of the holomorphic functions Ψ_U'/(rLΨ_U).  By the Borel-Carathéodory inequality the real parts converge up to
constants, and the constants tend to zero because (rL)⁻¹ log|Ψ_U| converges at almost every point.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Har
open Seg Lim Axis Inv

/-! ### The complex gradient of a harmonic function -/

/-- ∂_xψ - i∂_yψ for a real function ψ of w = x + iy. -/
def cgrad (ψ : ℂ → ℝ) (w : ℂ) : ℂ := ((fderiv ℝ ψ w 1 : ℝ) : ℂ) - ((fderiv ℝ ψ w Complex.I : ℝ) : ℂ) * Complex.I

/-- If ψ = Re Φ near w then ∂_xψ - i∂_yψ = Φ'(w). -/
theorem cgrad_eq {ψ : ℂ → ℝ} {Φ : ℂ → ℂ} {p w : ℂ} (h : HasDerivAt Φ p w) (he : ∀ᶠ v in 𝓝 w, ψ v = (Φ v).re) :
    cgrad ψ w = p := by
  have h1 := (Complex.reCLM.hasFDerivAt (x := Φ w)).comp w h.complexToReal_fderiv
  have h2 : fderiv ℝ ψ w = Complex.reCLM.comp (p • (1 : ℂ →L[ℝ] ℂ)) :=
    (Filter.EventuallyEq.fderiv_eq (f₁ := ψ) (f := Complex.reCLM ∘ Φ) he).trans h1.fderiv
  unfold cgrad
  rw [h2]
  apply Complex.ext <;> simp

/-- A harmonic function on a disc is the real part of a holomorphic function Φ, and ∂_xψ - i∂_yψ = Φ' there. -/
theorem cgrad_local {ψ : ℂ → ℝ} {x : ℂ} {r : ℝ} (h : HarmonicOnNhd ψ (ball x r)) : ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (ball x r) ∧
    (∀ w ∈ ball x r, ψ w = (Φ w).re) ∧ ∀ w ∈ ball x r, cgrad ψ w = deriv Φ w := by
  obtain ⟨Φ, hΦ, he⟩ := h.exists_analyticOnNhd_ball_re_eq
  refine ⟨Φ, hΦ, fun w hw => (he hw).symm, fun w hw => cgrad_eq (hΦ w hw).differentiableAt.hasDerivAt ?_⟩
  exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun v hv => (he hv).symm

theorem cgrad_hol {ψ : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (h : HarmonicOnNhd ψ U) :
    DifferentiableOn ℂ (cgrad ψ) U := fun w hw => by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU w hw
  obtain ⟨Φ, hΦ, -, h2⟩ := cgrad_local (h.mono hrU)
  have h3 : cgrad ψ =ᶠ[𝓝 w] deriv Φ := Filter.eventually_of_mem (ball_mem_nhds w hr) h2
  exact (h3.differentiableAt_iff.2 (hΦ.deriv w (mem_ball_self hr)).differentiableAt).differentiableWithinAt

/-- If ψ vanishes on the line Im w = -s near x and has the normal derivative D there, then ∂_xψ - i∂_yψ = -iD at x - is. -/
theorem cgrad_real {ψ : ℂ → ℝ} {x s D : ℝ} (h : DifferentiableAt ℝ ψ ((x:ℂ) - s * Complex.I))
    (h0 : ∀ᶠ t : ℝ in 𝓝 x, ψ ((t:ℂ) - s * Complex.I) = 0)
    (hD : HasDerivAt (fun y : ℝ => ψ ((x:ℂ) - s * Complex.I + y * Complex.I)) D 0) :
    cgrad ψ ((x:ℂ) - s * Complex.I) = -(D * Complex.I) := by
  have a1 : HasDerivAt (fun t : ℝ => (t:ℂ) - s * Complex.I) 1 x := (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const _
  have a2 : HasDerivAt (fun t : ℝ => ψ ((t:ℂ) - s * Complex.I)) (fderiv ℝ ψ ((x:ℂ) - s * Complex.I) 1) x :=
    h.hasFDerivAt.comp_hasDerivAt x a1
  have a3 : fderiv ℝ ψ ((x:ℂ) - s * Complex.I) 1 = 0 := a2.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h0)
  have b1 : HasDerivAt (fun y : ℝ => (x:ℂ) - s * Complex.I + y * Complex.I) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const Complex.I).const_add ((x:ℂ) - s * Complex.I)
  have b2 : HasDerivAt (fun y : ℝ => ψ ((x:ℂ) - s * Complex.I + y * Complex.I))
      (fderiv ℝ ψ ((x:ℂ) - s * Complex.I) Complex.I) 0 := by
    have b3 : HasFDerivAt ψ (fderiv ℝ ψ ((x:ℂ) - s * Complex.I)) ((x:ℂ) - s * Complex.I + ((0:ℝ):ℂ) * Complex.I) := by
      rw [Complex.ofReal_zero, zero_mul, add_zero]; exact h.hasFDerivAt
    exact b3.comp_hasDerivAt (0:ℝ) b1
  have b4 := b2.unique hD
  unfold cgrad
  rw [a3, b4]; simp

/-! ### Convergence of the logarithmic derivatives -/

/-- The convergence `NLim` of the normal derivatives together with N_k⁻¹ log|f_k| → ψ almost everywhere on U. -/
structure FLim (U : Set ℂ) (N : ℕ → ℝ) (f : ℕ → ℂ → ℂ) (ψ : ℂ → ℝ) : Prop where
  nl : NLim U N f ψ
  ae : ∀ᵐ w, w ∈ U → Tendsto (fun k => lg (N k) (f k w)) atTop (𝓝 (ψ w))

section FLim
variable {U : Set ℂ} {N : ℕ → ℝ} {f g : ℕ → ℂ → ℂ} {ψ χ : ℂ → ℝ}

theorem FLim.mul (h : FLim U N f ψ) (h' : FLim U N g χ) (hU : IsOpen U) :
    FLim U N (fun k w => f k w * g k w) fun w => ψ w + χ w :=
  ⟨h.nl.mul h'.nl hU, by
    filter_upwards [h.ae, h'.ae] with w a b hw
    exact ((a hw).add (b hw)).congr fun k => (lg_mul (h.nl.ne k w hw) (h'.nl.ne k w hw)).symm⟩

theorem FLim.div (h : FLim U N f ψ) (h' : FLim U N g χ) (hU : IsOpen U) :
    FLim U N (fun k w => f k w / g k w) fun w => ψ w - χ w :=
  ⟨h.nl.div h'.nl hU, by
    filter_upwards [h.ae, h'.ae] with w a b hw
    exact ((a hw).sub (b hw)).congr fun k => (lg_div (h.nl.ne k w hw) (h'.nl.ne k w hw)).symm⟩

theorem hasDerivAt_hor {F : ℂ → ℂ} {c : ℂ} {s : ℝ} (h : DifferentiableAt ℂ F (c + s)) :
    HasDerivAt (fun s : ℝ => F (c + s)) (deriv F (c + s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => c + (s:ℂ)) 1 s := (Complex.ofRealCLM.hasDerivAt (x := s)).const_add c
  have h2 := h.hasDerivAt.comp s h1
  rw [mul_one] at h2
  exact h2

/-- **From the normal derivatives to the logarithmic derivatives.**  Let N_k⁻¹ log|f_k| → ψ almost everywhere on U, with
convergence of the normal derivatives uniformly on compact subsets.  Then f_k'/(N_kf_k) → ∂_xψ - i∂_yψ uniformly on compact
subsets of U. -/
theorem FLim.logDeriv (hU : IsOpen U) (h : FLim U N f ψ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ w ∈ K, ‖_root_.logDeriv (f k) w / N k - cgrad ψ w‖ < ε := by
  refine hK.induction_on (p := fun S => ∀ᶠ k in atTop, ∀ w ∈ S, ‖_root_.logDeriv (f k) w / N k - cgrad ψ w‖ < ε)
    (Eventually.of_forall fun k w hw => absurd hw (notMem_empty w)) (fun s t hst h => h.mono fun k hk w hw => hk w (hst hw))
    (fun s t h1 h2 => (h1.and h2).mono fun k hk w hw => hw.elim (hk.1 w) (hk.2 w)) fun x hx => ?_
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x (hKU hx)
  obtain ⟨Φ, hΦ, e1, e2⟩ := cgrad_local (h.nl.har.mono hrU)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ 8 * R = r := ⟨r/8, by positivity, by ring⟩
  have good := h.ae.and (ae_shiftC h.ae (R:ℂ))
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := (Measure.dense_of_ae good).exists_mem_open (isOpen_ball (x := x) (ε := R)) ⟨x, mem_ball_self hR0⟩
  have p4 := mem_ball.1 p3
  have hB : ∀ w, dist w p ≤ 4*R → w ∈ ball x r := fun w hw => by
    rw [mem_ball]; have := dist_triangle w p x; linarith
  let g : ℕ → ℂ → ℂ := fun k w => _root_.logDeriv (f k) w / N k - deriv Φ w
  have df : ∀ k, ∀ w ∈ ball x r, DifferentiableAt ℂ (f k) w := fun k w hw => (h.nl.hol k).differentiableAt (hU.mem_nhds (hrU hw))
  have hg : ∀ k, DifferentiableOn ℂ (g k) (ball x r) := fun k => by
    have d1 := (h.nl.hol k).mono hrU
    exact (((d1.analyticOnNhd isOpen_ball).deriv.differentiableOn.div d1 fun w hw => h.nl.ne k w (hrU hw)).div_const _).sub
      hΦ.deriv.differentiableOn
  have him : ∀ k, ∀ w ∈ ball x r, (g k w).im = -(deriv (fun y : ℝ => lg (N k) (f k (w + y * Complex.I))) 0 -
      deriv (fun y : ℝ => ψ (w + y * Complex.I)) 0) := fun k w hw => by
    have a1 : HasDerivAt (fun y : ℝ => lg (N k) (f k (w + y * Complex.I))) (-(deriv (f k) w / f k w).im / N k) 0 :=
      (Pairs.log_norm_deriv (df k w hw) (h.nl.ne k w (hrU hw))).div_const _
    have a2 : (fun y : ℝ => ψ (w + y * Complex.I)) =ᶠ[𝓝 0] fun y : ℝ => (Φ (w + y * Complex.I)).re :=
      (line_mem isOpen_ball hw).mono fun y hy => e1 _ hy
    rw [a1.deriv, a2.deriv_eq, (hasDerivAt_line (hΦ w hw).differentiableAt).deriv]
    simp only [g, _root_.logDeriv_apply, Complex.sub_im, Complex.div_ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  have q1 : p ∈ U := hrU (hB p (by rw [dist_self]; linarith))
  have dR : ∀ s : ℝ, 0 ≤ s → s ≤ R → dist (p + s) p ≤ R := fun s h0 h1 => by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have q2 : p + R ∈ U := hrU (hB _ ((dR R hR0.le le_rfl).trans (by linarith)))
  have ev1 := h.nl.lim (closedBall p (4*R)) (isCompact_closedBall _ _) (fun w hw => hrU (hB w hw)) (ε/16) (by positivity)
  have lim0 : Tendsto (fun k => (lg (N k) (f k (p+R)) - ψ (p+R)) - (lg (N k) (f k p) - ψ p)) atTop (𝓝 0) := by
    simpa using ((p2 q2).sub_const (ψ (p+R))).sub ((p1 q1).sub_const (ψ p))
  have ev2 := (Metric.tendsto_nhds.1 lim0) (ε/16*R) (by positivity)
  refine ⟨ball x R, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hR0), ?_⟩
  filter_upwards [ev1, ev2] with k k1 k2 w hw
  have i1 : ∀ v, dist v p ≤ 4*R → |(g k v).im| < ε/16 := fun v hv => by
    rw [him k v (hB v hv), abs_neg]; exact k1 v hv
  have o1 : ∀ v, dist v p ≤ 2*R → ‖g k v - g k p‖ ≤ 4 * (ε/16) := fun v hv => by
    let u : ℂ → ℂ := fun z => Complex.I * (g k (p+z) - g k p)
    have hz : ∀ z ∈ ball (0:ℂ) (4*R), dist (p+z) p ≤ 4*R := fun z hz => by
      rw [dist_eq_norm, add_sub_cancel_left]; exact (mem_ball_zero_iff.1 hz).le
    have u1 : DifferentiableOn ℂ u (ball 0 (4*R)) := by
      refine (((hg k).comp (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => p + z) (ball 0 (4*R))) fun z h1 =>
        hB _ (hz z h1)).sub_const _).const_mul _
    have u2 : MapsTo u (ball 0 (4*R)) {z | z.re ≤ 2 * (ε/16)} := fun z h1 => by
      have a1 := abs_lt.1 (i1 _ (hz z h1))
      have a2 := abs_lt.1 (i1 p (by rw [dist_self]; linarith))
      change (Complex.I * (g k (p+z) - g k p)).re ≤ 2 * (ε/16)
      rw [Complex.I_mul_re, Complex.sub_im]; linarith [a1.1, a2.2]
    have u3 : ‖v - p‖ ≤ 2*R := by rwa [← dist_eq_norm]
    have u4 := Complex.borelCaratheodory_zero (by positivity) u1 u2 (by positivity)
      (mem_ball_zero_iff.2 (by linarith : ‖v - p‖ < 4*R)) (by simp [u])
    have u5 : ‖u (v - p)‖ = ‖g k v - g k p‖ := by simp [u]
    rw [u5] at u4
    refine u4.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (v - p)]
  have hs0 : ∀ s ∈ Icc (0:ℝ) R, HasDerivAt (fun s : ℝ => lg (N k) (f k (p+s)) - ψ (p+s)) ((g k (p+s)).re) s := fun s hs => by
    have m1 := hB _ ((dR s hs.1 hs.2).trans (by linarith))
    have a1 := (Inv.hasDerivAt_log_norm (hasDerivAt_hor (df k _ m1)) (h.nl.ne k _ (hrU m1))).div_const (N k)
    have a2 : HasDerivAt (fun s : ℝ => (Φ (p+s)).re) ((deriv Φ (p+s)).re) s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_hor (hΦ _ m1).differentiableAt)
    have a3 : (fun s : ℝ => ψ (p+s)) =ᶠ[𝓝 s] fun s : ℝ => (Φ (p+s)).re := by
      have c1 : Tendsto (fun s : ℝ => p + (s:ℂ)) (𝓝 s) (𝓝 (p+s)) := (by fun_prop : Continuous fun s : ℝ => p + (s:ℂ)).tendsto s
      exact (c1.eventually (isOpen_ball.mem_nhds m1)).mono fun y hy => e1 _ hy
    refine (a1.sub (a2.congr_of_eventuallyEq a3)).congr_deriv ?_
    simp only [g, _root_.logDeriv_apply, Complex.sub_re, Complex.div_ofReal_re]
  obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope _ (fun s : ℝ => (g k (p+s)).re) hR0
    (fun s hs => (hs0 s hs).continuousAt.continuousWithinAt) fun s hs => hs0 s (Ioo_subset_Icc_self hs)
  have r1 : |(g k (p+s)).re| ≤ ε/16 := by
    rw [hs', Complex.ofReal_zero, add_zero, sub_zero, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
    rw [dist_zero_right, Real.norm_eq_abs] at k2
    exact k2.le
  have m2 := dR s hs.1.le hs.2.le
  have r2 := (i1 (p+s) (m2.trans (by linarith))).le
  have r3 : ‖g k (p+s)‖ ≤ ε/16 + ε/16 := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add r1 r2)
  have hwp : dist w p ≤ 2*R := by
    have a1 := dist_triangle w x p
    rw [dist_comm x p] at a1
    linarith [mem_ball.1 hw]
  have o2 := o1 w hwp
  have o3 := o1 (p+s) (m2.trans (by linarith))
  rw [e2 w (hB w (hwp.trans (by linarith)))]
  change ‖g k w‖ < ε
  calc ‖g k w‖ = ‖(g k w - g k p) - (g k (p+s) - g k p) + g k (p+s)‖ := by congr 1; ring
    _ ≤ ‖g k w - g k p‖ + ‖g k (p+s) - g k p‖ + ‖g k (p+s)‖ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ < ε := by linarith

end FLim

/-! ### The derivative of the phase -/

/-- p' for p = σ log Ψ/(2πiN), where N = rL. -/
def dph (σ N : ℝ) (Ψ : ℂ → ℂ) (w : ℂ) : ℂ := σ * (logDeriv Ψ w / N) / (2 * π * Complex.I)

theorem div_two_pi_I (z : ℂ) : (z / (2 * π * Complex.I)).re = z.im / (2 * π) ∧ ‖z / (2 * π * Complex.I)‖ = ‖z‖ / (2 * π) := by
  constructor
  · have h : z / (2 * π * Complex.I) = -(z * Complex.I) / ((2 * π : ℝ) : ℂ) := by
      have := Complex.I_ne_zero
      have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [div_eq_div_iff (by simp [Real.pi_ne_zero]) (by simp [Real.pi_ne_zero])]
      push_cast
      linear_combination (2 * π * z) * Complex.I_mul_I
    rw [h, Complex.div_ofReal_re]; simp
  · rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]

/-- 𝔇Ψ = -2σ Re p' at every point where Ψ is holomorphic and not zero (13b_precision.tex:76). -/
theorem DD_dph {σ : ℝ} (hσ : σ * σ = 1) (N : ℝ) {Ψ : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ Ψ w) (h0 : Ψ w ≠ 0) :
    DD N Ψ w = -2 * σ * (dph σ N Ψ w).re := by
  unfold DD dph
  rw [(Pairs.log_norm_deriv h h0).deriv, (div_two_pi_I _).1, Complex.im_ofReal_mul, Complex.div_ofReal_im, logDeriv_apply,
    mul_inv]
  have := Real.pi_ne_zero
  field_simp
  linear_combination ((deriv Ψ w / Ψ w).im * N⁻¹) * hσ

/-- The limits exclude the events ε ≤ |p_U' - q| on a compact set, where q = σ(∂_xψ - i∂_yψ)/(2πi). -/
theorem FLim.contra {U : Set ℂ} {N : ℕ → ℝ} {f : ℕ → ℂ → ℂ} {ψ : ℂ → ℝ} (h : FLim U N f ψ) (hU : IsOpen U) {σ : ℝ}
    (hσ : σ * σ = 1) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ k, ∃ w ∈ K, ε ≤ ‖dph σ (N k) (f k) w - σ * cgrad ψ w / (2 * π * Complex.I)‖) : False := by
  obtain ⟨k, hk⟩ := (h.logDeriv hU hK hKU hε).exists
  obtain ⟨w, hw, h1⟩ := hB k
  have hπ := Real.two_le_pi
  have hs : ‖(σ:ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  unfold dph at h1
  rw [← sub_div, ← mul_sub, (div_two_pi_I _).2, norm_mul, hs, one_mul, le_div_iff₀ (by linarith)] at h1
  nlinarith [hk w hw]

/-- p_U' converges in probability, uniformly on compact subsets of the rectangle of half-width τ about [x₁,x₂] - is, to a
holomorphic function which is equal to T on the real line, that is at the points x - is. -/
def PhaseLim {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) (σ : ℝ) (N : ℕ → ℝ) (Ψ : ∀ L, Ω L → ℂ → ℂ)
    (T : ℝ → ℝ) (x₁ x₂ s τ : ℝ) : Prop :=
  ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (Rect x₁ x₂ s τ) ∧
    (∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), q ((x:ℂ) - s * Complex.I) = T x) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ Rect x₁ x₂ s τ → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L => P L {ω | ∃ w ∈ K, ε ≤ ‖dph σ (N L) (Ψ L ω) w - q w‖}) atTop (𝓝 0)

/-- `PhaseLim` for a limit ψ of N⁻¹ log|Ψ| which is harmonic on the rectangle, zero on the line Im w = -s and has the normal
derivative -2πσT there; the limit of p_U' is σ(∂_xψ - i∂_yψ)/(2πi). -/
theorem phaseLim_of {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {σ : ℝ} (hσ : σ * σ = 1) {N : ℕ → ℝ}
    {Ψ : ∀ L, Ω L → ℂ → ℂ} {T : ℝ → ℝ} {x₁ x₂ s τ : ℝ} (hτ : 0 < τ) {ψ : ℂ → ℝ} (har : HarmonicOnNhd ψ (Rect x₁ x₂ s τ))
    (h0 : ∀ x : ℝ, ψ ((x:ℂ) - s * Complex.I) = 0)
    (hD : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ψ ((x:ℂ) - s * Complex.I + y * Complex.I)) (-(2 * π * σ * T x)) 0)
    (hP : ∀ K : Set ℂ, IsCompact K → K ⊆ Rect x₁ x₂ s τ → ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ∃ w ∈ K,
      ε ≤ ‖dph σ (N L) (Ψ L ω) w - σ * cgrad ψ w / (2 * π * Complex.I)‖}) atTop (𝓝 0)) :
    PhaseLim P σ N Ψ T x₁ x₂ s τ := by
  refine ⟨fun w => σ * cgrad ψ w / (2 * π * Complex.I),
    ((cgrad_hol (Rect_open _ _ _ _) har).const_mul _).div_const _, fun x hx => ?_, hP⟩
  have hx' : (x:ℂ) - s * Complex.I ∈ Rect x₁ x₂ s τ := by
    refine ⟨?_, ?_⟩
    · have e : ((x:ℂ) - s * Complex.I).re = x := by simp
      rw [e]; exact hx
    · have e : ((x:ℂ) - s * Complex.I).im + s = 0 := by simp
      rw [e, abs_zero]; exact hτ
  beta_reduce
  rw [cgrad_real ((har _ hx').1.differentiableAt two_ne_zero) (Eventually.of_forall h0) (hD x)]
  have h1 := Complex.I_ne_zero
  have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : (σ:ℂ) * σ = 1 := by exact_mod_cast hσ
  rw [div_eq_iff (by simp [h2])]
  push_cast
  linear_combination (2 * π * T x * Complex.I) * h3

/-! ### Bounds on a smaller rectangle -/

/-- Re p_U' ≥ c₁ > 0 and |p_U'| ≤ C on a closed rectangle about [x₁,x₂] - is, with probability tending to one. -/
def PhaseBd {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) (σ : ℝ) (N : ℕ → ℝ) (Ψ : ∀ L, Ω L → ℂ → ℂ)
    (x₁ x₂ s : ℝ) : Prop :=
  ∃ τ c₁ C : ℝ, 0 < τ ∧ 0 < c₁ ∧ Tendsto (fun L => P L {ω | ¬ ∀ w ∈ CRect x₁ x₂ s τ,
    c₁ ≤ (dph σ (N L) (Ψ L ω) w).re ∧ ‖dph σ (N L) (Ψ L ω) w‖ ≤ C}) atTop (𝓝 0)

/-- **Bounds of p_U' on a smaller rectangle** (13b_precision.tex:77-78): if T > 0 on [x₁,x₂], then Re p_U' ≥ c₁ > 0 and
|p_U'| ≤ C on a closed rectangle about the interval, with probability tending to one. -/
theorem PhaseLim.bounds {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {σ : ℝ} {N : ℕ → ℝ}
    {Ψ : ∀ L, Ω L → ℂ → ℂ} {T : ℝ → ℝ} {x₁ x₂ s τ : ℝ} (h : PhaseLim P σ N Ψ T x₁ x₂ s τ) (hτ : 0 < τ) (h12 : x₁ ≤ x₂)
    (hT : ∀ x ∈ Icc x₁ x₂, 0 < T x) : ∃ τ' c₁ C : ℝ, 0 < τ' ∧ τ' < τ ∧ 0 < c₁ ∧ Tendsto (fun L => P L {ω | ¬ ∀ w ∈
      CRect x₁ x₂ s τ', c₁ ≤ (dph σ (N L) (Ψ L ω) w).re ∧ ‖dph σ (N L) (Ψ L ω) w‖ ≤ C}) atTop (𝓝 0) := by
  obtain ⟨q, h1, h2, h3⟩ := h
  have hU := Rect_open x₁ x₂ s τ
  let S : Set ℂ := (fun x : ℝ => (x:ℂ) - s * Complex.I) '' Icc x₁ x₂
  have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
  have hSU : S ⊆ Rect x₁ x₂ s τ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · have e : ((x:ℂ) - s * Complex.I).re = x := by simp
      rw [e]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · have e : ((x:ℂ) - s * Complex.I).im + s = 0 := by simp
      rw [e, abs_zero]; exact hτ
  have hq : ContinuousOn (fun w => (q w).re) (Rect x₁ x₂ s τ) := Complex.continuous_re.comp_continuousOn h1.continuousOn
  obtain ⟨w₀, hw₀, hm⟩ := hS.exists_isMinOn ⟨_, mem_image_of_mem _ (left_mem_Icc.2 h12)⟩ (hq.mono hSU)
  have m0 : 0 < (q w₀).re := by
    obtain ⟨x, hx, rfl⟩ := hw₀
    beta_reduce
    rw [h2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩, Complex.ofReal_re]; exact hT x hx
  set m := (q w₀).re with hmd
  have hV := hq.isOpen_inter_preimage hU (isOpen_Ioi (a := m/2))
  obtain ⟨δ, hδ, hδV⟩ := hS.exists_cthickening_subset_open hV fun w hw => ⟨hSU hw, by
    have := isMinOn_iff.1 hm w hw
    change m/2 < (q w).re
    linarith⟩
  obtain ⟨τ', t0, t1, t2⟩ : ∃ τ' : ℝ, 0 < τ' ∧ τ' < τ ∧ 2 * τ' ≤ δ :=
    ⟨min (τ/2) (δ/2), lt_min (half_pos hτ) (half_pos hδ), (min_le_left _ _).trans_lt (half_lt_self hτ),
      by linarith [min_le_right (τ/2) (δ/2)]⟩
  have hC : CRect x₁ x₂ s τ' ⊆ Rect x₁ x₂ s τ ∩ (fun w => (q w).re) ⁻¹' Ioi (m/2) := fun w hw => by
    obtain ⟨a1, a2⟩ := mem_CRect hw
    refine hδV (mem_cthickening_of_dist_le w (((max x₁ (min x₂ w.re) : ℝ) : ℂ) - s * Complex.I) δ S
      ⟨_, ⟨le_max_left _ _, max_le h12 (min_le_left _ _)⟩, rfl⟩ ?_)
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (w - (((max x₁ (min x₂ w.re) : ℝ) : ℂ) - s * Complex.I)).re = w.re - max x₁ (min x₂ w.re) := by simp
    have e2 : (w - (((max x₁ (min x₂ w.re) : ℝ) : ℂ) - s * Complex.I)).im = w.im + s := by simp
    rw [e1, e2]
    have e3 : |w.re - max x₁ (min x₂ w.re)| ≤ τ' := by
      rw [abs_le]
      rcases le_total x₂ w.re with h4 | h4
      · rw [min_eq_left h4, max_eq_right h12]; constructor <;> linarith [a1.2]
      · rw [min_eq_right h4]
        rcases le_total x₁ w.re with h5 | h5
        · rw [max_eq_right h5]; constructor <;> linarith
        · rw [max_eq_left h5]; constructor <;> linarith [a1.1]
    linarith
  have hK := CRect_compact x₁ x₂ s τ'
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (h1.continuousOn.mono fun w hw => (hC hw).1)
  refine ⟨τ', m/4, M + m/4, t0, t1, by linarith, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h3 _ hK (fun w hw => (hC hw).1) (m/4) (by linarith))
    (fun L => zero_le) fun L => measure_mono fun ω hω => ?_
  by_contra hcon
  refine hω fun w hw => ?_
  have b1 : ‖dph σ (N L) (Ψ L ω) w - q w‖ < m/4 := by
    by_contra h6; exact hcon ⟨w, hw, not_lt.1 h6⟩
  have b2 : m/2 < (q w).re := (hC hw).2
  have b3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans b1.le)).1
  rw [Complex.sub_re] at b3
  have b4 := norm_le_norm_add_norm_sub' (dph σ (N L) (Ψ L ω) w) (q w)
  exact ⟨by linarith, by linarith [hM w hw]⟩

theorem PhaseLim.bd {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {σ : ℝ} {N : ℕ → ℝ}
    {Ψ : ∀ L, Ω L → ℂ → ℂ} {T : ℝ → ℝ} {x₁ x₂ s τ : ℝ} (h : PhaseLim P σ N Ψ T x₁ x₂ s τ) (hτ : 0 < τ) (h12 : x₁ ≤ x₂)
    (hT : ∀ x ∈ Icc x₁ x₂, 0 < T x) : PhaseBd P σ N Ψ x₁ x₂ s := by
  obtain ⟨τ', c₁, C, h1, -, h2, h3⟩ := h.bounds hτ h12 hT
  exact ⟨τ', c₁, C, h1, h2, h3⟩

#print axioms FLim.logDeriv
#print axioms DD_dph
#print axioms FLim.contra
#print axioms PhaseLim.bounds
end XXZ.AnnalsGibbs.TBA.Har
end
