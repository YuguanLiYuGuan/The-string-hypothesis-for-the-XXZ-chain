import AnnalsGibbs.ClaudeTBATruncL
import AnnalsGibbs.ClaudeTBAGapC
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
The available positions and the zeros of 1 + Ψ: the first part of Lemma B.2 (appendices/fus_roots.tex:76-84, 94-104), used in
13b_precision.tex:78-81.

Let Ψ = exp(2πiσnP), σ = ±1, n > 0, where P is holomorphic on the open rectangle a < Re w < b, |Im w| < τ, with Re P' ≥ b₀ > 0
and |P'| ≤ M₀ there, and |Im P| ≤ E on the real slice.  The positions are the real x with Re P(x) ∈ S_n = (ℤ+1/2)/n.  Positions
have distances at least 1/(nM₀).  A position farther than E/b₀ from the boundary has at its level a unique zero of 1 + Ψ; the zero
is simple and within E/b₀.  Conversely the level of a zero whose real part is farther than M₀E/b₀² from the ends occurs at a real
position within E/b₀ of the zero (`lemma_B2`).

`pos_zeros` is the same statement for a function Ψ without zeros on a rectangle, with p' = σΨ'/(2πiNΨ) in place of P', the
condition ||Ψ| - 1| ≤ δ on the real slice and the positions Ψ = -|Ψ|.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter Metric
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Pairs
open Trunc (PhaseOn expand)
open Har (dph Rect Rect_open)

/-! ### Injective holomorphic functions -/

/-- If f is holomorphic on the open disc of radius R about c and |f(z) - f(w)| ≥ b|z - w| there, b > 0, then the image of the disc
contains the disc of radius bR about f(c) (appendices/fus_roots.tex:97-99). -/
theorem onto_ball {f : ℂ → ℂ} {c : ℂ} {R b : ℝ} (hb : 0 < b) (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (h : ∀ z ∈ ball c R, ∀ w ∈ ball c R, b * ‖z - w‖ ≤ ‖f z - f w‖) : ball (f c) (b * R) ⊆ f '' ball c R := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have ho : IsOpen (f '' ball c R) := by
    have h1 := (hf.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball c R).isPreconnected
    refine (h1.resolve_left ?_) _ subset_rfl isOpen_ball
    rintro ⟨w, hw⟩
    have e : ‖c + ((R/2 : ℝ) : ℂ) - c‖ = R/2 := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hR)]
    have h2 : c + ((R/2 : ℝ) : ℂ) ∈ ball c R := by rw [mem_ball, dist_eq_norm, e]; exact half_lt_self hR
    have h3 := h _ h2 _ hc
    rw [hw _ h2, hw _ hc, sub_self, norm_zero, e] at h3
    have : 0 < b * (R/2) := by positivity
    linarith
  refine (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset ho ⟨f c, mem_ball_self (by positivity), c, hc, rfl⟩ ?_
  rintro y ⟨h1, h2⟩
  rw [mem_ball, dist_eq_norm] at h2
  obtain ⟨ρ, r1, r2⟩ := exists_between ((div_lt_iff₀' hb).2 h2)
  have r3 : ‖y - f c‖ < b * ρ := (div_lt_iff₀' hb).1 r1
  have hsub : closedBall c ρ ⊆ ball c R := closedBall_subset_ball r2
  have hK : IsClosed (f '' closedBall c ρ) :=
    ((isCompact_closedBall c ρ).image_of_continuousOn (hf.continuousOn.mono hsub)).isClosed
  have h3 : y ∈ closure (ball (f c) (b*ρ) ∩ f '' ball c R) := isOpen_ball.inter_closure ⟨by rwa [mem_ball, dist_eq_norm], h1⟩
  have h4 : ball (f c) (b*ρ) ∩ f '' ball c R ⊆ f '' closedBall c ρ := by
    rintro _ ⟨k1, w, hw, rfl⟩
    refine ⟨w, ?_, rfl⟩
    rw [mem_ball, dist_eq_norm] at k1
    rw [mem_closedBall, dist_eq_norm]
    exact le_of_mul_le_mul_left ((h w hw c hc).trans k1.le) hb
  exact image_mono hsub (closure_minimal h4 hK h3)

/-- If Re P' ≥ b on a convex set, then Re((P(z) - P(w)) conj(z - w)) ≥ b|z - w|². -/
theorem expand_inner {V : Set ℂ} (hV : Convex ℝ V) {P p : ℂ → ℂ} (hP : ∀ z ∈ V, HasDerivAt P (p z) z) {b : ℝ}
    (hb : ∀ z ∈ V, b ≤ (p z).re) {z w : ℂ} (hz : z ∈ V) (hw : w ∈ V) :
    b * ‖z - w‖^2 ≤ ((P z - P w) * conj (z - w)).re := by
  have hm : ∀ s ∈ Icc (0:ℝ) 1, w + (s:ℂ) * (z - w) ∈ V := fun s hs => by
    have := hV.add_smul_sub_mem hw hz hs
    rwa [Complex.real_smul] at this
  have hg : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s : ℝ => (P (w + (s:ℂ) * (z - w)) * conj (z - w)).re)
      (p (w + (s:ℂ) * (z - w)) * (z - w) * conj (z - w)).re s := fun s hs => by
    have h1 : HasDerivAt (fun s : ℂ => w + s * (z - w)) (z - w) (s:ℂ) := by
      simpa using ((hasDerivAt_id (s:ℂ)).mul_const (z - w)).const_add w
    exact (((hP _ (hm s hs)).comp (s:ℂ) h1).mul_const _).real_of_complex
  have h3 := (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv (C := b * ‖z - w‖^2)
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt) (fun s hs => by
      rw [(hg s (interior_subset hs)).deriv, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (hb _ (hm s (interior_subset hs))) (sq_nonneg _))
    0 (by simp) 1 (by simp) zero_le_one
  have e : (P (w + ((1:ℝ):ℂ) * (z - w)) * conj (z - w)).re - (P (w + ((0:ℝ):ℂ) * (z - w)) * conj (z - w)).re =
      ((P z - P w) * conj (z - w)).re := by
    rw [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, add_sub_cancel, sub_mul, Complex.sub_re]
  rwa [e, sub_zero, mul_one] at h3

/-! ### The levels -/

/-- q ∈ S_n = (ℤ + 1/2)/n. -/
def HalfLev (n q : ℝ) : Prop := ∃ k : ℤ, n * q = k + 1/2

theorem HalfLev.gap {n q q' : ℝ} (hn : 0 < n) (h : HalfLev n q) (h' : HalfLev n q') (hne : q ≠ q') : 1 ≤ n * |q - q'| := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  have h1 : k ≠ k' := fun h1 => hne (mul_left_cancel₀ hn.ne' (by rw [hk, hk', h1]))
  have h2 : (1:ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h1)
  have h3 : n * |q - q'| = |((k - k' : ℤ) : ℝ)| := by
    rw [show n * |q - q'| = |n * (q - q')| by rw [abs_mul, abs_of_pos hn], mul_sub, hk, hk']; push_cast; congr 1; ring
  rwa [h3]

/-- 1 + exp(2πiσnζ) = 0 if and only if ζ is real and belongs to S_n, σ = ±1. -/
theorem one_add_exp_iff {σ n : ℝ} (hσ : σ * σ = 1) (hn : 0 < n) (ζ : ℂ) :
    1 + Complex.exp (2 * π * Complex.I * σ * n * ζ) = 0 ↔ ζ.im = 0 ∧ HalfLev n ζ.re := by
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast congrArg (Complex.ofReal) hσ
  have hn' : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have h1 : 1 + Complex.exp (2 * π * Complex.I * σ * n * ζ) = 0 ↔ ∃ m : ℤ, (n:ℂ) * ζ = σ * (m + 1/2) := by
    rw [show (1 + Complex.exp (2 * π * Complex.I * σ * n * ζ) = 0) ↔
      Complex.exp (2 * π * Complex.I * σ * n * ζ) = Complex.exp (π * Complex.I) by
        rw [Complex.exp_pi_mul_I, add_comm, add_eq_zero_iff_eq_neg], Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
    · refine mul_left_cancel₀ hπ ?_
      linear_combination (σ:ℂ) * h - 2 * π * Complex.I * n * ζ * hσ'
    · linear_combination (2 * π * Complex.I * σ : ℂ) * h + 2 * π * Complex.I * (m + 1/2) * hσ'
  have h2 : ∀ m : ℤ, (n:ℂ) * ζ = σ * (m + 1/2) ↔ ζ.im = 0 ∧ n * ζ.re = σ * (m + 1/2) := fun m => by
    have a1 : ((n:ℂ) * ζ).re = n * ζ.re := Complex.re_ofReal_mul _ _
    have a2 : ((n:ℂ) * ζ).im = n * ζ.im := Complex.im_ofReal_mul _ _
    have a3 : (σ * (m + 1/2) : ℂ) = ((σ * (m + 1/2) : ℝ) : ℂ) := by push_cast; ring
    rw [a3, Complex.ext_iff, a1, a2, Complex.ofReal_re, Complex.ofReal_im, mul_eq_zero, or_iff_right hn.ne', and_comm]
  rw [h1]
  simp only [h2, exists_and_left]
  refine and_congr_right fun _ => ?_
  rcases mul_self_eq_one_iff.1 hσ with h | h
  · rw [h]; simp only [one_mul]; rfl
  · constructor
    · rintro ⟨m, hm⟩
      exact ⟨-m - 1, by rw [hm, h]; push_cast; ring⟩
    · rintro ⟨m, hm⟩
      exact ⟨-m - 1, by rw [hm, h]; push_cast; ring⟩

/-! ### Lemma B.2, first part -/

/-- The open rectangle a < Re w < b, |Im w| < τ. -/
def Box (a b τ : ℝ) : Set ℂ := {w | w.re ∈ Ioo a b ∧ |w.im| < τ}

theorem Box_open (a b τ : ℝ) : IsOpen (Box a b τ) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem Box_convex (a b τ : ℝ) : Convex ℝ (Box a b τ) := by
  have e : Box a b τ = Complex.reLm ⁻¹' Ioo a b ∩ Complex.imLm ⁻¹' Ioo (-τ) τ := by
    ext w; simp [Box, abs_lt]
  rw [e]
  exact ((convex_Ioo a b).linear_preimage _).inter ((convex_Ioo (-τ) τ).linear_preimage _)

section LemmaB2
variable {a b τ b₀ M₀ E n σ : ℝ} {P p : ℂ → ℂ} (hP : ∀ z ∈ Box a b τ, HasDerivAt P (p z) z) (hb : 0 < b₀)
  (hlow : ∀ z ∈ Box a b τ, b₀ ≤ (p z).re) (hup : ∀ z ∈ Box a b τ, ‖p z‖ ≤ M₀) (hE : ∀ x : ℝ, x ∈ Ioo a b → |(P x).im| ≤ E)

omit P p in
theorem real_mem {x : ℝ} (hτ : 0 < τ) (hx : x ∈ Ioo a b) : (x : ℂ) ∈ Box a b τ := ⟨by simpa using hx, by simpa using hτ⟩

include hP hup in
/-- |P(w) - P(z)| ≤ M₀|w - z|. -/
theorem lip {z w : ℂ} (hz : z ∈ Box a b τ) (hw : w ∈ Box a b τ) : ‖P z - P w‖ ≤ M₀ * ‖z - w‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (hP z hz).hasDerivWithinAt) hup (Box_convex a b τ) hw hz

include hP hlow in
/-- Re P grows at least with the slope b₀ on the real slice. -/
theorem slice {x y : ℝ} (hτ : 0 < τ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x ≤ y) :
    b₀ * (y - x) ≤ (P y).re - (P x).re := by
  rcases hxy.eq_or_lt with rfl | h
  · simp
  have h1 := expand_inner (Box_convex a b τ) hP hlow (real_mem hτ hy) (real_mem hτ hx)
  rw [← Complex.ofReal_sub, Complex.conj_ofReal, Complex.re_mul_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.sub_re] at h1
  have h2 : 0 < y - x := sub_pos.2 h
  exact le_of_mul_le_mul_right (by nlinarith) h2

include hP hlow in
/-- "Vertical integration of ∂_y Im P = Re P'": b₀|Im w| ≤ |Im P(w) - Im P(Re w)|. -/
theorem vert {w : ℂ} (hw : w ∈ Box a b τ) : b₀ * |w.im| ≤ |(P w).im - (P (w.re : ℂ)).im| := by
  have hτ : 0 < τ := (abs_nonneg _).trans_lt hw.2
  have h1 := expand_inner (Box_convex a b τ) hP hlow hw (real_mem hτ hw.1)
  have e : w - (w.re : ℂ) = w.im * Complex.I := by apply Complex.ext <;> simp
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, map_mul, Complex.conj_ofReal,
    Complex.conj_I] at h1
  have e2 : ((P w - P (w.re : ℂ)) * (w.im * -Complex.I)).re = w.im * ((P w).im - (P (w.re : ℂ)).im) := by
    simp [Complex.mul_re]; ring
  rw [e2] at h1
  rcases eq_or_ne w.im 0 with h2 | h2
  · rw [h2, abs_zero, mul_zero]; exact abs_nonneg _
  have h3 : 0 < |w.im| := abs_pos.2 h2
  have h4 := h1.trans (le_abs_self _)
  rw [abs_mul] at h4
  exact le_of_mul_le_mul_right (by nlinarith) h3

include hP hb hlow hE in
/-- At the level of a real point x whose distance to the boundary is greater than E/b₀ the function P takes the value Re P(x) at
exactly one point of the rectangle, and this point is within E/b₀ of x (appendices/fus_roots.tex:95-100). -/
theorem level_point {x : ℝ} (hx : x ∈ Ioo a b) (h1 : E / b₀ < x - a) (h2 : E / b₀ < b - x) (h3 : E / b₀ < τ) :
    ∃ w ∈ Box a b τ, P w = ((P x).re : ℂ) ∧ ‖w - x‖ ≤ E / b₀ ∧ ∀ w' ∈ Box a b τ, P w' = ((P x).re : ℂ) → w' = w := by
  have hE0 : 0 ≤ E / b₀ := div_nonneg ((abs_nonneg _).trans (hE x hx)) hb.le
  have hτ : 0 < τ := hE0.trans_lt h3
  set R := min (min (x - a) (b - x)) τ with hR
  have r1 : E / b₀ < R := lt_min (lt_min h1 h2) h3
  have r0 : 0 < R := hE0.trans_lt r1
  have hsub : ball (x:ℂ) R ⊆ Box a b τ := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have k1 := (Complex.abs_re_le_norm (w - x)).trans_lt hw
    have k2 := (Complex.abs_im_le_norm (w - x)).trans_lt hw
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at k1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at k2
    have m1 := (min_le_left (min (x - a) (b - x)) τ).trans (min_le_left _ _)
    have m2 := (min_le_left (min (x - a) (b - x)) τ).trans (min_le_right _ _)
    have m3 := min_le_right (min (x - a) (b - x)) τ
    rw [← hR] at m1 m2 m3
    exact ⟨⟨by linarith [k1.1], by linarith [k1.2]⟩, k2.trans_le m3⟩
  have hX := real_mem hτ hx
  have himg : ‖((P x).re : ℂ) - P x‖ = |(P x).im| := by
    have e : ((P x).re : ℂ) - P x = ((-(P x).im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have h4 := onto_ball hb r0 (fun z hz => (hP z (hsub hz)).differentiableAt.differentiableWithinAt)
    (fun z hz w hw => expand (Box_convex a b τ) hP hlow (hsub hz) (hsub hw))
  obtain ⟨w, w1, w2⟩ := h4 (show ((P x).re : ℂ) ∈ ball (P x) (b₀ * R) by
    rw [mem_ball, dist_eq_norm, himg]
    exact (hE x hx).trans_lt ((div_lt_iff₀' hb).1 r1))
  refine ⟨w, hsub w1, w2, ?_, fun w' h5 h6 => ?_⟩
  · have h5 := expand (Box_convex a b τ) hP hlow (hsub w1) hX
    rw [w2, himg] at h5
    rw [le_div_iff₀' hb]
    exact h5.trans (hE x hx)
  · have h7 := expand (Box_convex a b τ) hP hlow h5 (hsub w1)
    rw [h6, w2, sub_self, norm_zero] at h7
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_mul_le_mul_left (by rwa [mul_zero]) hb))

include hP hb hlow hup hE in
/-- If P(w) is real and Re w is farther than M₀E/b₀² from the ends, then |Im w| ≤ E/b₀, and Re P takes the value P(w) at a real
point within E/b₀ of w (appendices/fus_roots.tex:101-104). -/
theorem point_level {w : ℂ} (hw : w ∈ Box a b τ) (h0 : (P w).im = 0) (h1 : M₀ * E / b₀^2 < w.re - a)
    (h2 : M₀ * E / b₀^2 < b - w.re) :
    |w.im| ≤ E / b₀ ∧ ∃ x ∈ Ioo a b, P w = ((P (x:ℂ)).re : ℂ) ∧ ‖w - x‖ ≤ E / b₀ := by
  have hτ : 0 < τ := (abs_nonneg _).trans_lt hw.2
  have hU := real_mem hτ hw.1
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE _ hw.1)
  have hM : 0 ≤ M₀ := (norm_nonneg _).trans (hup _ hw)
  have k1 : |w.im| ≤ E / b₀ := by
    have := vert hP hlow hw
    rw [h0, zero_sub, abs_neg] at this
    rw [le_div_iff₀' hb]
    exact this.trans (hE _ hw.1)
  refine ⟨k1, ?_⟩
  have k2 : |(P (w.re : ℂ)).re - (P w).re| ≤ M₀ * (E / b₀) := by
    have e : ‖(w.re : ℂ) - w‖ = |w.im| := by
      have e : (w.re : ℂ) - w = ((-w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have h3 := lip hP hup hU hw
    rw [e] at h3
    refine ((Complex.abs_re_le_norm (P (w.re : ℂ) - P w)).trans h3).trans (mul_le_mul_of_nonneg_left k1 hM)
  rw [abs_le] at k2
  set d := M₀ * E / b₀^2 with hd
  have d0 : 0 ≤ d := by positivity
  have d1 : b₀ * d = M₀ * (E / b₀) := by rw [hd]; field_simp
  have m1 : w.re - d ∈ Ioo a b := ⟨by linarith, by linarith [hw.1.2]⟩
  have m2 : w.re + d ∈ Ioo a b := ⟨by linarith [hw.1.1], by linarith⟩
  have s1 := slice hP hlow hτ m1 hw.1 (by linarith)
  have s2 := slice hP hlow hτ hw.1 m2 (by linarith)
  have hsub : Icc (w.re - d) (w.re + d) ⊆ Ioo a b := fun x hx => ⟨m1.1.trans_le hx.1, hx.2.trans_lt m2.2⟩
  have hc : ContinuousOn (fun x : ℝ => (P x).re) (Icc (w.re - d) (w.re + d)) := fun x hx =>
    (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun x : ℝ => (x:ℂ))
      (hP _ (real_mem hτ (hsub hx))).continuousAt Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨x, x1, x2⟩ := intermediate_value_Icc (by linarith) hc (show (P w).re ∈ Icc _ _ from
    ⟨by rw [sub_sub_cancel] at s1; linarith [k2.2], by rw [add_sub_cancel_left] at s2; linarith [k2.1]⟩)
  beta_reduce at x2
  have hx := hsub x1
  have e : P w = ((P (x:ℂ)).re : ℂ) := by rw [x2]; apply Complex.ext <;> simp [h0]
  refine ⟨x, hx, e, ?_⟩
  have h5 := expand (Box_convex a b τ) hP hlow hw (real_mem hτ hx)
  have e2 : ‖P w - P x‖ = |(P x).im| := by
    have e3 : P w - P x = ((-(P x).im : ℝ) : ℂ) * Complex.I := by rw [e]; apply Complex.ext <;> simp
    rw [e3, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  rw [e2] at h5
  rw [le_div_iff₀' hb]
  exact h5.trans (hE x hx)

include hP hb hlow hup in
/-- Positions have distances at least 1/(nM₀) (appendices/fus_roots.tex:80-81, 95-97). -/
theorem pos_spacing (hτ : 0 < τ) (hn : 0 < n) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (h1 : HalfLev n (P x).re)
    (h2 : HalfLev n (P y).re) (hne : x ≠ y) : 1 / (n * M₀) ≤ |x - y| := by
  have hX := real_mem hτ hx
  have hY := real_mem hτ hy
  have hM : 0 < M₀ := hb.trans_le ((hlow _ hX).trans ((Complex.re_le_norm _).trans (hup _ hX)))
  have h3 : (P x).re ≠ (P y).re := fun h => by
    rcases lt_or_gt_of_ne hne with h4 | h4
    · have := slice hP hlow hτ hx hy h4.le
      rw [h, sub_self] at this
      nlinarith
    · have := slice hP hlow hτ hy hx h4.le
      rw [h, sub_self] at this
      nlinarith
  have h4 := h1.gap hn h2 h3
  have h5 := (Complex.abs_re_le_norm (P x - P y)).trans (lip hP hup hX hY)
  rw [Complex.sub_re, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h5
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h5 hn.le]

include hP hb hlow hup hE in
/-- **Lemma B.2, first part** (appendices/fus_roots.tex:76-84).  Let Ψ = exp(2πiσnP) with σ = ±1, n > 0, on the open rectangle
a < Re w < b, |Im w| < τ, where P is holomorphic with Re P' ≥ b₀ > 0, |P'| ≤ M₀, and |Im P| ≤ E on the real slice.  Positions, the
real x with Re P(x) ∈ (ℤ+1/2)/n, have distances at least 1/(nM₀).  Each position at distance greater than E/b₀ from the boundary
gives a unique zero of 1 + Ψ at its level; it is simple and within E/b₀.  Conversely, if a zero of 1 + Ψ has its real part more
than M₀E/b₀² from the ends, then its level occurs at a real position, which is within E/b₀ of the zero. -/
theorem lemma_B2 {Ψ : ℂ → ℂ} (hτ : 0 < τ) (hσ : σ * σ = 1) (hn : 0 < n)
    (hΨ : ∀ w ∈ Box a b τ, Ψ w = Complex.exp (2 * π * Complex.I * σ * n * P w)) :
    (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, HalfLev n (P (x:ℂ)).re → HalfLev n (P (y:ℂ)).re → x ≠ y → 1 / (n * M₀) ≤ |x - y|) ∧
    (∀ x ∈ Ioo a b, HalfLev n (P (x:ℂ)).re → E / b₀ < x - a → E / b₀ < b - x → E / b₀ < τ →
      ∃ w ∈ Box a b τ, ‖w - x‖ ≤ E / b₀ ∧ 1 + Ψ w = 0 ∧ analyticOrderAt (fun w => 1 + Ψ w) w = 1 ∧ P w = ((P (x:ℂ)).re : ℂ) ∧
        ∀ w' ∈ Box a b τ, 1 + Ψ w' = 0 → (P w').re = (P (x:ℂ)).re → w' = w) ∧
    ∀ w ∈ Box a b τ, 1 + Ψ w = 0 → M₀ * E / b₀^2 < w.re - a → M₀ * E / b₀^2 < b - w.re →
      ∃ x ∈ Ioo a b, HalfLev n (P (x:ℂ)).re ∧ P w = ((P (x:ℂ)).re : ℂ) ∧ ‖w - x‖ ≤ E / b₀ := by
  refine ⟨fun x hx y hy h1 h2 h3 => pos_spacing hP hb hlow hup hτ hn hx hy h1 h2 h3, fun x hx h1 h2 h3 h4 => ?_,
    fun w hw h1 h2 h3 => ?_⟩
  · obtain ⟨w, w1, w2, w3, w4⟩ := level_point hP hb hlow hE hx h2 h3 h4
    have h5 : 1 + Ψ w = 0 := by
      rw [hΨ w w1, one_add_exp_iff hσ hn, w2]
      exact ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re]⟩
    refine ⟨w, w1, w3, h5, ?_, w2, fun w' h6 h7 h8 => w4 w' h6 ?_⟩
    · have hU := (Box_open a b τ).mem_nhds w1
      have e : Ψ =ᶠ[𝓝 w] fun w => Complex.exp (2 * π * Complex.I * σ * n * P w) := by filter_upwards [hU] with v hv using hΨ v hv
      have hd : HasDerivAt Ψ (Complex.exp (2 * π * Complex.I * σ * n * P w) * (2 * π * Complex.I * σ * n * p w)) w :=
        (((hP w w1).const_mul _).cexp).congr_of_eventuallyEq e
      have hdiff : DifferentiableOn ℂ Ψ (Box a b τ) := fun v hv =>
        ((((hP v hv).const_mul (2 * π * Complex.I * σ * n)).cexp).congr_of_eventuallyEq (by
          filter_upwards [(Box_open a b τ).mem_nhds hv] with u hu using hΨ u hu)).differentiableAt.differentiableWithinAt
      refine (analyticAt_const.fun_add (hdiff.analyticAt hU)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h5 ?_
      rw [deriv_const_add, hd.deriv]
      have hp0 : p w ≠ 0 := fun h => by
        have := hlow w w1
        rw [h, Complex.zero_re] at this
        linarith
      have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => by rw [h, zero_mul] at hσ; exact zero_ne_one hσ
      exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.two_pi_I_ne_zero hσ0)
        (Complex.ofReal_ne_zero.2 hn.ne')) hp0)
    · rw [hΨ w' h6, one_add_exp_iff hσ hn] at h7
      apply Complex.ext
      · rw [h8, Complex.ofReal_re]
      · rw [h7.1, Complex.ofReal_im]
  · rw [hΨ w hw, one_add_exp_iff hσ hn] at h1
    obtain ⟨-, x, x1, x2, x3⟩ := point_level hP hb hlow hup hE hw h1.1 h2 h3
    refine ⟨x, x1, ?_, x2, x3⟩
    have := h1.2
    rwa [x2, Complex.ofReal_re] at this

end LemmaB2

/-! ### Functions without zeros on a rectangle -/

/-- A holomorphic function Ψ without zeros on a convex open set is exp(2πiσNP) with P' = σΨ'/(2πiNΨ). -/
theorem exists_P {U : Set ℂ} (hU : IsOpen U) (hV : Convex ℝ U) {Ψ : ℂ → ℂ} (hΨ : DifferentiableOn ℂ Ψ U)
    (h0 : ∀ w ∈ U, Ψ w ≠ 0) {σ N : ℝ} (hσ : σ * σ = 1) (hN : 0 < N) :
    ∃ P : ℂ → ℂ, ∀ w ∈ U, HasDerivAt P (dph σ N Ψ w) w ∧ Ψ w = Complex.exp (2 * π * Complex.I * σ * N * P w) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨0, by simp⟩
  have hd : DifferentiableOn ℂ (logDeriv Ψ) U := (hΨ.deriv hU).div hΨ h0
  obtain ⟨Φ₀, h1⟩ := hV.exists_forall_hasDerivWithinAt hd
  have h2 : ∀ w ∈ U, HasDerivAt (fun w => Φ₀ w + (Complex.log (Ψ c) - Φ₀ c)) (logDeriv Ψ w) w := fun w hw =>
    ((h1 w hw).hasDerivAt (hU.mem_nhds hw)).add_const _
  set Φ : ℂ → ℂ := fun w => Φ₀ w + (Complex.log (Ψ c) - Φ₀ c) with hΦ
  have h3 : ∀ w ∈ U, HasDerivAt (fun w => Complex.exp (-Φ w) * Ψ w) 0 w := fun w hw => by
    have h4 := ((h2 w hw).fun_neg.cexp).fun_mul (hΨ.differentiableAt (hU.mem_nhds hw)).hasDerivAt
    refine h4.congr_deriv ?_
    have := h0 w hw
    rw [logDeriv_apply]; field_simp; ring
  have h4 : ∀ w ∈ U, Complex.exp (Φ w) = Ψ w := fun w hw => by
    have h5 := hU.is_const_of_deriv_eq_zero hV.isPreconnected (fun v hv => (h3 v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (h3 v hv).deriv) hw hc
    beta_reduce at h5
    have h6 : Φ c = Complex.log (Ψ c) := by rw [hΦ]; ring
    rw [h6, Complex.exp_neg, Complex.exp_neg, Complex.exp_log (h0 c hc), inv_mul_cancel₀ (h0 c hc),
      inv_mul_eq_one₀ (Complex.exp_ne_zero _)] at h5
    exact h5
  refine ⟨fun w => σ * (Φ w / N) / (2 * π * Complex.I), fun w hw => ⟨Trunc.dph_deriv (h2 w hw), ?_⟩⟩
  rw [← h4 w hw]
  congr 1
  have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
  have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast congrArg (Complex.ofReal) hσ
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := Complex.I_ne_zero
  field_simp
  linear_combination -(Φ w) * hσ'

theorem norm_of_exp {σ N : ℝ} {ζ ψ : ℂ} (h : ψ = Complex.exp (2 * π * Complex.I * σ * N * ζ)) :
    ‖ψ‖ = Real.exp (-(2 * π * σ * N * ζ.im)) ∧
      ψ = (Real.exp (-(2 * π * σ * N * ζ.im)) : ℂ) * Complex.exp (2 * π * Complex.I * σ * N * (ζ.re : ℂ)) := by
  have e : 2 * π * Complex.I * σ * N * ζ = ((-(2 * π * σ * N * ζ.im) : ℝ) : ℂ) + 2 * π * Complex.I * σ * N * (ζ.re : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im ζ]
    push_cast
    linear_combination (2 * π * σ * N * ζ.im : ℂ) * Complex.I_mul_I
  have e2 : (2 * π * Complex.I * σ * N * (ζ.re : ℂ)) = ((2 * π * σ * N * ζ.re : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h1 : ψ = (Real.exp (-(2 * π * σ * N * ζ.im)) : ℂ) * Complex.exp (2 * π * Complex.I * σ * N * (ζ.re : ℂ)) := by
    rw [h, e, Complex.exp_add, ← Complex.ofReal_exp]
  refine ⟨?_, h1⟩
  rw [h1, norm_mul, e2, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- For Ψ = exp(2πiσNP), σ = ±1, the condition Ψ = -|Ψ| says Re P ∈ (ℤ+1/2)/N. -/
theorem pos_iff_level {σ N : ℝ} (hσ : σ * σ = 1) (hN : 0 < N) {ζ ψ : ℂ}
    (h : ψ = Complex.exp (2 * π * Complex.I * σ * N * ζ)) : ψ = -(‖ψ‖ : ℂ) ↔ HalfLev N ζ.re := by
  obtain ⟨h1, h2⟩ := norm_of_exp h
  have h3 := one_add_exp_iff hσ hN (ζ.re : ℂ)
  rw [Complex.ofReal_im, Complex.ofReal_re] at h3
  have h4 : ((Real.exp (-(2 * π * σ * N * ζ.im)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [show HalfLev N ζ.re ↔ (0:ℝ) = 0 ∧ HalfLev N ζ.re by simp, ← h3, h1]
  conv_lhs => rw [h2]
  constructor
  · intro h5
    refine mul_left_cancel₀ h4 ?_
    linear_combination h5
  · intro h5
    linear_combination ((Real.exp (-(2 * π * σ * N * ζ.im)) : ℝ) : ℂ) * h5

/-- If Ψ = exp(2πiσNP) and ||Ψ| - 1| ≤ δ ≤ 1/2, then |Im P| ≤ δ/N. -/
theorem im_le_of_norm {σ N δ : ℝ} (hσ : σ * σ = 1) (hN : 0 < N) {ζ ψ : ℂ}
    (h : ψ = Complex.exp (2 * π * Complex.I * σ * N * ζ)) (hδ : δ ≤ 1/2) (h1 : |‖ψ‖ - 1| ≤ δ) : |ζ.im| ≤ δ / N := by
  rw [(norm_of_exp h).1] at h1
  set y := -(2 * π * σ * N * ζ.im) with hy
  have hs : |σ| = 1 := by rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have p := Real.two_le_pi
  have h2 : |y| = 2 * π * N * |ζ.im| := by
    rw [hy, abs_neg, abs_mul, abs_mul, abs_mul, hs, abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos hN, mul_one]
  have h3 : |y| ≤ 2 * δ := by
    rw [abs_le] at h1 ⊢
    have e0 := Real.exp_pos y
    have e1 := Real.add_one_le_exp y
    have e2 := Real.add_one_le_exp (-y)
    have e3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    constructor
    · nlinarith
    · linarith [h1.2, abs_nonneg (Real.exp y - 1), h1.1]
  rw [h2] at h3
  rw [le_div_iff₀ hN]
  nlinarith [abs_nonneg ζ.im, mul_nonneg hN.le (abs_nonneg ζ.im)]

theorem Rect_eq_Box (x₁ x₂ τ : ℝ) : Rect x₁ x₂ 0 τ = Box (x₁ - τ) (x₂ + τ) τ := by ext w; simp [Rect, Box]

theorem mem_PosPsi {Ψ : ℂ → ℂ} {u v x : ℝ} : x ∈ PosPsi Ψ u v 0 ↔ x ∈ Icc u v ∧ Ψ x = -(‖Ψ x‖ : ℂ) := by simp [PosPsi]

/-- **The available positions and the zeros of 1 + Ψ** (13b_precision.tex:60-61, 76-81).  Let Ψ be holomorphic without zeros on
the open rectangle R = {x₁-τ < Re w < x₂+τ, |Im w| < τ}, let p' = σΨ'/(2πiNΨ), σ = ±1, satisfy Re p' ≥ b₀ > 0 and |p'| ≤ M there,
and let ||Ψ| - 1| ≤ δ on the real slice with δ ≤ 1/2 and Mδ/(Nb₀²) < τ.  Then the positions in [x₁,x₂], where Ψ = -|Ψ|, have
distances at least 1/(NM).  Every position x in [x₁,x₂] has a zero w of 1 + Ψ with |w - x| ≤ δ/(Nb₀); it is simple, and it is the
only zero in R within 1/(2NM) of x.  Every zero of 1 + Ψ in R with real part in [x₁,x₂] is within δ/(Nb₀) of a position. -/
theorem pos_zeros {Ψ : ℂ → ℂ} {x₁ x₂ τ σ N b₀ M δ : ℝ} (h : PhaseOn (Rect x₁ x₂ 0 τ) σ N b₀ M Ψ) (hσ : σ * σ = 1) (hN : 0 < N)
    (hb : 0 < b₀) (hτ : 0 < τ) (hδ : δ ≤ 1/2) (hm : ∀ x : ℝ, x ∈ Ioo (x₁ - τ) (x₂ + τ) → |‖Ψ x‖ - 1| ≤ δ)
    (hs : M * (δ / N) / b₀^2 < τ) :
    Sep (PosPsi Ψ x₁ x₂ 0) (1 / (N * M)) ∧
    (∀ x ∈ PosPsi Ψ x₁ x₂ 0, ∃ w ∈ Rect x₁ x₂ 0 τ, ‖w - x‖ ≤ δ / N / b₀ ∧ 1 + Ψ w = 0 ∧
      analyticOrderAt (fun w => 1 + Ψ w) w = 1 ∧ ∀ w' ∈ Rect x₁ x₂ 0 τ, 1 + Ψ w' = 0 → ‖w' - x‖ ≤ 1 / (2 * N * M) → w' = w) ∧
    ∀ w ∈ Rect x₁ x₂ 0 τ, w.re ∈ Icc x₁ x₂ → 1 + Ψ w = 0 → ∃ x ∈ PosPsi Ψ (x₁ - τ) (x₂ + τ) 0, ‖w - x‖ ≤ δ / N / b₀ := by
  rw [Rect_eq_Box] at h ⊢
  obtain ⟨P, hP⟩ := exists_P (Box_open _ _ _) (Box_convex _ _ _) h.hol h.ne hσ hN
  have hP1 := fun w hw => (hP w hw).1
  have hP2 := fun w hw => (hP w hw).2
  have hE : ∀ x : ℝ, x ∈ Ioo (x₁ - τ) (x₂ + τ) → |(P x).im| ≤ δ / N := fun x hx =>
    im_le_of_norm hσ hN (hP2 _ (real_mem hτ hx)) hδ (hm x hx)
  obtain ⟨a1, a2, a3⟩ := lemma_B2 hP1 hb h.low h.up hE hτ hσ hN hP2
  have hin : ∀ {x : ℝ}, x ∈ Icc x₁ x₂ → x ∈ Ioo (x₁ - τ) (x₂ + τ) := fun hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlev : ∀ {x : ℝ}, x ∈ Ioo (x₁ - τ) (x₂ + τ) → (Ψ x = -(‖Ψ x‖ : ℂ) ↔ HalfLev N (P x).re) := fun hx =>
    pos_iff_level hσ hN (hP2 _ (real_mem hτ hx))
  have hbM : ∀ {x : ℝ}, x ∈ Ioo (x₁ - τ) (x₂ + τ) → b₀ ≤ M ∧ 0 ≤ δ / N := fun hx =>
    ⟨(h.low _ (real_mem hτ hx)).trans ((Complex.re_le_norm _).trans (h.up _ (real_mem hτ hx))), (abs_nonneg _).trans (hE _ hx)⟩
  refine ⟨fun x hx y hy hne => ?_, fun x hx => ?_, fun w hw h1 h2 => ?_⟩
  · rw [mem_PosPsi] at hx hy
    exact a1 x (hin hx.1) y (hin hy.1) ((hlev (hin hx.1)).1 hx.2) ((hlev (hin hy.1)).1 hy.2) hne
  · rw [mem_PosPsi] at hx
    have hx1 := hin hx.1
    obtain ⟨k1, k2⟩ := hbM hx1
    have k3 : δ / N / b₀ < τ := by
      refine lt_of_le_of_lt ?_ hs
      rw [div_le_div_iff₀ hb (by positivity)]
      nlinarith [mul_nonneg k2 hb.le, mul_le_mul_of_nonneg_left k1 (mul_nonneg k2 hb.le)]
    obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := a2 x hx1 ((hlev hx1).1 hx.2) (by linarith [hx.1.1]) (by linarith [hx.1.2]) k3
    refine ⟨w, w1, w2, w3, w4, fun w' h1 h2 h3 => w6 w' h1 h2 ?_⟩
    by_contra hne
    have h4 := h2
    rw [hP2 w' h1, one_add_exp_iff hσ hN] at h4
    have h5 := h4.2.gap hN ((hlev hx1).1 hx.2) hne
    have h6 := (Complex.abs_re_le_norm (P w' - P x)).trans (lip hP1 h.up h1 (real_mem hτ hx1))
    rw [Complex.sub_re] at h6
    have hM : 0 < M := hb.trans_le k1
    have h7 := h6.trans (mul_le_mul_of_nonneg_left h3 hM.le)
    have h8 : N * (M * (1 / (2 * N * M))) = 1/2 := by field_simp
    have h9 := mul_le_mul_of_nonneg_left h7 hN.le
    rw [h8] at h9
    linarith
  · obtain ⟨x, x1, x2, -, x4⟩ := a3 w hw h2 (by linarith [h1.1]) (by linarith [h1.2])
    exact ⟨x, mem_PosPsi.2 ⟨Ioo_subset_Icc_self x1, (hlev x1).2 x2⟩, x4⟩

#print axioms lemma_B2
#print axioms pos_zeros

end XXZ.AnnalsGibbs.TBA.Pairs
end
