import AnnalsGibbs.ClaudeTBASplitA
import AnnalsGibbs.ClaudeTBAMomEx
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
The limits (3.14), (3.15) and (3.16) (04_inversion.tex:335-376) in probability, for general functions A and B.

The domain is the strip |Im ζ| < t without the lines Re ζ ∈ E, where E is a closed countable set.  The premises are

  (P1)  p = AB/(h_0h_D) → 1 in probability, uniformly on compact subsets of the domain,
  (P2)  E_L|p((B'/B - A'/A)/(2rL) - d)| → 0, uniformly on compact subsets of the domain, with d holomorphic on the domain.

Here h_0h_D = c(G_0G_1)^{rL}.  The conclusions, uniform on compact subsets of the domain in probability, are

  (3.14)  A'/(rLA) → G'/(2G) - d,   B'/(rLB) → G'/(2G) + d,   G = G_0G_1  (`split_prob`),

and, if |A| = |B| on the midline, Re d = 0 there (`midline_imag`) and

  (3.15)  (rL)⁻¹ log|A| → H_0 + I,   (rL)⁻¹ log|B| → H_1 - I,   H_i = log|G_i|  (`limitAB_unif`)

with I(x,y) = (H_1 - H_0)/2 + ∫_0^y Im d(x+ih) dh (`ID`).  This function is harmonic on the domain and odd in y, its normal
derivative at y = 0 is Im d(x) + ∂_yH_1(x,0) for x ∉ E (`ID_spec`, (3.16)), and it is the only harmonic function on the domain
which vanishes at y = 0 and has this normal derivative there (`ID_unique`).  Nothing is assumed about d on the excluded lines.
All these statements are local in x: every point of the domain lies in a rectangle a < x < b, |y| < t of the domain.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Seg InnerProductSpace Smooth

/-! ### The domain -/

/-- The strip |Im ζ| < t without the lines Re ζ ∈ E. -/
def offLines (t : ℝ) (E : Set ℝ) : Set ℂ := {ζ | |ζ.im| < t ∧ ζ.re ∉ E}

theorem offLines_open (t : ℝ) {E : Set ℝ} (hE : IsClosed E) : IsOpen (offLines t E) :=
  (strip_open t).inter (hE.isOpen_compl.preimage Complex.continuous_re)

theorem offLines_star (t : ℝ) (E : Set ℝ) : VertStar (offLines t E) := fun ζ hζ θ hθ => by
  have r1 : ((ζ.re : ℂ) + ((θ * ζ.im : ℝ) : ℂ) * Complex.I).re = ζ.re := by simp
  have r2 : ((ζ.re : ℂ) + ((θ * ζ.im : ℝ) : ℂ) * Complex.I).im = θ * ζ.im := by simp
  refine ⟨?_, by rw [r1]; exact hζ.2⟩
  rw [r2, abs_mul, abs_of_nonneg hθ.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt hζ.1

theorem offLines_real {t : ℝ} (ht : 0 < t) {E : Set ℝ} (x : ℝ) : (x:ℂ) ∈ offLines t E ↔ x ∉ E := by
  constructor
  · intro h; simpa using h.2
  · intro h; exact ⟨by simpa using ht, by simpa using h⟩

theorem offLines_sub (t : ℝ) (E : Set ℝ) : offLines t E ⊆ Smooth.strip t := fun _ h => h.1

theorem offLines_conj {t : ℝ} {E : Set ℝ} {ζ : ℂ} (hζ : ζ ∈ offLines t E) : conj ζ ∈ offLines t E := by
  refine ⟨?_, by rw [Complex.conj_re]; exact hζ.2⟩
  rw [Complex.conj_im, abs_neg]; exact hζ.1

/-- The rectangle a < Re ζ < b, |Im ζ| < t. -/
def rect (t a b : ℝ) : Set ℂ := {ζ | |ζ.im| < t ∧ ζ.re ∈ Ioo a b}

theorem rect_open (t a b : ℝ) : IsOpen (rect t a b) := (strip_open t).inter (isOpen_Ioo.preimage Complex.continuous_re)

theorem rect_convex (t a b : ℝ) : Convex ℝ (rect t a b) :=
  (strip_convex t).inter ((convex_Ioo a b).is_linear_preimage Complex.reCLM.isLinear)

theorem rect_real {t : ℝ} (ht : 0 < t) {a b x : ℝ} (hx : x ∈ Ioo a b) : (x:ℂ) ∈ rect t a b :=
  ⟨by simpa using ht, by simpa using hx⟩

theorem rect_vert {t a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : |y| < t) : (x + y * Complex.I : ℂ) ∈ rect t a b :=
  ⟨by simpa using hy, by simpa using hx⟩

/-- Every point of the domain lies in a rectangle a < Re ζ < b, |Im ζ| < t of the domain. -/
theorem exists_rect {t : ℝ} {E : Set ℝ} (hE : IsClosed E) {x : ℝ} (hx : x ∉ E) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧ (∀ y ∈ Ioo a b, y ∉ E) ∧ rect t a b ⊆ offLines t E := by
  obtain ⟨a, b, h1, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hE.isOpen_compl.mem_nhds hx)
  exact ⟨a, b, h1, fun y hy => h2 hy, fun w hw => ⟨hw.1, h2 hw.2⟩⟩

/-- Two holomorphic functions on a rectangle that agree at its real points are equal. -/
theorem rect_eq {t : ℝ} (ht : 0 < t) {a b : ℝ} {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (rect t a b))
    (hg : AnalyticOnNhd ℂ g (rect t a b)) (h : ∀ x ∈ Ioo a b, f (x:ℂ) = g x) {ζ : ℂ} (hζ : ζ ∈ rect t a b) : f ζ = g ζ := by
  have hx : ζ.re ∈ Ioo a b := hζ.2
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (rect_convex t a b).isPreconnected (rect_real ht hx) ?_ hζ
  have h2 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] ζ.re) (𝓝[≠] (ζ.re : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => hx (Complex.ofReal_injective h)
  have h3 : ∀ᶠ x : ℝ in 𝓝[≠] ζ.re, f x = g x := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)] with x hx using h x hx
  exact h2.frequently h3.frequently

/-! ### The function I_D -/

/-- ∫_0^y Im d(x+ih) dh at ζ = x + iy. -/
def vertI (d : ℂ → ℂ) (ζ : ℂ) : ℝ := ∫ h in (0:ℝ)..ζ.im, (d (ζ.re + h * Complex.I)).im

/-- I_D(x,y) = (H_D - H_0)/2 + ∫_0^y Im d_D(x+ih) dh, H_0 = log|G₀|, H_D = log|G₁|, at ζ = x + iy (04_inversion.tex:363-366). -/
def ID (G₀ G₁ d : ℂ → ℂ) (ζ : ℂ) : ℝ := (Real.log ‖G₁ ζ‖ - Real.log ‖G₀ ζ‖) / 2 + vertI d ζ

section Data
variable {t : ℝ} {E : Set ℝ} {d G₀ G₁ : ℂ → ℂ}

/-- The derivative of Re Φ(x+iy) in y is -Im Φ'. -/
theorem re_vertical {Φ : ℂ → ℂ} {p : ℂ} {x y : ℝ} (h : HasDerivAt Φ p (x + y * Complex.I)) :
    HasDerivAt (fun y : ℝ => (Φ (x + y * Complex.I)).re) (-p.im) y := by
  have h1 : HasDerivAt (fun y : ℝ => Φ (x + y * Complex.I)) (p * Complex.I) y := h.comp_of_eq y (hasDerivAt_vert x y) rfl
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h1).congr_deriv (by simp)

/-- Let d be holomorphic on a rectangle and imaginary at its real points.  Then ∫_0^y Im d(x+ih) dh = -Re Φ(x+iy) on the rectangle
for a primitive Φ of d. -/
theorem vertI_prim {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hd : DifferentiableOn ℂ d (rect t a b)) (h0 : ∀ x ∈ Ioo a b, (d x).re = 0)
    (ht : 0 < t) : ∃ Φ : ℂ → ℂ, (∀ ζ ∈ rect t a b, HasDerivAt Φ (d ζ) ζ) ∧ ∀ ζ ∈ rect t a b, vertI d ζ = -(Φ ζ).re := by
  obtain ⟨Φ, hΦ⟩ := (rect_convex t a b).exists_forall_hasDerivWithinAt (𝕜 := ℂ) (f := d) hd
  have h1 : ∀ w ∈ rect t a b, HasDerivAt Φ (d w) w := fun w hw => (hΦ w hw).hasDerivAt ((rect_open t a b).mem_nhds hw)
  have h2 : ∀ x ∈ Ioo a b, HasDerivAt (fun x : ℝ => (Φ x).re) 0 x := fun x hx => by
    have h3 : HasDerivAt (fun x : ℝ => Φ (x:ℂ)) (d x) x := (h1 x (rect_real ht hx)).comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h3).congr_deriv (h0 x hx)
  have h3 : ∀ x ∈ Ioo a b, (Φ x).re = (Φ x₀).re := fun x hx =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun v hv => (h2 v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (h2 v hv).deriv) hx hx₀
  refine ⟨fun w => Φ w - Φ x₀, fun w hw => (h1 w hw).sub_const _, fun ζ hζ => ?_⟩
  have h4 : ∀ h ∈ uIcc 0 ζ.im, |h| < t := fun h hh => by
    have := abs_sub_left_of_mem_uIcc hh
    rw [sub_zero, sub_zero] at this
    exact this.trans_lt hζ.1
  have h5 : ∀ h ∈ uIcc 0 ζ.im, HasDerivAt (fun h : ℝ => -(Φ (ζ.re + h * Complex.I)).re) (d (ζ.re + h * Complex.I)).im h :=
    fun h hh => (re_vertical (h1 _ (rect_vert hζ.2 (h4 h hh)))).neg.congr_deriv (neg_neg _)
  have h7 : ContinuousOn (fun h : ℝ => (d (ζ.re + h * Complex.I)).im) (uIcc 0 ζ.im) :=
    Complex.continuous_im.comp_continuousOn (hd.continuousOn.comp (by fun_prop) fun h hh => rect_vert hζ.2 (h4 h hh))
  unfold vertI
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h5 h7.intervalIntegrable, Complex.re_add_im, Complex.ofReal_zero, zero_mul,
    add_zero, h3 _ hζ.2, Complex.sub_re]
  ring

/-- Let d be holomorphic on the strip without the lines Re ζ ∈ E and imaginary at the real points of this set.  Then
∫_0^y Im d(x+ih) dh is harmonic there, it vanishes at y = 0, and its derivative in y is Im d. -/
theorem vertI_spec (ht : 0 < t) (hE : IsClosed E) (hd : DifferentiableOn ℂ d (offLines t E))
    (h0 : ∀ x : ℝ, x ∉ E → (d x).re = 0) :
    HarmonicOnNhd (vertI d) (offLines t E) ∧ (∀ x : ℝ, vertI d x = 0) ∧
      ∀ ζ ∈ offLines t E, HasDerivAt (fun h : ℝ => vertI d (ζ.re + h * Complex.I)) (d ζ).im ζ.im := by
  have key : ∀ ζ ∈ offLines t E, ∃ (V : Set ℂ) (Φ : ℂ → ℂ), IsOpen V ∧ ζ ∈ V ∧ (∀ w ∈ V, HasDerivAt Φ (d w) w) ∧
      ∀ w ∈ V, vertI d w = -(Φ w).re := fun ζ hζ => by
    obtain ⟨a, b, hx, hab, hsub⟩ := exists_rect (t := t) hE hζ.2
    obtain ⟨Φ, p1, p2⟩ := vertI_prim hx (hd.mono hsub) (fun x hx => h0 x (hab x hx)) ht
    exact ⟨rect t a b, Φ, rect_open t a b, ⟨hζ.1, hx⟩, p1, p2⟩
  refine ⟨fun ζ hζ => ?_, fun x => by simp [vertI], fun ζ hζ => ?_⟩
  · obtain ⟨V, Φ, hV, hm, p1, p2⟩ := key ζ hζ
    have a1 : DifferentiableOn ℂ (fun w => -Φ w) V := fun w hw => (p1 w hw).differentiableAt.neg.differentiableWithinAt
    refine (harmonicAt_congr_nhds ?_).2 (a1.analyticAt (hV.mem_nhds hm)).harmonicAt_re
    exact eventually_of_mem (hV.mem_nhds hm) fun w hw => (p2 w hw).trans (Complex.neg_re _).symm
  · obtain ⟨V, Φ, hV, hm, p1, p2⟩ := key ζ hζ
    have h1 : HasDerivAt Φ (d ζ) (ζ.re + ζ.im * Complex.I) := by rw [Complex.re_add_im]; exact p1 ζ hm
    have h2 := (re_vertical h1).neg
    have h3 : ContinuousAt (fun h : ℝ => (ζ.re + h * Complex.I : ℂ)) ζ.im := (hasDerivAt_vert ζ.re ζ.im).continuousAt
    have h4 : ∀ᶠ h : ℝ in 𝓝 ζ.im, (ζ.re + h * Complex.I : ℂ) ∈ V :=
      h3 (hV.mem_nhds (by beta_reduce; rw [Complex.re_add_im]; exact hm))
    exact (h2.congr_of_eventuallyEq (h4.mono fun h hh => p2 _ hh)).congr_deriv (neg_neg _)

/-- The reflection d(conj ζ) = -conj d(ζ) for a holomorphic function on the strip without the lines Re ζ ∈ E which is imaginary at
the real points of this set. -/
theorem imag_refl (ht : 0 < t) (hE : IsClosed E) (hd : DifferentiableOn ℂ d (offLines t E))
    (h0 : ∀ x : ℝ, x ∉ E → (d x).re = 0) {ζ : ℂ} (hζ : ζ ∈ offLines t E) : d (conj ζ) = -conj (d ζ) := by
  obtain ⟨a, b, hx, hab, hsub⟩ := exists_rect (t := t) hE hζ.2
  have hc : ∀ w ∈ rect t a b, conj w ∈ rect t a b := fun w hw => by
    refine ⟨?_, by rw [Complex.conj_re]; exact hw.2⟩
    rw [Complex.conj_im, abs_neg]; exact hw.1
  have hdr := hd.mono hsub
  have hda : ∀ w ∈ rect t a b, DifferentiableAt ℂ d w := fun w hw => hdr.differentiableAt ((rect_open t a b).mem_nhds hw)
  have a2 : AnalyticOnNhd ℂ (fun w => -conj (d (conj w))) (rect t a b) := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) (rect_open t a b)
    have h1 := (hda _ (hc w hw)).conj_conj
    rw [Complex.conj_conj] at h1
    exact h1.neg.differentiableWithinAt
  have h3 := rect_eq ht (hdr.analyticOnNhd (rect_open t a b)) a2 (fun x hx => by
    beta_reduce
    rw [Complex.conj_ofReal]
    apply Complex.ext
    · rw [Complex.neg_re, Complex.conj_re, h0 x (hab x hx), neg_zero]
    · rw [Complex.neg_im, Complex.conj_im, neg_neg]) (⟨hζ.1, hx⟩ : ζ ∈ rect t a b)
  rw [h3, map_neg, Complex.conj_conj, neg_neg]

/-- **(3.16).**  Let G₀, G₁, d be holomorphic on the strip |y| < t without the lines x ∈ E, let G₀, G₁ have no zeros there and
|G₀(x+iy)| = |G₁(x-iy)|, and let d be imaginary for y = 0, x ∉ E.  Then I_D is harmonic on this set, zero at y = 0 and odd in y,
and its normal derivative at y = 0 is Im d(x) + ∂_y log|G₁| for x ∉ E. -/
theorem ID_spec (ht : 0 < t) (hE : IsClosed E) (hG₀ : DifferentiableOn ℂ G₀ (offLines t E)) (h₀ : ∀ ζ ∈ offLines t E, G₀ ζ ≠ 0)
    (hG₁ : DifferentiableOn ℂ G₁ (offLines t E)) (h₁ : ∀ ζ ∈ offLines t E, G₁ ζ ≠ 0)
    (hs : ∀ ζ ∈ offLines t E, ‖G₀ ζ‖ = ‖G₁ (conj ζ)‖) (hd : DifferentiableOn ℂ d (offLines t E))
    (h0 : ∀ x : ℝ, x ∉ E → (d x).re = 0) :
    HarmonicOnNhd (ID G₀ G₁ d) (offLines t E) ∧ (∀ x : ℝ, x ∉ E → ID G₀ G₁ d x = 0) ∧
      (∀ ζ ∈ offLines t E, ID G₀ G₁ d (conj ζ) = -ID G₀ G₁ d ζ) ∧
      ∀ x : ℝ, x ∉ E → ∀ e : ℝ, HasDerivAt (fun y : ℝ => Real.log ‖G₁ (x + y * Complex.I)‖) e 0 →
        HasDerivAt (fun y : ℝ => ID G₀ G₁ d (x + y * Complex.I)) ((d x).im + e) 0 := by
  obtain ⟨v1, v2, v3⟩ := vertI_spec ht hE hd h0
  refine ⟨fun ζ hζ => ?_, fun x hx => ?_, fun ζ hζ => ?_, fun x hx e he => ?_⟩
  · have hn := (offLines_open t hE).mem_nhds hζ
    have a1 := (hG₁.analyticAt hn).harmonicAt_log_norm (h₁ ζ hζ)
    have a0 := (hG₀.analyticAt hn).harmonicAt_log_norm (h₀ ζ hζ)
    have a2 := ((a1.add ((a0.const_smul (c := (-1:ℝ))))).const_smul (c := (1/2:ℝ))).add (v1 ζ hζ)
    refine (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 a2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ID]
    ring
  · unfold ID
    rw [v2, hs x ((offLines_real ht x).2 hx), Complex.conj_ofReal, sub_self, zero_div, add_zero]
  · have e1 := hs ζ hζ
    have e2 := hs (conj ζ) (offLines_conj hζ)
    rw [Complex.conj_conj] at e2
    have e3 : vertI d (conj ζ) = -vertI d ζ := by
      have e4 := intervalIntegral.integral_comp_neg (a := 0) (b := ζ.im) (fun h : ℝ => (d (ζ.re + h * Complex.I)).im)
      have e5 : ∫ h in (0:ℝ)..ζ.im, (d (ζ.re + ((-h : ℝ) : ℂ) * Complex.I)).im =
          ∫ h in (0:ℝ)..ζ.im, (d (ζ.re + h * Complex.I)).im := by
        refine intervalIntegral.integral_congr fun h hh => ?_
        have h1 : |h| < t := by
          have := abs_sub_left_of_mem_uIcc hh
          rw [sub_zero, sub_zero] at this
          exact this.trans_lt hζ.1
        have h2 := imag_refl ht hE hd h0 (ζ := (ζ.re : ℂ) + h * Complex.I) ⟨by simpa using h1, by simpa using hζ.2⟩
        have h3 : conj ((ζ.re : ℂ) + h * Complex.I) = ζ.re + ((-h : ℝ) : ℂ) * Complex.I := by
          rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        beta_reduce
        rw [← h3, h2, Complex.neg_im, Complex.conj_im, neg_neg]
      rw [e5, neg_zero] at e4
      unfold vertI
      rw [Complex.conj_im, Complex.conj_re, e4, intervalIntegral.integral_symm]
    unfold ID
    rw [e3, e2, e1]; ring
  · have h2 : HasDerivAt (fun y : ℝ => Real.log ‖G₀ (x + y * Complex.I)‖) (-e) 0 := by
      have h3 : HasDerivAt (fun y : ℝ => Real.log ‖G₁ (x + (-y : ℝ) * Complex.I)‖) (-e) 0 := by
        have h4 : HasDerivAt (fun y : ℝ => Real.log ‖G₁ (x + y * Complex.I)‖) e (-(0:ℝ)) := by rwa [neg_zero]
        have h5 := h4.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
        exact h5.congr_deriv (by ring)
      refine h3.congr_of_eventuallyEq ?_
      have h6 : ∀ᶠ h : ℝ in 𝓝 0, |h| < t := (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using ht)
      refine h6.mono fun y hy => ?_
      have h7 := hs ((x:ℂ) + y * Complex.I) ⟨by simpa using hy, by simpa using hx⟩
      beta_reduce
      rw [h7]
      congr 3
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have h8 := v3 x ((offLines_real ht x).2 hx)
    rw [Complex.ofReal_re, Complex.ofReal_im] at h8
    have h9 := ((he.sub h2).div_const 2).add h8
    refine h9.congr_deriv ?_
    ring

/-- A harmonic function on the strip without the lines Re ζ ∈ E which vanishes together with its normal derivative for y = 0,
x ∉ E, is zero. -/
theorem harm_unique (ht : 0 < t) (hE : IsClosed E) {u : ℂ → ℝ} (hu : HarmonicOnNhd u (offLines t E))
    (u0 : ∀ x : ℝ, x ∉ E → u x = 0) (u1 : ∀ x : ℝ, x ∉ E → HasDerivAt (fun y : ℝ => u (x + y * Complex.I)) 0 0) {ζ : ℂ}
    (hζ : ζ ∈ offLines t E) : u ζ = 0 := by
  obtain ⟨a, b, hx, hab, hsub⟩ := exists_rect (t := t) hE hζ.2
  have hd : ∀ w ∈ rect t a b, DifferentiableAt ℝ u w := fun w hw => (hu w (hsub hw)).1.differentiableAt (by norm_num)
  have hv : ∀ x y : ℝ, (x + y * Complex.I : ℂ) ∈ rect t a b →
      HasDerivAt (fun y : ℝ => u (x + y * Complex.I)) (fderiv ℝ u (x + y * Complex.I) Complex.I) y := fun x y h =>
    (hd _ h).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_vert x y)
  -- the holomorphic function ∂_x u - i ∂_y u
  have ag : AnalyticOnNhd ℂ (fun w => (fderiv ℝ u w 1 : ℂ) - Complex.I * fderiv ℝ u w Complex.I) (rect t a b) := fun w hw =>
    HarmonicAt.analyticAt_complex_partial (hu w (hsub hw))
  have axis : ∀ x ∈ Ioo a b, (fderiv ℝ u x 1 : ℂ) - Complex.I * fderiv ℝ u x Complex.I = 0 := fun x hx => by
    have a1 : fderiv ℝ u x 1 = 0 := by
      have h2 := (hd _ (rect_real ht hx)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_horiz x)
      exact h2.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => u0 y (hab y hy)))
    have a2 : fderiv ℝ u x Complex.I = 0 := by
      have h2 := hv x 0 (by simpa using rect_real ht hx)
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact h2.unique (u1 x (hab x hx))
    rw [a1, a2]; simp
  have k : ∀ y : ℝ, |y| < t → HasDerivAt (fun y : ℝ => u (ζ.re + y * Complex.I)) 0 y := fun y hy => by
    have h3 := congrArg Complex.im (rect_eq ht ag (analyticOnNhd_const (v := (0:ℂ))) axis (rect_vert hx hy))
    have h4 : fderiv ℝ u (ζ.re + y * Complex.I) Complex.I = 0 := by simpa using h3
    rw [← h4]; exact hv _ y (rect_vert hx hy)
  have h5 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun v hv => (k v (abs_lt.2 hv)).differentiableAt.differentiableWithinAt) (fun v hv => (k v (abs_lt.2 hv)).deriv)
    (abs_lt.1 hζ.1 : ζ.im ∈ Ioo (-t) t) (⟨by linarith, ht⟩ : (0:ℝ) ∈ Ioo (-t) t)
  beta_reduce at h5
  rwa [Complex.re_add_im, Complex.ofReal_zero, zero_mul, add_zero, u0 _ hζ.2] at h5

/-- Uniqueness: a harmonic function on the strip without the lines x ∈ E that vanishes at y = 0 and has the normal derivative
(3.16) there, for x ∉ E, is I_D. -/
theorem ID_unique (ht : 0 < t) (hE : IsClosed E) (hG₀ : DifferentiableOn ℂ G₀ (offLines t E))
    (h₀ : ∀ ζ ∈ offLines t E, G₀ ζ ≠ 0) (hG₁ : DifferentiableOn ℂ G₁ (offLines t E)) (h₁ : ∀ ζ ∈ offLines t E, G₁ ζ ≠ 0)
    (hs : ∀ ζ ∈ offLines t E, ‖G₀ ζ‖ = ‖G₁ (conj ζ)‖) (hd : DifferentiableOn ℂ d (offLines t E))
    (h0 : ∀ x : ℝ, x ∉ E → (d x).re = 0) {I : ℂ → ℝ} (i1 : HarmonicOnNhd I (offLines t E)) (i2 : ∀ x : ℝ, x ∉ E → I x = 0)
    {e : ℝ → ℝ} (he : ∀ x : ℝ, x ∉ E → HasDerivAt (fun y : ℝ => Real.log ‖G₁ (x + y * Complex.I)‖) (e x) 0)
    (i3 : ∀ x : ℝ, x ∉ E → HasDerivAt (fun y : ℝ => I (x + y * Complex.I)) ((d x).im + e x) 0) {ζ : ℂ}
    (hζ : ζ ∈ offLines t E) : I ζ = ID G₀ G₁ d ζ := by
  obtain ⟨s1, s2, -, s4⟩ := ID_spec ht hE hG₀ h₀ hG₁ h₁ hs hd h0
  refine sub_eq_zero.1 (harm_unique ht hE (u := fun ζ => I ζ - ID G₀ G₁ d ζ) (fun z hz => ?_) (fun x hx => ?_)
    (fun x hx => ?_) hζ)
  · refine (harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).1 ((i1 z hz).add ((s1 z hz).const_smul (c := (-1:ℝ))))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · beta_reduce
    rw [i2 x hx, s2 x hx, sub_self]
  · exact ((i3 x hx).sub (s4 x hx (e x) (he x hx))).congr_deriv (sub_self _)

end Data

/-! ### The limits in probability -/

section Limits
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  [∀ L, IsProbabilityMeasure (P L)] {n : ℕ → ℕ} {A B : ∀ L, Ω L → ℂ → ℂ}

/-- The premises of the two theorems below: p = AB/(cG^{rL}) → 1 in probability, and E_L|p((B'/B - A'/A)/(2rL) - d)| → 0, both
uniformly on compact subsets of U; here n(L) = rL. -/
structure TwoEst (P : ∀ L, Measure (Ω L)) (U : Set ℂ) (n : ℕ → ℕ) (c G d : ℂ → ℂ) (A B : ∀ L, Ω L → ℂ → ℂ) : Prop where
  one : ProbZero P U fun L ω ζ => quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ - 1
  der : MeanZero P U fun L ω ζ => wron (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ / (2 * (n L : ℂ)) -
    quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ * d ζ

/-- An event of probability less than one does not contain all samples. -/
theorem exists_outside {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω} (h : P S < 1) :
    ∃ ω, ω ∉ S := by
  refine (ne_univ_iff_exists_notMem _).1 fun h2 => ?_
  rw [h2, measure_univ] at h
  exact lt_irrefl _ h

section General
variable {U : Set ℂ} {c G d : ℂ → ℂ}

/-- The events of the two estimates, from the deterministic statement. -/
theorem TwoEst.events (hU : IsOpen U) (hc : DifferentiableOn ℂ c U) (hc0 : ∀ ζ ∈ U, c ζ ≠ 0) (hG : DifferentiableOn ℂ G U)
    (hG0 : ∀ ζ ∈ U, G ζ ≠ 0) (hd : DifferentiableOn ℂ d U) (hn : Tendsto n atTop atTop)
    (hA : ∀ L ω, DifferentiableOn ℂ (A L ω) U) (hB : ∀ L ω, DifferentiableOn ℂ (B L ω) U) (h : TwoEst P U n c G d A B)
    {δ : ℝ} (hδ : 0 < δ) {n₀ : ℕ} {K' : Set ℂ} (hK' : IsCompact K') (hKU : K' ⊆ U) {S : ∀ L, Set (Ω L)}
    (hS : ∀ L ω, n₀ ≤ n L → (∀ ζ ∈ K', ‖quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ - 1‖ < δ) →
      (∀ ζ ∈ K', ‖wron (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ / (2 * (n L : ℂ)) -
        quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ * d ζ‖ < δ) → ω ∉ S L) :
    Tendsto (fun L => P L (S L)) atTop (𝓝 0) := by
  have h1 : ∀ L ω, DifferentiableOn ℂ (fun ζ => wron (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ / (2 * (n L : ℂ)) -
      quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ * d ζ) U := fun L ω => by
    have hH : DifferentiableOn ℂ (fun ζ => c ζ * G ζ ^ n L) U := hc.mul (hG.pow _)
    have hH0 : ∀ ζ ∈ U, c ζ * G ζ ^ n L ≠ 0 := fun z hz => mul_ne_zero (hc0 z hz) (pow_ne_zero _ (hG0 z hz))
    have w1 : DifferentiableOn ℂ (wron (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω)) U :=
      (((hA L ω).mul ((hB L ω).deriv hU)).sub (((hA L ω).deriv hU).mul (hB L ω))).div hH hH0
    have w2 : DifferentiableOn ℂ (quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω)) U := ((hA L ω).mul (hB L ω)).div hH hH0
    exact (w1.div_const _).sub (w2.mul hd)
  refine prob_union (h.one K' hK' hKU δ hδ) ((h.der.prob hU h1) K' hK' hKU δ hδ) ?_
  filter_upwards [hn.eventually_ge_atTop n₀] with L hL ω hω
  by_contra h2
  rw [mem_union, not_or] at h2
  refine hS L ω hL (fun ζ hζ => ?_) (fun ζ hζ => ?_) hω
  · exact not_le.1 fun h3 => h2.1 ⟨ζ, hζ, h3⟩
  · exact not_le.1 fun h3 => h2.2 ⟨ζ, hζ, h3⟩

/-- **(3.14).**  In probability, uniformly on compact subsets of U, A and B have no zeros, B'/(rLB) → G'/(2G) + d and
A'/(rLA) → G'/(2G) - d. -/
theorem split_prob (hU : IsOpen U) (hc : DifferentiableOn ℂ c U) (hc0 : ∀ ζ ∈ U, c ζ ≠ 0) (hG : DifferentiableOn ℂ G U)
    (hG0 : ∀ ζ ∈ U, G ζ ≠ 0) (hd : DifferentiableOn ℂ d U) (hn : Tendsto n atTop atTop)
    (hA : ∀ L ω, DifferentiableOn ℂ (A L ω) U) (hB : ∀ L ω, DifferentiableOn ℂ (B L ω) U) (h : TwoEst P U n c G d A B)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K, A L ω ζ ≠ 0 ∧ B L ω ζ ≠ 0 ∧
      ‖logDeriv (B L ω) ζ / n L - (logDeriv G ζ / 2 + d ζ)‖ < ε ∧ ‖logDeriv (A L ω) ζ / n L - (logDeriv G ζ / 2 - d ζ)‖ < ε})
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, -, n₀, -, K', k1, -, k3, H⟩ := split_core (d := d) hU hc hc0 hG hG0 hK hKU hε
  exact h.events hU hc hc0 hG hG0 hd hn hA hB hδ (n₀ := n₀) k1 k3 fun L ω h1 h2 h3 h4 =>
    h4 (H (n L) h1 (A L ω) (B L ω) (hA L ω) (hB L ω) h2 h3)

/-- If |A| = |B| at the real points of U then d is imaginary there. -/
theorem midline_imag (hU : IsOpen U) (hc : DifferentiableOn ℂ c U) (hc0 : ∀ ζ ∈ U, c ζ ≠ 0) (hG : DifferentiableOn ℂ G U)
    (hG0 : ∀ ζ ∈ U, G ζ ≠ 0) (hd : DifferentiableOn ℂ d U) (hn : Tendsto n atTop atTop)
    (hA : ∀ L ω, DifferentiableOn ℂ (A L ω) U) (hB : ∀ L ω, DifferentiableOn ℂ (B L ω) U) (h : TwoEst P U n c G d A B)
    (hAB : ∀ L ω, ∀ x : ℝ, (x:ℂ) ∈ U → ‖A L ω x‖ = ‖B L ω x‖) {x : ℝ} (hx : (x:ℂ) ∈ U) : (d x).re = 0 := by
  by_contra h0
  have hε : 0 < |(d x).re| := abs_pos.2 h0
  have h1 := split_prob hU hc hc0 hG hG0 hd hn hA hB h (isCompact_singleton (x := (x:ℂ))) (singleton_subset_iff.2 hx) hε
  obtain ⟨L, hL⟩ := (h1.eventually (gt_mem_nhds (zero_lt_one (α := ℝ≥0∞)))).exists
  obtain ⟨ω, hω⟩ := exists_outside hL
  obtain ⟨a0, b0, h3, h4⟩ := (not_not.1 hω) x rfl
  have e1 : (logDeriv (A L ω) x).re = (logDeriv (B L ω) x).re := by
    have d1 := log_horizontal ((hA L ω).differentiableAt (hU.mem_nhds hx)) a0
    have d2 := log_horizontal ((hB L ω).differentiableAt (hU.mem_nhds hx)) b0
    refine d1.unique (d2.congr_of_eventuallyEq ?_)
    have h5 : ∀ᶠ y : ℝ in 𝓝 x, (y:ℂ) ∈ U := Complex.continuous_ofReal.continuousAt.eventually (hU.mem_nhds hx)
    exact h5.mono fun y hy => by beta_reduce; rw [hAB L ω y hy]
  have h5 := (Complex.abs_re_le_norm _).trans_lt h3
  have h6 := (Complex.abs_re_le_norm _).trans_lt h4
  have r1 : ∀ z : ℂ, (z / (n L : ℂ)).re = z.re / n L := fun z => by
    rw [show (n L : ℂ) = ((n L : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  rw [Complex.sub_re, Complex.add_re, r1] at h5
  rw [Complex.sub_re, Complex.sub_re, r1, e1] at h6
  have h7 := abs_sub ((logDeriv (A L ω) x).re / n L - ((logDeriv G x / 2).re - (d x).re))
    ((logDeriv (B L ω) x).re / n L - ((logDeriv G x / 2).re + (d x).re))
  rw [e1, show (logDeriv (B L ω) x).re / n L - ((logDeriv G x / 2).re - (d x).re) -
    ((logDeriv (B L ω) x).re / n L - ((logDeriv G x / 2).re + (d x).re)) = 2 * (d x).re by ring, abs_mul, abs_two] at h7
  linarith

end General

section Strip
variable {t : ℝ} {E : Set ℝ} {c G₀ G₁ d : ℂ → ℂ}

/-- **(3.15).**  Let |A| = |B| on the midline.  In probability, uniformly on compact subsets of the strip without the excluded
lines, A and B have no zeros, (rL)⁻¹ log|A| → H_0 + I_D and (rL)⁻¹ log|B| → H_D - I_D, with H_0 = log|G₀|, H_D = log|G₁| and
I_D(x,y) = (H_D - H_0)/2 + ∫_0^y Im d(x+ih) dh.  Moreover d is imaginary for y = 0, x ∉ E. -/
theorem limitAB_unif (ht : 0 < t) (hE : IsClosed E) (hc : DifferentiableOn ℂ c (offLines t E))
    (hc0 : ∀ ζ ∈ offLines t E, c ζ ≠ 0) (hG₀ : DifferentiableOn ℂ G₀ (offLines t E)) (h₀ : ∀ ζ ∈ offLines t E, G₀ ζ ≠ 0)
    (hG₁ : DifferentiableOn ℂ G₁ (offLines t E)) (h₁ : ∀ ζ ∈ offLines t E, G₁ ζ ≠ 0) (hd : DifferentiableOn ℂ d (offLines t E))
    (hn : Tendsto n atTop atTop) (hA : ∀ L ω, DifferentiableOn ℂ (A L ω) (offLines t E))
    (hB : ∀ L ω, DifferentiableOn ℂ (B L ω) (offLines t E)) (h : TwoEst P (offLines t E) n c (fun ζ => G₀ ζ * G₁ ζ) d A B)
    (hAB : ∀ L ω, ∀ x : ℝ, x ∉ E → ‖A L ω x‖ = ‖B L ω x‖) :
    (∀ x : ℝ, x ∉ E → (d x).re = 0) ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ offLines t E → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K,
        (A L ω ζ ≠ 0 ∧ |lg (n L) (A L ω ζ) - (Real.log ‖G₀ ζ‖ + ID G₀ G₁ d ζ)| < ε) ∧
          B L ω ζ ≠ 0 ∧ |lg (n L) (B L ω ζ) - (Real.log ‖G₁ ζ‖ - ID G₀ G₁ d ζ)| < ε}) atTop (𝓝 0) := by
  have hU := offLines_open t hE
  have hG : DifferentiableOn ℂ (fun ζ => G₀ ζ * G₁ ζ) (offLines t E) := hG₀.mul hG₁
  have hG0 : ∀ ζ ∈ offLines t E, G₀ ζ * G₁ ζ ≠ 0 := fun ζ hζ => mul_ne_zero (h₀ ζ hζ) (h₁ ζ hζ)
  have hAB' : ∀ L ω, ∀ x : ℝ, (x:ℂ) ∈ offLines t E → ‖A L ω x‖ = ‖B L ω x‖ := fun L ω x hx =>
    hAB L ω x ((offLines_real ht x).1 hx)
  have hre : ∀ x : ℝ, x ∉ E → (d x).re = 0 := fun x hx =>
    midline_imag hU hc hc0 hG hG0 hd hn hA hB h hAB' ((offLines_real ht x).2 hx)
  refine ⟨hre, fun K hK hKU ε hε => ?_⟩
  obtain ⟨-, v2, v3⟩ := vertI_spec ht hE hd hre
  obtain ⟨δ, hδ, n₀, -, K', k1, k3, H⟩ := int_core (J := vertI d) hU (offLines_star t E) hc hc0 hG hG0 (fun x _ => v2 x)
    v3 hK hKU hε
  refine h.events hU hc hc0 hG hG0 hd hn hA hB hδ (n₀ := n₀) k1 k3 fun L ω h1 h2 h3 h4 => h4 fun ζ hζ => ?_
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := H (n L) h1 (A L ω) (B L ω) (hA L ω) (hB L ω) (hAB' L ω) h2 h3 ζ hζ
  have e1 : Real.log ‖G₀ ζ * G₁ ζ‖ = Real.log ‖G₀ ζ‖ + Real.log ‖G₁ ζ‖ := by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (h₀ ζ (hKU hζ))) (norm_ne_zero_iff.2 (h₁ ζ (hKU hζ)))]
  rw [e1] at a1 b1
  refine ⟨⟨a0, ?_⟩, b0, ?_⟩
  · rwa [show Real.log ‖G₀ ζ‖ + ID G₀ G₁ d ζ = (Real.log ‖G₀ ζ‖ + Real.log ‖G₁ ζ‖)/2 + vertI d ζ by unfold ID; ring]
  · rwa [show Real.log ‖G₁ ζ‖ - ID G₀ G₁ d ζ = (Real.log ‖G₀ ζ‖ + Real.log ‖G₁ ζ‖)/2 - vertI d ζ by unfold ID; ring]

end Strip
end Limits

#print axioms vertI_spec
#print axioms ID_spec
#print axioms ID_unique
#print axioms split_prob
#print axioms midline_imag
#print axioms limitAB_unif
end XXZ.AnnalsGibbs.TBA.Inv
end
