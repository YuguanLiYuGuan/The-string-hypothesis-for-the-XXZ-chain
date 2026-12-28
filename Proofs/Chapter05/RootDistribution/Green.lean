import AnnalsGibbs.ClaudeTBAGradD
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
Green's identity on the two sides of a horizontal line (10_axisroots.tex:153-161, 13_matching.tex:31-38 and 56-64).

`green`: let f be continuous on the strip |Im w| < r and harmonic there off the real line, and let its normal derivative ∂_yf be
bounded on bounded sets, with the one-sided limits P(x) for y → 0⁺ and M(x) for y → 0⁻.  Then for test functions a(x)η(y)
∫∫ f Δ(aη) dx dy = η(0) ∫ (P - M) a dx: the distributional Laplacian of f is the jump of the normal derivative on the line.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Original

/-- The point x + iy. -/
def pt (x y : ℝ) : ℂ := x + y * Complex.I

@[simp] theorem pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] theorem pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]

theorem pt_eta (w : ℂ) : pt w.re w.im = w := Complex.re_add_im w

theorem pt_cont : Continuous fun p : ℝ × ℝ => pt p.1 p.2 := by unfold pt; fun_prop

theorem pt_deriv_y (x y : ℝ) : HasDerivAt (fun y : ℝ => pt x y) Complex.I y := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
  simpa [pt] using h

theorem pt_deriv_x (x y : ℝ) : HasDerivAt (fun x : ℝ => pt x y) 1 x := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  simpa [pt] using h

/-- Differentiation under the integral sign for an integrand that is supported in a fixed compact set. -/
theorem deriv_param {φ φ' : ℝ → ℝ → ℝ} {V K : Set ℝ} (hV : IsOpen V) (hK : IsCompact K)
    (h : ∀ x, ∀ y ∈ V, HasDerivAt (φ x) (φ' x y) y) (hc : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (univ ×ˢ V))
    (hc' : ContinuousOn (fun p : ℝ × ℝ => φ' p.1 p.2) (univ ×ˢ V)) (h0 : ∀ x, x ∉ K → ∀ y, φ x y = 0 ∧ φ' x y = 0)
    {y : ℝ} (hy : y ∈ V) : HasDerivAt (fun y => ∫ x, φ x y) (∫ x, φ' x y) y := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hV y hy
  have hs : Metric.closedBall y (δ / 2) ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have slice : ∀ {ψ : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) (univ ×ˢ V) → ∀ {u}, u ∈ V →
      Continuous fun x => ψ x u := fun {ψ} hψ {u} hu => by
    rw [← continuousOn_univ]
    exact hψ.comp (f := fun x : ℝ => (x, u)) (by fun_prop) fun x _ => ⟨mem_univ _, hu⟩
  have csupp : ∀ {ψ : ℝ → ℝ}, (∀ x, x ∉ K → ψ x = 0) → HasCompactSupport ψ := fun hψ => HasCompactSupport.intro hK hψ
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall y (δ / 2))).exists_bound_of_continuousOn
    (hc'.mono (prod_mono (subset_univ K) hs))
  have hδ2 : 0 < δ / 2 := by linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y x => φ x y) (F' := fun y x => φ' x y) (μ := volume)
    (bound := K.indicator fun _ => C) (Metric.closedBall_mem_nhds y hδ2) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hV.mem_nhds hy] with u hu using (slice hc hu).aestronglyMeasurable
  · exact (slice hc hy).integrable_of_hasCompactSupport (csupp fun x hx => (h0 x hx y).1)
  · exact (slice hc' hy).aestronglyMeasurable
  · refine ae_of_all _ fun x u hu => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact hC (x, u) ⟨hx, hu⟩
    · rw [indicator_of_notMem hx, (h0 x hx u).2, norm_zero]
  · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  · exact ae_of_all _ fun x u hu => h x u (hs hu)

section Harmonic
variable {f : ℂ → ℝ} {U : Set ℂ}

/-- The derivative of f in the direction v. -/
def dir (f : ℂ → ℝ) (v w : ℂ) : ℝ := fderiv ℝ f w v

theorem dir_analytic (hf : AnalyticOnNhd ℝ f U) (v : ℂ) : AnalyticOnNhd ℝ (dir f v) U :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp_analyticOnNhd hf.fderiv

theorem dir_y (hf : AnalyticOnNhd ℝ f U) {x y : ℝ} (h : pt x y ∈ U) :
    HasDerivAt (fun y => f (pt x y)) (dir f Complex.I (pt x y)) y :=
  (hf _ h).differentiableAt.hasFDerivAt.comp_hasDerivAt y (pt_deriv_y x y)

theorem dir_x (hf : AnalyticOnNhd ℝ f U) {x y : ℝ} (h : pt x y ∈ U) :
    HasDerivAt (fun x => f (pt x y)) (dir f 1 (pt x y)) x :=
  (hf _ h).differentiableAt.hasFDerivAt.comp_hasDerivAt x (pt_deriv_x x y)

theorem harm_analytic (hf : HarmonicOnNhd f U) : AnalyticOnNhd ℝ f U := fun w hw => _root_.HarmonicAt.analyticAt (hf w hw)

/-- Laplace's equation f_xx + f_yy = 0. -/
theorem laplace_eq (hf : HarmonicOnNhd f U) {w : ℂ} (h : w ∈ U) :
    dir (dir f 1) 1 w + dir (dir f Complex.I) Complex.I w = 0 := by
  have h1 := (hf w h).2.self_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at h1
  have hd : DifferentiableAt ℝ (fderiv ℝ f) w := (harm_analytic hf w h).fderiv.differentiableAt
  have e : ∀ v : ℂ, dir (dir f v) v w = iteratedFDeriv ℝ 2 f w ![v, v] := fun v => by
    rw [iteratedFDeriv_two_apply]
    show fderiv ℝ (fun u => fderiv ℝ f u v) w v = _
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [e, e]
  exact h1

variable {V : Set ℝ} (hV : IsOpen V) (hVU : ∀ x, ∀ y ∈ V, pt x y ∈ U)
include hV hVU

/-- F(y) = ∫ f(x+iy)a(x)dx has the derivative ∫ ∂_yf(x+iy)a(x)dx where f is harmonic. -/
theorem smear_deriv (hf : AnalyticOnNhd ℝ f U) {a : ℝ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) {y : ℝ} (hy : y ∈ V) :
    HasDerivAt (fun y => ∫ x, f (pt x y) * a x) (∫ x, dir f Complex.I (pt x y) * a x) y := by
  have hc : ∀ {g : ℂ → ℝ}, ContinuousOn g U → ContinuousOn (fun p : ℝ × ℝ => g (pt p.1 p.2) * a p.1) (univ ×ˢ V) :=
    fun hg => (hg.comp (f := fun p : ℝ × ℝ => pt p.1 p.2) pt_cont.continuousOn fun p (hp : p ∈ univ ×ˢ V) =>
      hVU p.1 p.2 hp.2).mul (ha.comp continuous_fst).continuousOn
  exact deriv_param (φ := fun x y => f (pt x y) * a x) (φ' := fun x y => dir f Complex.I (pt x y) * a x) hV hac.isCompact
    (fun x y hy => (dir_y hf (hVU x y hy)).mul_const (a x)) (hc hf.continuousOn) (hc (dir_analytic hf _).continuousOn)
    (fun x hx y => by simp [image_eq_zero_of_notMem_tsupport hx]) hy

/-- The derivative of ∫ ∂_yf(x+iy)a(x)dx is -∫ f(x+iy)a''(x)dx, by Laplace's equation and two integrations by parts. -/
theorem smear_deriv₂ (hf : HarmonicOnNhd f U) {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hac : HasCompactSupport a) {y : ℝ} (hy : y ∈ V) :
    HasDerivAt (fun y => ∫ x, dir f Complex.I (pt x y) * a x) (-∫ x, f (pt x y) * deriv (deriv a) x) y := by
  have hA := harm_analytic hf
  have ha1 : ContDiff ℝ 1 (deriv a) := ((contDiff_succ_iff_deriv (n := 1)).1 ha).2.2
  have ha2 : Continuous (deriv (deriv a)) := ha1.continuous_deriv le_rfl
  have hslice : ∀ {g : ℂ → ℝ}, AnalyticOnNhd ℝ g U → Continuous fun x => g (pt x y) := fun hg => by
    rw [← continuousOn_univ]
    exact hg.continuousOn.comp (pt_cont.comp (by fun_prop : Continuous fun x : ℝ => (x, y))).continuousOn fun x _ => hVU x y hy
  have p1 := Lim.Grad.parts_line (u := fun x => f (pt x y)) (fun x => dir_x hA (hVU x y hy)) (hslice (dir_analytic hA 1))
    (fun x => (ha1.differentiable one_ne_zero x).hasDerivAt) ha2 hac.deriv
  have p2 := Lim.Grad.parts_line (u := fun x => dir f 1 (pt x y)) (fun x => dir_x (dir_analytic hA 1) (hVU x y hy))
    (hslice (dir_analytic (dir_analytic hA 1) 1)) (fun x => (ha.differentiable two_ne_zero x).hasDerivAt) ha1.continuous hac
  have h := smear_deriv hV hVU (dir_analytic hA Complex.I) ha.continuous hac hy
  refine h.congr_deriv ?_
  rw [p1, p2, neg_neg, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have := laplace_eq hf (hVU x y hy)
  show dir (dir f Complex.I) Complex.I (pt x y) * a x = -(dir (dir f 1) 1 (pt x y) * a x)
  rw [eq_neg_of_add_eq_zero_right this, neg_mul]

end Harmonic

section Green
variable {f : ℂ → ℝ} {r : ℝ}

/-- The smeared function is continuous in the height. -/
theorem smear_cont (hc : ContinuousOn f {w | |w.im| < r}) {a : ℝ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) :
    ContinuousOn (fun y => ∫ x, f (pt x y) * a x) (Ioo (-r) r) := by
  have hmem : ∀ x, ∀ y ∈ Ioo (-r) r, pt x y ∈ {w : ℂ | |w.im| < r} := fun x y hy => by
    show |(pt x y).im| < r
    rw [pt_im]; exact abs_lt.2 hy
  refine continuousOn_integral_of_compact_support (k := tsupport a) hac.isCompact ?_
    fun y x _ hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  exact (hc.comp (f := fun p : ℝ × ℝ => pt p.2 p.1) (pt_cont.comp continuous_swap).continuousOn
    fun p (hp : p ∈ Ioo (-r) r ×ˢ univ) => hmem p.2 p.1 hp.1).mul (ha.comp continuous_snd).continuousOn

/-- The limits of ∫ ∂_yf(x+iy)a(x)dx on the two sides of the real line. -/
theorem smear_lim (hh : HarmonicOnNhd f {w | |w.im| < r ∧ w.im ≠ 0})
    (hb : ∀ R ρ : ℝ, ρ < r → ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ R → |w.im| ≤ ρ → w.im ≠ 0 → |dir f Complex.I w| ≤ C) {a : ℝ → ℝ}
    (ha : Continuous a) (hac : HasCompactSupport a) {ρ : ℝ} (hρr : ρ < r) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl : ∀ᶠ y in l, |y| ≤ ρ ∧ y ≠ 0) {L : ℝ → ℝ} (hL : ∀ x, Tendsto (fun y => dir f Complex.I (pt x y)) l (𝓝 (L x))) :
    Tendsto (fun y => ∫ x, dir f Complex.I (pt x y) * a x) l (𝓝 (∫ x, L x * a x)) := by
  obtain ⟨R, hR⟩ := hac.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨C, hC⟩ := hb R ρ hρr
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C * |a x|) ?_ ?_ ?_ ?_
  · filter_upwards [hl] with y hy
    have hc : ContinuousOn (fun x => dir f Complex.I (pt x y)) univ :=
      (dir_analytic (harm_analytic hh) Complex.I).continuousOn.comp
        (pt_cont.comp (by fun_prop : Continuous fun x : ℝ => (x, y))).continuousOn
        fun x _ => ⟨by rw [pt_im]; exact hy.1.trans_lt hρr, by rw [pt_im]; exact hy.2⟩
    exact ((continuousOn_univ.1 hc).mul ha).aestronglyMeasurable
  · filter_upwards [hl] with y hy
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : x ∈ tsupport a
    · refine mul_le_mul_of_nonneg_right (hC _ ?_ ?_ ?_) (abs_nonneg _)
      · rw [pt_re]; simpa using hR hx
      · rw [pt_im]; exact hy.1
      · rw [pt_im]; exact hy.2
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · exact ((ha.abs).integrable_of_hasCompactSupport hac.abs).const_mul C
  · exact ae_of_all _ fun x => (hL x).mul_const _

/-- A function that is continuous for |y| < r and vanishes for |y| > ρ, ρ < r, is continuous. -/
theorem cont_ext {Y : Type*} [TopologicalSpace Y] {h : Y → ℝ} {ht : Y → ℝ} (hh : Continuous ht) {ρ : ℝ} (hρr : ρ < r)
    (hc : ContinuousOn h {q | |ht q| < r}) (h0 : ∀ q, ρ < |ht q| → h q = 0) : Continuous h := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases lt_or_ge (|ht q|) r with hq | hq
  · exact hc.continuousAt ((isOpen_lt hh.abs continuous_const).mem_nhds hq)
  · have he : (fun _ => (0:ℝ)) =ᶠ[𝓝 q] h := by
      filter_upwards [(isOpen_lt continuous_const hh.abs).mem_nhds (hρr.trans_le hq)] with p hp using (h0 p hp).symm
    exact continuousAt_const.congr he

/-- **Green's identity** across the real line, for the test function a(x)η(y). -/
theorem green (hc : ContinuousOn f {w | |w.im| < r}) (hh : HarmonicOnNhd f {w | |w.im| < r ∧ w.im ≠ 0})
    (hb : ∀ R ρ : ℝ, ρ < r → ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ R → |w.im| ≤ ρ → w.im ≠ 0 → |dir f Complex.I w| ≤ C) {P M : ℝ → ℝ}
    (hP : ∀ x, Tendsto (fun y => dir f Complex.I (pt x y)) (𝓝[>] 0) (𝓝 (P x)))
    (hM : ∀ x, Tendsto (fun y => dir f Complex.I (pt x y)) (𝓝[<] 0) (𝓝 (M x))) {a η : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (hac : HasCompactSupport a) (hη : ContDiff ℝ 2 η) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hs : ∀ y, ρ < |y| → η y = 0) :
    ∫ q : ℝ × ℝ, f (pt q.1 q.2) * (deriv (deriv a) q.1 * η q.2 + a q.1 * deriv (deriv η) q.2) =
      η 0 * ((∫ x, P x * a x) - ∫ x, M x * a x) := by
  have hr : 0 < r := hρ.trans hρr
  have ha1 : ContDiff ℝ 1 (deriv a) := ((contDiff_succ_iff_deriv (n := 1)).1 ha).2.2
  have hη1 : ContDiff ℝ 1 (deriv η) := ((contDiff_succ_iff_deriv (n := 1)).1 hη).2.2
  have ca2 : Continuous (deriv (deriv a)) := ha1.continuous_deriv le_rfl
  have cη2 : Continuous (deriv (deriv η)) := hη1.continuous_deriv le_rfl
  have hac2 : HasCompactSupport (deriv (deriv a)) := hac.deriv.deriv
  have hfar : IsOpen {y : ℝ | ρ < |y|} := isOpen_lt continuous_const continuous_abs
  have zd : ∀ {g : ℝ → ℝ}, (∀ y, ρ < |y| → g y = 0) → ∀ y, ρ < |y| → deriv g y = 0 := fun {g} hg y hy => by
    have : g =ᶠ[𝓝 y] fun _ => 0 := by filter_upwards [hfar.mem_nhds hy] with u hu using hg u hu
    rw [this.deriv_eq, deriv_const]
  have hs1 := zd hs
  have hs2 := zd hs1
  set F : ℝ → ℝ := fun y => ∫ x, f (pt x y) * a x with hF
  set G : ℝ → ℝ := fun y => ∫ x, f (pt x y) * deriv (deriv a) x with hG
  set D : ℝ → ℝ := fun y => ∫ x, dir f Complex.I (pt x y) * a x with hD
  have cF : ContinuousOn F (Ioo (-r) r) := smear_cont hc ha.continuous hac
  have cG : ContinuousOn G (Ioo (-r) r) := smear_cont hc ca2 hac2
  have hset : {y : ℝ | |y| < r} = Ioo (-r) r := by ext y; exact (abs_lt (a := y) (b := r))
  set k : ℝ → ℝ := fun y => η y * G y + deriv (deriv η) y * F y with hk
  have k0 : ∀ y, ρ < |y| → k y = 0 := fun y hy => by simp only [hk]; rw [hs y hy, hs2 y hy]; ring
  have ck : Continuous k := cont_ext continuous_id hρr
    (by show ContinuousOn k {y : ℝ | |y| < r}
        rw [hset]; exact (hη.continuous.continuousOn.mul cG).add (cη2.continuousOn.mul cF)) k0
  set φ : ℝ → ℝ := fun y => η y * D y - deriv η y * F y with hφ
  -- the derivative of φ off the real line
  have dφ : ∀ y, |y| < r → y ≠ 0 → HasDerivAt φ (-k y) y := fun y hy hy0 => by
    have hV : IsOpen {y : ℝ | |y| < r ∧ y ≠ 0} := (isOpen_lt continuous_abs continuous_const).inter isOpen_ne
    have hVU : ∀ x, ∀ y ∈ {y : ℝ | |y| < r ∧ y ≠ 0}, pt x y ∈ {w : ℂ | |w.im| < r ∧ w.im ≠ 0} := fun x y h => by
      show |(pt x y).im| < r ∧ (pt x y).im ≠ 0
      rw [pt_im]; exact h
    have d1 := smear_deriv hV hVU (harm_analytic hh) ha.continuous hac ⟨hy, hy0⟩
    have d2 := smear_deriv₂ hV hVU hh ha hac ⟨hy, hy0⟩
    have e1 : HasDerivAt η (deriv η y) y := (hη.differentiable two_ne_zero y).hasDerivAt
    have e2 : HasDerivAt (deriv η) (deriv (deriv η) y) y := (hη1.differentiable one_ne_zero y).hasDerivAt
    refine ((e1.mul d2).sub (e2.mul d1)).congr_deriv ?_
    simp only [hk, hF, hG]; ring
  have side : ∀ {c d A B : ℝ}, c < d → (∀ y ∈ Ioo c d, |y| < r ∧ y ≠ 0) → Tendsto φ (𝓝[>] c) (𝓝 A) →
      Tendsto φ (𝓝[<] d) (𝓝 B) → ∫ y in c..d, k y = A - B := fun {c d A B} hcd h h1 h2 => by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hcd (fun y hy => dφ y (h y hy).1 (h y hy).2)
      (ck.neg.intervalIntegrable _ _) h1 h2
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hr' : -r < 0 := by linarith
  have cF0 : Tendsto F (𝓝 0) (𝓝 (F 0)) := (cF.continuousAt (Ioo_mem_nhds hr' hr)).tendsto
  have near : ∀ {l : Filter ℝ} [l.IsCountablyGenerated], l ≤ 𝓝 0 → (∀ᶠ y in l, y ≠ 0) → ∀ {L : ℝ → ℝ},
      (∀ x, Tendsto (fun y => dir f Complex.I (pt x y)) l (𝓝 (L x))) →
      Tendsto φ l (𝓝 (η 0 * (∫ x, L x * a x) - deriv η 0 * F 0)) := fun {l} _ hl hl0 L hL => by
    have hl1 : ∀ᶠ y in l, |y| ≤ ρ ∧ y ≠ 0 := by
      have h1 : ∀ᶠ y : ℝ in 𝓝 0, |y| < ρ := (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hρ)
      filter_upwards [hl h1, hl0] with y h2 h3 using ⟨h2.le, h3⟩
    exact (((hη.continuous.tendsto 0).mono_left hl).mul (smear_lim hh hb ha.continuous hac hρr hl1 hL)).sub
      (((hη1.continuous.tendsto 0).mono_left hl).mul (cF0.mono_left hl))
  have away : ∀ {l : Filter ℝ}, (∀ᶠ y in l, ρ < |y|) → Tendsto φ l (𝓝 0) := fun {l} hl => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with y hy
    simp only [hφ]; rw [hs y hy, hs1 y hy]; ring
  have i1 := side hr (fun y hy => ⟨by rw [abs_of_pos hy.1]; exact hy.2, hy.1.ne'⟩)
    (near nhdsWithin_le_nhds (by filter_upwards [self_mem_nhdsWithin] with y hy using (mem_Ioi.1 hy).ne') hP)
    (away (by filter_upwards [Ioo_mem_nhdsLT hρr] with y hy using hy.1.trans_le (le_abs_self y)))
  have i2 := side hr' (fun y hy => ⟨by rw [abs_of_neg hy.2]; linarith [hy.1], hy.2.ne⟩)
    (away (by filter_upwards [Ioo_mem_nhdsGT (neg_lt_neg hρr)] with y hy
              rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]))
    (near nhdsWithin_le_nhds (by filter_upwards [self_mem_nhdsWithin] with y hy using (mem_Iio.1 hy).ne) hM)
  have i3 : ∫ y, k y = (∫ y in (-r)..0, k y) + ∫ y in (0:ℝ)..r, k y := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ck.intervalIntegrable _ _) (ck.intervalIntegrable _ _),
      intervalIntegral.integral_eq_integral_of_support_subset]
    intro y hy
    by_contra h
    refine hy (k0 y (hρr.trans_le ?_))
    rw [mem_Ioc, not_and_or, not_lt, not_le] at h
    rcases h with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · exact h.le.trans (le_abs_self y)
  -- Fubini
  set Q : ℝ × ℝ → ℝ := fun q => f (pt q.1 q.2) * (deriv (deriv a) q.1 * η q.2 + a q.1 * deriv (deriv η) q.2) with hQ
  have cQ : Continuous Q := by
    refine cont_ext (ht := Prod.snd) continuous_snd hρr ?_ fun q hq => by simp only [hQ]; rw [hs _ hq, hs2 _ hq]; ring
    refine ContinuousOn.mul (hc.comp pt_cont.continuousOn fun q (hq : |q.2| < r) => ?_) (Continuous.continuousOn ?_)
    · show |(pt q.1 q.2).im| < r
      rw [pt_im]; exact hq
    · exact ((ca2.comp continuous_fst).mul (hη.continuous.comp continuous_snd)).add
        ((ha.continuous.comp continuous_fst).mul (cη2.comp continuous_snd))
  have sQ : HasCompactSupport Q := by
    refine HasCompactSupport.intro (hac.isCompact.prod (isCompact_Icc (a := -ρ) (b := ρ))) fun q hq => ?_
    simp only [hQ]
    by_cases h1 : q.1 ∈ tsupport a
    · have h2 : ρ < |q.2| := by
        by_contra h; exact hq ⟨h1, abs_le.1 (not_lt.1 h)⟩
      rw [hs _ h2, hs2 _ h2]; ring
    · have h2 : deriv (deriv a) q.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => h1
        ((tsupport_deriv_subset (f := deriv a)).trans tsupport_deriv_subset h)
      rw [h2, image_eq_zero_of_notMem_tsupport h1]; ring
  have i4 : ∫ q, Q q = ∫ y, k y := by
    have iQ : Integrable Q := cQ.integrable_of_hasCompactSupport sQ
    rw [Measure.volume_eq_prod] at iQ ⊢
    rw [integral_prod_symm _ iQ]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    rcases lt_or_ge ρ |y| with hy | hy
    · simp only [hQ]; rw [k0 y hy, hs y hy, hs2 y hy]; simp
    · have hsl : Continuous fun x => f (pt x y) := by
        rw [← continuousOn_univ]
        refine hc.comp (pt_cont.comp (by fun_prop : Continuous fun x : ℝ => (x, y))).continuousOn fun x _ => ?_
        show |(pt x y).im| < r
        rw [pt_im]; exact hy.trans_lt hρr
      have j1 : Integrable fun x => f (pt x y) * deriv (deriv a) x :=
        (hsl.mul ca2).integrable_of_hasCompactSupport hac2.mul_left
      have j2 : Integrable fun x => f (pt x y) * a x := (hsl.mul ha.continuous).integrable_of_hasCompactSupport hac.mul_left
      simp only [hQ, hk, hF, hG]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (j1.const_mul _) (j2.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only; ring
  rw [i4, i3, i1, i2]; ring

end Green

#print axioms green

end XXZ.AnnalsGibbs.TBA.Original
