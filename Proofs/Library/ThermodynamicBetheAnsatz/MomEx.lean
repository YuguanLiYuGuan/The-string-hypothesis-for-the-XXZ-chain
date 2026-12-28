import AnnalsGibbs.ClaudeTBACauchyAx
import AnnalsGibbs.ClaudeTBAHarm
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
The functions I_D of (3.16) and the second identities of (4.14) and (4.28).  For Δ ≥ 1 let K_y be the integral over 0 ≤ y' ≤ y
of the kernel κ_{y'} of C_{y'}/C.  For every solution of (4.2)-(4.4) the family

  I_1 = 0,  I_{n+1}(x,y) = π (K_y * (a_n - H_n))(x),  n ≥ 1,

is harmonic in the strip |y| < t, vanishes at y = 0 and has there the normal derivative π X_{n+1}(x).  These are the data (3.16),
and they determine the family for |y| < t.  Hence ∂_y I_{n+1} = π C_y X_{n+1} for the functions with the data (3.16), and the
values at the edges |y| = t are π (a_n - H_n).  For Δ < 1 the same is stated for the rows of the table and (4.28).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Smooth
open InnerProductSpace

/-! ### Existence for harmonic Cauchy data -/

/-- Let X be holomorphic in the strip |Im w| < t and real on the real axis.  There is a harmonic function in the strip that
vanishes on the axis and has the normal derivative π X there. -/
theorem exists_cauchy {t : ℝ} (ht : 0 < t) {X : ℂ → ℂ} (hX : ∀ w ∈ strip t, DifferentiableAt ℂ X w) {r : ℝ → ℝ}
    (hr : ∀ x : ℝ, X x = r x) : ∃ J : ℂ → ℝ, HarmonicOnNhd J (strip t) ∧ (∀ x : ℝ, J x = 0) ∧
      ∀ x : ℝ, HasDerivAt (fun y : ℝ => J (x + y * Complex.I)) (π * r x) 0 := by
  obtain ⟨P, hP⟩ := (strip_convex t).exists_forall_hasDerivWithinAt (𝕜 := ℂ) (f := X)
    (fun w hw => (hX w hw).differentiableWithinAt)
  have hP' : ∀ w ∈ strip t, HasDerivAt P (X w) w := fun w hw =>
    (hP w hw).hasDerivAt ((strip_open t).mem_nhds hw)
  have him : ∀ x : ℝ, (P x).im = (P 0).im := by
    intro x
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (P x).im) 0 x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => P (x:ℂ)) (X x) x := (hP' x (real_mem ht x)).comp_ofReal
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1
      have h3 : Complex.imCLM (X x) = 0 := by rw [hr]; simp
      rw [h3] at h2
      exact h2
    have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
    simpa using h
  refine ⟨fun w => ((π:ℂ) * (P w - P 0)).im, fun w hw => ?_, fun x => ?_, fun x => ?_⟩
  · refine AnalyticAt.harmonicAt_im ?_
    have hd : DifferentiableOn ℂ (fun w => (π:ℂ) * (P w - P 0)) (strip t) := fun w hw =>
      (((hP' w hw).differentiableAt.sub_const _).const_mul _).differentiableWithinAt
    exact hd.analyticAt ((strip_open t).mem_nhds hw)
  · simp [him x]
  · have h1 : HasDerivAt (fun y : ℝ => (x : ℂ) + y * Complex.I) Complex.I 0 := hasDerivAt_vert x 0
    have h2 : HasDerivAt P (X x) ((x : ℂ) + ((0:ℝ):ℂ) * Complex.I) := by simpa using hP' x (real_mem ht x)
    have h3 := ((h2.comp_of_eq (0:ℝ) h1 rfl).sub_const (P 0)).const_mul (π:ℂ)
    have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h3
    refine h4.congr_deriv ?_
    rw [hr]
    simp

/-- A function that vanishes at y = 0 and has the vertical derivative π (κ_y * f)(x) for |y| < t, with κ_y the kernel of
C_y/C and f bounded, is harmonic in the strip. -/
theorem harmonic_of_deriv {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) {J : ℝ → ℝ → ℝ} (h0 : ∀ x, J x 0 = 0)
    (hd : ∀ x {y : ℝ}, |y| < t → HasDerivAt (J x) (π * cv (kL t y) f x) y) :
    HarmonicOnNhd (fun w : ℂ => J w.re w.im) (strip t) := by
  obtain ⟨F, f1, f2, f3⟩ := exists_cauchy ht (X := ext t f) (r := fun x => 2 * cv (sLine t) f x)
    (fun w hw => ext_diff ht hf hw) (ext_real ht f)
  have key : ∀ (x : ℝ) {y : ℝ}, |y| < t → J x y = F (x + y * Complex.I) := by
    intro x y hy
    have h1 : ∀ v ∈ Ioo (-t) t, HasDerivAt (fun v : ℝ => J x v - F (x + v * Complex.I)) 0 v := fun v hv =>
      ((hd x (abs_lt.2 hv)).sub (cauchy_data ht hf f1 f2 f3 x (abs_lt.2 hv))).congr_deriv (sub_self _)
    have h2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun v hv => (h1 v hv).differentiableAt.differentiableWithinAt) (fun v hv => (h1 v hv).deriv)
      (abs_lt.1 hy : y ∈ Ioo (-t) t) (⟨by linarith, ht⟩ : (0:ℝ) ∈ Ioo (-t) t)
    beta_reduce at h2
    rw [h0, Complex.ofReal_zero, zero_mul, add_zero, f2, sub_zero] at h2
    exact sub_eq_zero.1 h2
  intro w hw
  refine (harmonicAt_congr_nhds ?_).2 (f1 w hw)
  filter_upwards [(strip_open t).mem_nhds hw] with v hv
  rw [key v.re (y := v.im) hv, Complex.re_add_im]

theorem kL_abs (t y : ℝ) : kL t (-y) = kL t y := by unfold kL; rw [abs_neg]

/-- The limit of (C_y/C) f at both edges, at a point of continuity of f. -/
theorem edge_limits {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) {x : ℝ} (hx : ContinuousAt f x) :
    Tendsto (fun y => cv (kL t y) f x) (𝓝[<] t) (𝓝 (f x)) ∧ Tendsto (fun y => cv (kL t y) f x) (𝓝[>] (-t)) (𝓝 (f x)) := by
  have h1 := edge_limit ht hf hx
  refine ⟨h1, ?_⟩
  have h2 : Tendsto (fun y : ℝ => -y) (𝓝[>] (-t)) (𝓝[<] t) := by
    have h3 := tendsto_neg_nhdsGT (a := -t)
    rwa [neg_neg] at h3
  refine (h1.comp h2).congr fun y => ?_
  change cv (kL t (-y)) f x = _
  rw [kL_abs]

/-- Let J have the vertical derivative π (κ_y * f)(x) for |y| < t with f bounded and continuous, and let X = 2 s * f be continued
to the strip.  Then ∂_y J(x,y) = π (X(x+iy) + X(x-iy))/2 for |y| < t, and it tends to π f(x) at both edges. -/
theorem mean_of_deriv {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) (hc : Continuous f) {J : ℝ → ℝ} {x : ℝ}
    (hd : ∀ {y : ℝ}, |y| < t → HasDerivAt J (π * cv (kL t y) f x) y) :
    (∀ y : ℝ, |y| < t →
      (ext t f (x + y * Complex.I) + ext t f (x - y * Complex.I)) / 2 = (cv (kL t y) f x : ℂ) ∧
      HasDerivAt J (π * ((ext t f (x + y * Complex.I) + ext t f (x - y * Complex.I)) / 2).re) y) ∧
    Tendsto (deriv J) (𝓝[<] t) (𝓝 (π * f x)) ∧ Tendsto (deriv J) (𝓝[>] (-t)) (𝓝 (π * f x)) := by
  have hm : ∀ {y : ℝ}, |y| < t →
      (ext t f (x + y * Complex.I) + ext t f (x - y * Complex.I)) / 2 = (cv (kL t y) f x : ℂ) := fun {y} hy => by
    rw [ext_pair ht hf hy]; ring
  have h1 := edge_limits ht hf (x := x) hc.continuousAt
  refine ⟨fun y hy => ⟨hm hy, ?_⟩, (h1.1.const_mul π).congr' ?_, (h1.2.const_mul π).congr' ?_⟩
  · rw [hm hy, Complex.ofReal_re]; exact hd hy
  · filter_upwards [Ioo_mem_nhdsLT (show -t < t by linarith)] with y hy
    exact (hd (abs_lt.2 hy)).deriv.symm
  · filter_upwards [Ioo_mem_nhdsGT (show -t < t by linarith)] with y hy
    exact (hd (abs_lt.2 hy)).deriv.symm

end XXZ.AnnalsGibbs.TBA.Smooth

namespace XXZ.AnnalsGibbs.TBA.Axis
open Smooth InnerProductSpace

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ)

/-- I_1 = 0 and I_{n+1}(x,y) = π (K_y * (a_n - H_n))(x) for n ≥ 1, where K_y is the integral of the kernels of C_{y'}/C over
0 ≤ y' ≤ y. -/
def Heights.IM (H : ℕ → X → ℝ) : ℕ → X → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | n+2, x, y => π * conv μ (h.Ki y) (fun u => M.a (n+1) u - H (n+1) u) x

/-- The family IM satisfies ∂_y I_{n+1} = π (C_y/C)(a_n - H_n). -/
theorem Heights.IM_momentum {H : ℕ → X → ℝ} (hH : ∀ n, BM (H (n+1))) : h.Momentum H (h.IM H) where
  one _ _ := rfl
  zero n x := by
    change π * conv μ (h.Ki 0) (fun u => M.a (n+1) u - H (n+1) u) x = 0
    rw [show h.Ki 0 = fun _ => 0 from funext h.Ki_zero, conv_zero_left, mul_zero]
  deriv n x _ hy := (h.hasDerivAt_conv ((Heights.row_reg M n).bm.sub (hH n)) hy x).const_mul π

/-- The second identity of (4.14) determines the family for |y| < t. -/
theorem Heights.Momentum.unique {H : ℕ → X → ℝ} (hH : ∀ n, BM (H (n+1))) {I J : ℕ → X → ℝ → ℝ} (hI : h.Momentum H I)
    (hJ : h.Momentum H J) (n : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) : I (n+1) x y = J (n+1) x y := by
  rcases n with _ | n
  · rw [hI.one, hJ.one]
  · rw [Heights.Momentum.eq h hH hI n x hy, Heights.Momentum.eq h hH hJ n x hy]

end General

/-! ### The line -/

/-- The data (3.16) at Δ = 1: I_1 = 0, and I_D(x,y), D ≥ 2, is harmonic for |y| < 1, zero for y = 0 and has the normal
derivative π X_D(x) there. -/
structure DataLine (X : ℕ → ℝ → ℝ) (I : ℕ → ℝ → ℝ → ℝ) : Prop where
  one : ∀ x y, I 1 x y = 0
  harm : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) w.re w.im) {w | |w.im| < 1}
  zero : ∀ n x, I (n+2) x 0 = 0
  normal : ∀ n x, HasDerivAt (I (n+2) x) (π * X (n+2) x) 0

theorem line_conv {F : ℝ → ℝ} (y x : ℝ) : conv volume (kL 1 y) F x = cv (kL 1 y) F x := conv_swap _ _ _

/-- For X_{n+1} = 2 s * (a_n - H_n) the data (3.16) are equivalent to ∂_y I_{n+1} = π (C_y/C)(a_n - H_n), |y| < 1, with
I_1 = 0 and I_{n+1}(x,0) = 0. -/
theorem dataLine_iff {H : ℕ → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) {I : ℕ → ℝ → ℝ → ℝ} :
    DataLine (lineModel.XAx H) I ↔ lineHeights.Momentum H I := by
  refine ⟨fun h => momentum_line hH h.one h.harm h.zero h.normal, fun h => ⟨h.one, fun n => ?_, h.zero, fun n x => ?_⟩⟩
  · refine harmonic_of_deriv one_pos ((lineModel.a_bm n).sub (hH n)) (h.zero n) fun x y hy => ?_
    have h1 := h.deriv n x hy
    rw [show lineHeights.κ y = kL 1 y from rfl, line_conv] at h1
    exact h1
  · have h1 := h.deriv n x (y := 0) (by rw [abs_zero]; exact one_pos)
    rw [show lineHeights.κ 0 = kL 1 0 from rfl, line_conv] at h1
    rw [line_XAx (hH n)]
    refine h1.congr_deriv ?_
    have h2 := ext_re one_pos ((lineModel.a_bm n).sub (hH n)) (y := 0) (by rw [abs_zero]; exact one_pos) x
    rw [Complex.ofReal_zero, zero_mul, add_zero, ext_real one_pos, Complex.ofReal_re] at h2
    exact congrArg (π * ·) h2.symm

section Isotropic
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ}

/-- **(3.16) and the second identity of (4.14) at Δ = 1.**  Let l, T solve (4.2)-(4.4) at b, z.  The family I_1 = 0,
I_{n+1}(x,y) = π (K_y * (a_n - H_n))(x) has the data (3.16), and every family with these data is equal to it for |y| < 1.  It
satisfies ∂_y I_{n+1}(x,y) = π C_y X_{n+1}(x) for |y| < 1.  Here C_y X_{n+1}(x) is the mean of the values at x ± iy of the
holomorphic continuation of X_{n+1}, and it is equal to (C_y/C)(a_n - H_n)(x).  The derivative tends to π (a_n(x) - H_n(x)) as
y → 1 and as y → -1. -/
theorem second_identity_isotropic
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) :
    DataLine (lineModel.XAx (holes l T)) (lineHeights.IM (holes l T)) ∧
    (∀ J, DataLine (lineModel.XAx (holes l T)) J →
      ∀ n x y, |y| < 1 → J (n+1) x y = lineHeights.IM (holes l T) (n+1) x y) ∧
    ∀ n, (∃ X : ℂ → ℂ, (∀ w, |w.im| < 1 → DifferentiableAt ℂ X w) ∧
        (∀ x : ℝ, X x = lineModel.XAx (holes l T) (n+2) x) ∧
        ∀ x y : ℝ, |y| < 1 → (X (x + y * Complex.I) + X (x - y * Complex.I)) / 2 =
            (conv volume (kL 1 y) (fun u => lineModel.a (n+1) u - holes l T (n+1) u) x : ℝ) ∧
          HasDerivAt (lineHeights.IM (holes l T) (n+2) x)
            (π * ((X (x + y * Complex.I) + X (x - y * Complex.I)) / 2).re) y) ∧
      ∀ x, Tendsto (deriv (lineHeights.IM (holes l T) (n+2) x)) (𝓝[<] 1)
          (𝓝 (π * (lineModel.a (n+1) x - holes l T (n+1) x))) ∧
        Tendsto (deriv (lineHeights.IM (holes l T) (n+2) x)) (𝓝[>] (-1))
          (𝓝 (π * (lineModel.a (n+1) x - holes l T (n+1) x))) := by
  have hH : ∀ n, BM (holes l T (n+1)) := fun n => (line_holes hl hT n).2
  have hM := lineHeights.IM_momentum hH
  refine ⟨(dataLine_iff hH).2 hM, fun J hJ n x y hy =>
    Heights.Momentum.unique lineHeights hH ((dataLine_iff hH).1 hJ) hM n x hy, fun n => ?_⟩
  have hF : BM (fun u => lineModel.a (n+1) u - holes l T (n+1) u) := (lineModel.a_bm n).sub (hH n)
  have hc : Continuous (fun u => lineModel.a (n+1) u - holes l T (n+1) u) := (lineModel.a_cont n).sub (line_holes hl hT n).1
  have hd : ∀ x {y : ℝ}, |y| < 1 → HasDerivAt (lineHeights.IM (holes l T) (n+2) x)
      (π * cv (kL 1 y) (fun u => lineModel.a (n+1) u - holes l T (n+1) u) x) y := fun x y hy => by
    have h1 := hM.deriv n x hy
    rwa [show lineHeights.κ y = kL 1 y from rfl, line_conv] at h1
  have key := fun x => mean_of_deriv one_pos hF hc (hd x)
  refine ⟨⟨ext 1 (fun u => lineModel.a (n+1) u - holes l T (n+1) u), fun w hw => ext_diff one_pos hF hw,
    fun x => by rw [ext_real one_pos, line_XAx (hH n)], fun x y hy => ?_⟩, fun x => (key x).2⟩
  rw [line_conv]
  exact (key x).1 y hy

end Isotropic

/-! ### The circle -/

/-- The data (3.16) for Δ > 1, with the circle read as the line of period 2π: I_1 = 0, and I_D(x,y), D ≥ 2, is harmonic for
|y| < t, zero for y = 0 and has the normal derivative π X_D(x) there. -/
structure DataCirc (t : ℝ) (X : ℕ → Circ → ℝ) (I : ℕ → Circ → ℝ → ℝ) : Prop where
  one : ∀ x y, I 1 x y = 0
  harm : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) (w.re : Circ) w.im) {w | |w.im| < t}
  zero : ∀ n x, I (n+2) x 0 = 0
  normal : ∀ n x, HasDerivAt (I (n+2) x) (π * X (n+2) x) 0

section Circle
variable {Δ : ℝ} (hΔ : 1 < Δ)

/-- For X_{n+1} = 2 s * (a_n - H_n) the data (3.16) are equivalent to ∂_y I_{n+1} = π (C_y/C)(a_n - H_n), |y| < t, with
I_1 = 0 and I_{n+1}(x,0) = 0. -/
theorem dataCirc_iff {H : ℕ → Circ → ℝ} (hH : ∀ n, Continuous (H (n+1))) {I : ℕ → Circ → ℝ → ℝ} :
    DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx H) I ↔ (circHeights Δ hΔ).Momentum H I := by
  have ht := Real.arcosh_pos hΔ
  refine ⟨fun h => momentum_circ hΔ hH h.one h.harm h.zero h.normal, fun h =>
    ⟨h.one, fun n => ?_, h.zero, fun n x => ?_⟩⟩
  · have hF := circF_cont hΔ (hH n)
    refine harmonic_of_deriv ht (lift_bm hF) (J := fun x y => I (n+2) (x : Circ) y) (fun x => h.zero n x) fun x y hy => ?_
    have h1 := h.deriv n (x : Circ) hy
    rw [← circ_kC ht hy hF]
    exact h1
  · obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hF := circF_cont hΔ (hH n)
    have h0 : |(0:ℝ)| < Real.arcosh Δ := by rwa [abs_zero]
    have h1 := h.deriv n (v : Circ) h0
    have h2 := ext_re ht (lift_bm hF) h0 v
    rw [Complex.ofReal_zero, zero_mul, add_zero, ext_real ht, Complex.ofReal_re, ← circ_kC ht h0 hF] at h2
    refine h1.congr_deriv ?_
    refine congrArg (π * ·) (Eq.trans ?_ (h2.symm.trans (circ_XAx hΔ (hH n) v).symm))
    rfl

variable {b z : ℝ} {l T : ℕ → Circ → ℝ}

/-- **(3.16) and the second identity of (4.14) for Δ > 1**, with t = arcosh Δ.  Let l, T solve (4.2)-(4.4) at b, z.  The family
I_1 = 0, I_{n+1}(x,y) = π (K_y * (a_n - H_n))(x) on the circle has the data (3.16), and every family with these data is equal to
it for |y| < t.  It satisfies ∂_y I_{n+1}(x,y) = π C_y X_{n+1}(x) for |y| < t.  Here C_y X_{n+1}(x) is the mean of the values at
x ± iy of the holomorphic continuation of X_{n+1}, and it is equal to (C_y/C)(a_n - H_n)(x).  The derivative tends to
π (a_n(x) - H_n(x)) as y → t and as y → -t. -/
theorem second_identity_easyAxis
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) :
    DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes l T)) ((circHeights Δ hΔ).IM (holes l T)) ∧
    (∀ J, DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes l T)) J →
      ∀ n x y, |y| < Real.arcosh Δ → J (n+1) x y = (circHeights Δ hΔ).IM (holes l T) (n+1) x y) ∧
    ∀ n, (∃ X : ℂ → ℂ, (∀ w, |w.im| < Real.arcosh Δ → DifferentiableAt ℂ X w) ∧
        (∀ x : ℝ, X x = (circleModel Δ hΔ).XAx (holes l T) (n+2) (x : Circ)) ∧
        ∀ x y : ℝ, |y| < Real.arcosh Δ → (X (x + y * Complex.I) + X (x - y * Complex.I)) / 2 =
            (conv volume (kC (Real.arcosh Δ) y) (fun u => (circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u) (x : Circ) : ℝ) ∧
          HasDerivAt ((circHeights Δ hΔ).IM (holes l T) (n+2) (x : Circ))
            (π * ((X (x + y * Complex.I) + X (x - y * Complex.I)) / 2).re) y) ∧
      ∀ x, Tendsto (deriv ((circHeights Δ hΔ).IM (holes l T) (n+2) x)) (𝓝[<] (Real.arcosh Δ))
          (𝓝 (π * ((circleModel Δ hΔ).a (n+1) x - holes l T (n+1) x))) ∧
        Tendsto (deriv ((circHeights Δ hΔ).IM (holes l T) (n+2) x)) (𝓝[>] (-Real.arcosh Δ))
          (𝓝 (π * ((circleModel Δ hΔ).a (n+1) x - holes l T (n+1) x))) := by
  have ht := Real.arcosh_pos hΔ
  have hH : ∀ n, Continuous (holes l T (n+1)) := circ_holes hΔ hl hT
  have hH' : ∀ n, BM (holes l T (n+1)) := fun n => (Reg.of_circ (hH n)).bm
  have hM := (circHeights Δ hΔ).IM_momentum hH'
  refine ⟨(dataCirc_iff hΔ hH).2 hM, fun J hJ n x y hy =>
    Heights.Momentum.unique (circHeights Δ hΔ) hH' ((dataCirc_iff hΔ hH).1 hJ) hM n x hy, fun n => ?_⟩
  have hF := circF_cont hΔ (hH n)
  have hc : Continuous (lift (circF hΔ (holes l T) n)) := hF.comp (AddCircle.continuous_mk' _)
  have hd : ∀ (x : ℝ) {y : ℝ}, |y| < Real.arcosh Δ → HasDerivAt ((circHeights Δ hΔ).IM (holes l T) (n+2) (x : Circ))
      (π * cv (kL (Real.arcosh Δ) y) (lift (circF hΔ (holes l T) n)) x) y := fun x y hy => by
    have h1 := hM.deriv n (x : Circ) hy
    rw [← circ_kC ht hy hF]
    exact h1
  have key := fun x => mean_of_deriv ht (lift_bm hF) hc (hd x)
  refine ⟨⟨ext (Real.arcosh Δ) (lift (circF hΔ (holes l T) n)), fun w hw => ext_diff ht (lift_bm hF) hw,
    fun x => by rw [ext_real ht, circ_XAx hΔ (hH n)], fun x y hy => ?_⟩, fun x => ?_⟩
  · have h1 := (key x).1 y hy
    rw [← circ_kC ht hy hF] at h1
    exact h1
  · obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (key v).2

end Circle

end XXZ.AnnalsGibbs.TBA.Axis

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth InnerProductSpace
variable {α : ℝ}

/-- The data of (3.16) for the row j of (4.28): J is harmonic for |y| < πc_j, zero for y = 0 and has the normal derivative
π X_{D_j}(x) there, where X_{D_j} belongs to the holes of the solution of (4.22) at b, z. -/
structure DataRow (α b z : ℝ) (j : ℕ) (J : ℝ → ℝ → ℝ) : Prop where
  harm : HarmonicOnNhd (fun w : ℂ => J w.re w.im) {w | |w.im| < π * (row α j).c}
  zero : ∀ x, J x 0 = 0
  normal : ∀ x, HasDerivAt (J x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0

/-- **(3.16) and the second identity of (4.28).**  Let 0 < α ≤ 1/2 and let j be a row of the finite or infinite table.  The
function JD with the transform π sinh(yκ)/κ X̂_{D_j}(κ) has the data (3.16), and every function with these data is equal to it
for |y| < πc_j.  It satisfies ∂_y I_{D_j}(x,y) = π C_{y/π} X_{D_j}(x) for |y| < πc_j, and the right-hand side is real and
continuous up to the edges |y| = πc_j. -/
theorem second_identity_easyPlane (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) :
    DataRow α b z j (JD α (hE (len α) α b z) j) ∧
    (∀ J, DataRow α b z j J → ∀ x y, |y| < π * (row α j).c → J x y = JD α (hE (len α) α b z) j x y) ∧
    (∀ x y : ℝ, |y| < π * (row α j).c → HasDerivAt (JD α (hE (len α) α b z) j x)
      (π * (mulC (fun κ => XD α κ (fun i => ft (hole α b z i).fn κ) j) y x).re) y) ∧
    (∀ x y : ℝ, |y| ≤ π * (row α j).c → (mulC (fun κ => XD α κ (fun i => ft (hole α b z i).fn κ) j) y x).im = 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => mulC (fun κ => XD α κ (fun i => ft (hole α b z i).fn κ) j) p.2 p.1)
      {p | |p.2| ≤ π * (row α j).c} := by
  have hL := isLen_len h0 h
  obtain ⟨e1, e2, e3⟩ := exists_I hL b z h1 h2
  obtain ⟨c1, c2, c3⟩ := prop_4_6_continuation h0 h b z h1 h2 e1 e2 e3
  refine ⟨⟨e1, e2, e3⟩, fun J hJ x y hy => ?_, c1, c2, c3⟩
  have d1 := (prop_4_6_continuation h0 h b z h1 h2 hJ.harm hJ.zero hJ.normal).1
  have hb : 0 < π * (row α j).c := (abs_nonneg y).trans_lt hy
  have k1 : ∀ v ∈ Ioo (-(π * (row α j).c)) (π * (row α j).c),
      HasDerivAt (fun y => J x y - JD α (hE (len α) α b z) j x y) 0 v := fun v hv =>
    ((d1 x v (abs_lt.2 hv)).sub (c1 x v (abs_lt.2 hv))).congr_deriv (sub_self _)
  have k2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun v hv => (k1 v hv).differentiableAt.differentiableWithinAt) (fun v hv => (k1 v hv).deriv)
    (abs_lt.1 hy : y ∈ Ioo (-(π * (row α j).c)) (π * (row α j).c)) (⟨by linarith, hb⟩ : (0:ℝ) ∈ Ioo _ _)
  beta_reduce at k2
  rw [hJ.zero, e2, sub_self] at k2
  exact sub_eq_zero.1 k2

#print axioms Smooth.exists_cauchy
#print axioms Smooth.harmonic_of_deriv
#print axioms Axis.dataLine_iff
#print axioms Axis.dataCirc_iff
#print axioms Axis.second_identity_isotropic
#print axioms Axis.second_identity_easyAxis
#print axioms second_identity_easyPlane
end XXZ.AnnalsGibbs.TBA.Ang
end
