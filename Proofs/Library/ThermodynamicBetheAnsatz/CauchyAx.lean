import AnnalsGibbs.ClaudeTBACauchy
import AnnalsGibbs.ClaudeTBAAxSrc
import AnnalsGibbs.ClaudeTBATargetC

/-!
The relations (4.14) from harmonicity (07_thermal.tex, end of Section 4.2).  If I_{n+1} is harmonic in the
strip |y| < t, vanishes on the real axis and has the normal derivative π X_{n+1} there, then
∂_y I_{n+1}(x,y) = π C_y X_{n+1}(x) for |y| < t, and C X_{n+1} = a_n - H_n at the edges.  On the circle
everything is read on the line of period 2π.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis
open Smooth InnerProductSpace
open scoped LogQuad

/-- X_{n+1} on the line: 2 s * (a_n - H_n). -/
theorem line_XAx {H : ℕ → ℝ → ℝ} {n : ℕ} (hH : BM (H (n+1))) (x : ℝ) :
    lineModel.XAx H (n+2) x = 2 * cv (sLine 1) (fun u => lineModel.a (n+1) u - H (n+1) u) x := by
  rw [lineModel.XAx_eq (by omega) hH, HalfKernel.cv_swap]
  rfl

section Circle
variable {Δ : ℝ} (hΔ : 1 < Δ)

theorem circ_cv_line {F : Circ → ℝ} (hF : Continuous F) (x : ℝ) :
    (circleModel Δ hΔ).S.cv F (x : Circ) = cv (sLine (Real.arcosh Δ)) (lift F) x := by
  rw [HalfKernel.cv_swap]
  exact circ_cv (Real.arcosh_pos hΔ) hF x

/-- The function a_n - H_n on the circle. -/
def circF (H : ℕ → Circ → ℝ) (n : ℕ) (u : Circ) : ℝ := (circleModel Δ hΔ).a (n+1) u - H (n+1) u

theorem circF_cont {H : ℕ → Circ → ℝ} {n : ℕ} (hH : Continuous (H (n+1))) : Continuous (circF hΔ H n) :=
  ((circleModel Δ hΔ).a_cont n).sub hH

/-- X_{n+1} on the circle, read on the line. -/
theorem circ_XAx {H : ℕ → Circ → ℝ} {n : ℕ} (hH : Continuous (H (n+1))) (x : ℝ) :
    (circleModel Δ hΔ).XAx H (n+2) (x : Circ) =
      2 * cv (sLine (Real.arcosh Δ)) (lift (circF hΔ H n)) x := by
  rw [← circ_cv_line hΔ (circF_cont hΔ hH)]
  exact (circleModel Δ hΔ).XAx_eq (by omega) (Reg.of_circ hH).bm _

/-- C_y/C on the circle, read on the line. -/
theorem circ_kC {t y : ℝ} (ht : 0 < t) (hy : |y| < t) {F : Circ → ℝ} (hF : Continuous F) (x : ℝ) :
    conv volume (kC t y) F (x : Circ) = cv (kL t y) (lift F) x := by
  rw [conv_swap]
  have h := circ_unfold (integrable_kL ht hy) (continuous_kC ht hy) (F := fun v => (F v : ℂ))
    (Complex.continuous_ofReal.comp hF) x
  apply Complex.ofReal_injective
  unfold cv
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact (integral_congr_ae (Eventually.of_forall fun v => Complex.ofReal_mul _ _)).trans
    (h.trans (integral_congr_ae (Eventually.of_forall fun v => (Complex.ofReal_mul _ _).symm)))

/-- The strip |y| < t read on ℂ. -/
theorem momentum_circ {H : ℕ → Circ → ℝ} (hH : ∀ n, Continuous (H (n+1))) {I : ℕ → Circ → ℝ → ℝ}
    (h1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) (w.re : Circ) w.im) {w | |w.im| < Real.arcosh Δ})
    (h0 : ∀ n x, I (n+2) x 0 = 0)
    (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * (circleModel Δ hΔ).XAx H (n+2) x) 0) :
    (circHeights Δ hΔ).Momentum H I := by
  have ht := Real.arcosh_pos hΔ
  refine ⟨h1, h0, fun n u y hy => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  have hF := circF_cont hΔ (hH n)
  have e : ∀ v : ℝ, (fun y : ℝ => (fun w : ℂ => I (n+2) (w.re : Circ) w.im) (v + y * Complex.I)) = I (n+2) (v : Circ) := by
    intro v; funext y; simp
  have h := cauchy_data ht (lift_bm hF) (hI n) (fun v => by simpa using h0 n (v : Circ)) (fun v => by
    rw [e, ← circ_XAx hΔ (hH n)]; exact hd n _) x hy
  rw [e, ← circ_kC ht hy hF] at h
  exact h

end Circle

section Line

theorem momentum_line {H : ℕ → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) {I : ℕ → ℝ → ℝ → ℝ}
    (h1 : ∀ x y, I 1 x y = 0) (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) w.re w.im) {w | |w.im| < 1})
    (h0 : ∀ n x, I (n+2) x 0 = 0)
    (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * lineModel.XAx H (n+2) x) 0) : lineHeights.Momentum H I := by
  refine ⟨h1, h0, fun n x y hy => ?_⟩
  have hF : BM (fun u => lineModel.a (n+1) u - H (n+1) u) := (lineModel.a_bm n).sub (hH n)
  have e : ∀ v : ℝ, (fun y : ℝ => (fun w : ℂ => I (n+2) w.re w.im) (v + y * Complex.I)) = I (n+2) v := by
    intro v; funext y; simp
  have h := cauchy_data one_pos hF (hI n) (fun v => by simpa using h0 n v) (fun v => by
    rw [e, ← line_XAx (hH n)]; exact hd n _) x hy
  rw [e] at h
  have e2 : conv volume (kL 1 y) (fun u => lineModel.a (n+1) u - H (n+1) u) x = cv (kL 1 y) (fun u => lineModel.a (n+1) u - H (n+1) u) x := conv_swap _ _ _
  rw [← e2] at h
  exact h

end Line

/-! ### The solution of (4.2)-(4.4) -/

section Isotropic
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ}

theorem line_holes
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (n : ℕ) :
    Continuous (holes l T (n+1)) ∧ BM (holes l T (n+1)) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  refine ⟨?_, (holes_data lineModel hl hT).1 n⟩
  have h : holes l T (n+1) = lineModel.H z b (n+1) := holes_eq hl hT n
  rw [h]
  exact lineModel.H_cont z b (n+1)

/-- **(4.14) at Δ = 1.**  If I_{n+1} is harmonic for |y| < 1, zero for y = 0, and has the normal derivative
π X_{n+1} there, X_{n+1} = 2 s * (a_n - H_n), then ∂_y I_{n+1} = π (C_y/C)(a_n - H_n) for |y| < 1. -/
theorem momentum_isotropic
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) w.re w.im) {w | |w.im| < 1})
    (h0 : ∀ n x, I (n+2) x 0 = 0)
    (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * lineModel.XAx (holes l T) (n+2) x) 0) :
    lineHeights.Momentum (holes l T) I :=
  momentum_line (fun n => (line_holes hl hT n).2) h1 hI h0 hd

/-- **C X_{n+1} = a_n - H_n at Δ = 1.**  X_{n+1} has a holomorphic continuation to |Im w| < 1 and the mean of
its values at x ± iy tends to a_n(x) - H_n(x) as y → 1. -/
theorem edge_isotropic
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (n : ℕ) :
    ∃ X : ℂ → ℂ, (∀ w, |w.im| < 1 → DifferentiableAt ℂ X w) ∧
      (∀ x : ℝ, X x = lineModel.XAx (holes l T) (n+2) x) ∧
      ∀ x : ℝ, Tendsto (fun y : ℝ => (X (x + y * Complex.I) + X (x - y * Complex.I)) / 2) (𝓝[<] 1)
        (𝓝 ((((n+1 : ℕ):ℝ) / (π * (x^2 + ((n+1 : ℕ):ℝ)^2)) - holes l T (n+1) x : ℝ) : ℂ)) := by
  obtain ⟨hc, hb⟩ := line_holes hl hT n
  have hF : BM (fun u => lineModel.a (n+1) u - holes l T (n+1) u) := (lineModel.a_bm n).sub hb
  refine ⟨ext 1 (fun u => lineModel.a (n+1) u - holes l T (n+1) u), fun w hw => ext_diff one_pos hF hw,
    fun x => by rw [ext_real one_pos, line_XAx hb], fun x => ?_⟩
  exact ext_edge one_pos hF ((lineModel.a_cont n).sub hc).continuousAt

/-- (1.6) at Δ = 1 with I given as in the paper: harmonic for |y| < 1, zero for y = 0, and with the normal
derivative π X_{n+1}. -/
theorem strings_isotropic_harmonic
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) w.re w.im) {w | |w.im| < 1})
    (h0 : ∀ n x, I (n+2) x 0 = 0)
    (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * lineModel.XAx (holes l T) (n+2) x) 0)
    {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ)
    (hν : μ.real univ = densityTBA volume (holes l T) T)
    (hP : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))),
      lineHeights.Propagates (VL μ) I p.1 p.2) :
    μ = target volume 1 (fun j x => T j x - holes l T j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) :=
  strings_isotropic hl hT (momentum_isotropic hl hT h1 hI h0 hd) hμ hν hP

end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}

include hΔ in
theorem circ_holes (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) (n : ℕ) :
    Continuous (holes l T (n+1)) := by
  have h : holes l T (n+1) = (circleModel Δ hΔ).H z b (n+1) := holes_eq (M := circleModel Δ hΔ) hl hT n
  rw [h]
  exact (circleModel Δ hΔ).H_cont z b (n+1)

/-- **(4.14) for Δ > 1.**  Here t = arcosh Δ and the strip is |y| < t. -/
theorem momentum_easyAxis
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) (w.re : Circ) w.im) {w | |w.im| < Real.arcosh Δ})
    (h0 : ∀ n x, I (n+2) x 0 = 0)
    (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * (circleModel Δ hΔ).XAx (holes l T) (n+2) x) 0) :
    (circHeights Δ hΔ).Momentum (holes l T) I :=
  momentum_circ hΔ (circ_holes hΔ hl hT) h1 hI h0 hd

/-- **C X_{n+1} = a_n - H_n for Δ > 1.** -/
theorem edge_easyAxis (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) (n : ℕ) :
    ∃ X : ℂ → ℂ, (∀ w, |w.im| < Real.arcosh Δ → DifferentiableAt ℂ X w) ∧
      (∀ x : ℝ, X x = (circleModel Δ hΔ).XAx (holes l T) (n+2) (x : Circ)) ∧
      ∀ x : ℝ, Tendsto (fun y : ℝ => (X (x + y * Complex.I) + X (x - y * Complex.I)) / 2) (𝓝[<] (Real.arcosh Δ))
        (𝓝 ((aCirc (((n+1 : ℕ):ℝ) * Real.arcosh Δ) (x : Circ) - holes l T (n+1) (x : Circ) : ℝ) : ℂ)) := by
  have ht := Real.arcosh_pos hΔ
  have hc := circ_holes hΔ hl hT n
  have hF := circF_cont hΔ hc
  refine ⟨ext (Real.arcosh Δ) (lift (circF hΔ (holes l T) n)), fun w hw => ext_diff ht (lift_bm hF) hw,
    fun x => by rw [ext_real ht, circ_XAx hΔ hc], fun x => ?_⟩
  exact ext_edge ht (lift_bm hF) (hF.comp (AddCircle.continuous_mk' _)).continuousAt

/-- (1.6) for Δ > 1 with I given as in the paper: harmonic for |y| < t, zero for y = 0, and with the normal
derivative π X_{n+1}. -/
theorem strings_easyAxis_harmonic
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) (w.re : Circ) w.im) {w | |w.im| < Real.arcosh Δ})
    (h0 : ∀ n x, I (n+2) x 0 = 0)
    (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * (circleModel Δ hΔ).XAx (holes l T) (n+2) x) 0)
    {μ : Measure Cyl} [IsFiniteMeasure μ] (hμ : μ.map conjCyl = μ)
    (hν : μ.real univ = densityTBA volume (holes l T) T)
    (hP : ∀ᵐ p ∂((volume : Measure Circ).prod (volume.restrict (Ioo (0:ℝ) (Real.arcosh Δ)))),
      (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2) :
    μ = target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x)
      (fun x v => (Sum.inl (x, v) : Cyl)) :=
  strings_easyAxis hΔ hl hT (momentum_easyAxis hΔ hl hT h1 hI h0 hd) hμ hν hP

end EasyAxis

#print axioms momentum_isotropic
#print axioms edge_isotropic
#print axioms strings_isotropic_harmonic
#print axioms momentum_easyAxis
#print axioms edge_easyAxis
#print axioms strings_easyAxis_harmonic

end XXZ.AnnalsGibbs.TBA.Axis
