import AnnalsGibbs.ClaudeTBATayR2
import AnnalsGibbs.ClaudeTBASplitC2
import AnnalsGibbs.ClaudeTBASplitC5

/-!
The boundary values of d_D from (3.19), and (4.14), (3.15), Theorem A(i) and (6.1) for Δ ≥ 1 without a premise on them.

Section 3.2 defines d_D on the strip |y| < t without the lines x ∈ E, where E = {0} for Δ = 1 and E = πℤ for Δ > 1
(04_inversion.tex:19-27).  `RespLine` (Δ = 1) and `RespCirc` (Δ > 1) collect what the finite chain gives for the function
b ↦ d_{k+1}(x₀; b, z) at x₀ ∉ E: it is real analytic, and for every n the second line of (3.19) holds with the leading eigenvalue
of one pair of dimension k + 1 and centre x₀ and n temperature pairs.  By `response_isotropic` and `response_easyAxis` this gives
Im d_{k+1}(x₀; b, z) = π f_{k+1}(x₀) for every real b, the premise (P3) of `Inv.SecEst`.

The data (3.16) of I_D prescribe the normal derivative π(a_D + Im d_D/π) at y = 0 only for x ∉ E (`NormalLine`, `NormalCirc`).
The normal derivative of a harmonic function is continuous in x, so these data are those of (4.14) for every x (`normalLine_iff`,
`normalCirc_iff`).  The function I_D(x,y) = (H_D - H_0)/2 + ∫_0^y Im d_D(x+ih) dh of the text, defined for x ∉ E, is the
restriction of their solution (`ID_isotropic`, `ID_easyAxis`).  Hence (3.15), Theorem A(i) and (6.1) follow from the two estimates
of Section 3.2, the second line of (3.19) and the properties (3.20)-(3.23) of the transfer eigenvalues.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA
namespace Column
open Raw Taylor

/-- What the finite chain at Δ = 1 and the field z gives for the function d(b) = d_{k+1}(x₀; b, z).  It is real analytic, and for
every n there are fused transfer eigenvalues of one pair of dimension k + 1, centre x₀ and displacement λ and n temperature pairs
with the displacements 2iβ_i, holomorphic in the displacements at every point, for which the second line of (3.19) holds:
∂_{β_1} ⋯ ∂_{β_n} ∂_λ log Λ at zero displacements is the n-th derivative of d at b = 0. -/
structure RespLine (z : ℝ) (k : ℕ) (x₀ : ℝ) (d : ℝ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℝ d univ
  coeff : ∀ n : ℕ, ∃ (U : Set (Fin (n+1) → ℂ)) (TD Tr : ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ),
    FusionData phiR 1 z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) U TD Tr ∧
    (∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) ∧
    mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamV phiR Complex.I (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0)
      Tr (disp 1 w))) = iteratedDeriv n d 0

/-- The same for Δ > 1, with t = arcosh Δ, g = sinh t, the displacements 2igβ_i of the temperature pairs and transfer eigenvalues
of period 2π in the spectral variable. -/
structure RespCirc (Δ z : ℝ) (k : ℕ) (x₀ : ℝ) (d : ℝ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℝ d univ
  coeff : ∀ n : ℕ, ∃ (U : Set (Fin (n+1) → ℂ)) (TD Tr : ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ),
    FusionData phiT (Real.arcosh Δ) z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) U TD Tr ∧
    (∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y, TD D lam (y + 2 * π) = TD D lam y) ∧
    (∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) ∧
    mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (Fin.cons k fun _ => 1)
      (Fin.cons x₀ fun _ => 0) Tr (disp (Real.sinh (Real.arcosh Δ)) w))) = iteratedDeriv n d 0

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

theorem fTBA_fAx (M : Model X μ) (l T : ℕ → X → ℝ) (k : ℕ) (x₀ : X) :
    Model.fTBA μ M.S.s M.a l T k x₀ = M.fAx (holes l T) k x₀ := by
  unfold Model.fTBA Model.fAx conv
  rw [← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution]

/-- X_{n+2} = a_{n+2} + v/π for v = πf_{n+2}. -/
theorem XAx_of_im (M : Model X μ) (H : ℕ → X → ℝ) (n : ℕ) (x : X) {v : ℝ} (hv : v = π * M.fAx H (n+1) x) :
    M.a (n+2) x + v / π = M.XAx H (n+2) x := by
  rw [hv, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  unfold Model.XAx
  rw [ite_eq_right (by omega)]
  rfl

end General

/-- **Im d_{k+1} = π f_{k+1}, Δ = 1** (07_thermal.tex:126-133): for every real b, with f_{k+1} = s * (a_k - a_{k+2}) - 2 s * H_k
for the solution of (4.2)-(4.4) at (b,z). -/
theorem RespLine.im_eq {z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) {x₀ : ℝ} {d : ℝ → ℂ} (h : RespLine z k x₀ d) (b : ℝ) :
    (d b).im = π * lineModel.fAx (holes (l b) (T b)) k x₀ := by
  choose U TD Tr H hA hC using h.coeff
  have h1 := (response_isotropic hl hT hk x₀ H hA h.analytic hC b).2
  obtain ⟨hs, ha, -⟩ := line_kernels
  rw [← hs, ← ha, fTBA_fAx] at h1
  rw [← h1, mul_div_cancel₀ _ Real.pi_ne_zero]

/-- d_{k+1}(x₀; b, z) is purely imaginary, Δ = 1. -/
theorem RespLine.re_eq {z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) {x₀ : ℝ} {d : ℝ → ℂ} (h : RespLine z k x₀ d) (b : ℝ) : (d b).re = 0 := by
  choose U TD Tr H hA hC using h.coeff
  rw [(response_isotropic hl hT hk x₀ H hA h.analytic hC b).1, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

/-- **Im d_{k+1} = π f_{k+1}, Δ > 1** (07_thermal.tex:126-133). -/
theorem RespCirc.im_eq {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) {x₀ : ℝ} {d : ℝ → ℂ} (h : RespCirc Δ z k x₀ d) (b : ℝ) :
    (d b).im = π * (circleModel Δ hΔ).fAx (holes (l b) (T b)) k (x₀ : Circ) := by
  choose U TD Tr H hp hA hC using h.coeff
  have h1 := (response_easyAxis hΔ hl hT hk x₀ H hp hA h.analytic hC b).2
  have h2 : Model.fTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (l b) (T b) k (x₀ : Circ) =
      (circleModel Δ hΔ).fAx (holes (l b) (T b)) k (x₀ : Circ) := fTBA_fAx (circleModel Δ hΔ) _ _ _ _
  rw [h2] at h1
  rw [← h1, mul_div_cancel₀ _ Real.pi_ne_zero]

/-- d_{k+1}(x₀; b, z) is purely imaginary, Δ > 1. -/
theorem RespCirc.re_eq {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) {x₀ : ℝ} {d : ℝ → ℂ} (h : RespCirc Δ z k x₀ d) (b : ℝ) : (d b).re = 0 := by
  choose U TD Tr H hp hA hC using h.coeff
  rw [(response_easyAxis hΔ hl hT hk x₀ H hp hA h.analytic hC b).1, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

end Column

namespace Inv
open Lim Seg Axis InnerProductSpace Smooth Har Column
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-! ### The data (3.16) off the excluded lines -/

/-- The normal derivative at y = 0 of a function harmonic for |y| < T exists for every x and is continuous in x. -/
theorem normal_cont {I : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hI : HarmonicOnNhd (fun w : ℂ => I w.re w.im) {w | |w.im| < T}) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x, HasDerivAt (I x) (g x) 0 := by
  have h1 : ∀ x : ℝ, ContDiffAt ℝ 2 (fun w : ℂ => I w.re w.im) (x:ℂ) := fun x => (hI _ (by simpa using hT)).1
  refine ⟨fun x => fderiv ℝ (fun w : ℂ => I w.re w.im) (x:ℂ) Complex.I, continuous_iff_continuousAt.2 fun x =>
    (ContinuousAt.comp (g := fderiv ℝ fun w : ℂ => I w.re w.im) (f := fun x : ℝ => (x:ℂ))
      ((h1 x).fderiv_right (m := 1) (by norm_num)).continuousAt Complex.continuous_ofReal.continuousAt).clm_apply
        continuousAt_const, fun x => ?_⟩
  have h3 : HasFDerivAt (fun w : ℂ => I w.re w.im) (fderiv ℝ (fun w : ℂ => I w.re w.im) (x:ℂ))
      ((x:ℂ) + ((0:ℝ):ℂ) * Complex.I) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]
    exact ((h1 x).differentiableAt (by norm_num)).hasFDerivAt
  refine (HasFDerivAt.comp_hasDerivAt (0:ℝ) h3 (hasDerivAt_vert x 0)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp

/-- Let I and J be harmonic for |y| < T.  If their normal derivatives at y = 0 agree off a countable set of x, they agree for
every x. -/
theorem normal_off {I J : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hI : HarmonicOnNhd (fun w : ℂ => I w.re w.im) {w | |w.im| < T})
    (hJ : HarmonicOnNhd (fun w : ℂ => J w.re w.im) {w | |w.im| < T}) {E : Set ℝ} (hE : E.Countable) {g : ℝ → ℝ}
    (h1 : ∀ x, x ∉ E → HasDerivAt (I x) (g x) 0) (h2 : ∀ x, HasDerivAt (J x) (g x) 0) (x : ℝ) : HasDerivAt (I x) (g x) 0 := by
  obtain ⟨u, hu, u1⟩ := normal_cont hT hI
  obtain ⟨v, hv, v1⟩ := normal_cont hT hJ
  have h3 := Continuous.ext_on (hE.dense_compl ℝ) hu hv fun x hx => ((u1 x).unique (h1 x hx)).trans ((h2 x).unique (v1 x))
  exact (u1 x).congr_deriv ((congrFun h3 x).trans ((v1 x).unique (h2 x)))

/-- The data (3.16) at Δ = 1 for the values d_D(x) on the midline: I_1 = 0, and for D ≥ 2 the function I_D(x,y) is harmonic for
|y| < 1, zero for y = 0 and has there the normal derivative π(a_D(x) + Im d_D(x)/π) for x ≠ 0.  Nothing is prescribed on the line
x = 0, which Section 3.2 excludes. -/
structure NormalLine (d : ℕ → ℝ → ℂ) (I : ℕ → ℝ → ℝ → ℝ) : Prop where
  one : ∀ x y, I 1 x y = 0
  harm : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) w.re w.im) {w | |w.im| < 1}
  zero : ∀ n x, I (n+2) x 0 = 0
  normal : ∀ n x, x ≠ 0 → HasDerivAt (I (n+2) x) (π * (lineModel.a (n+2) x + (d (n+2) x).im / π)) 0

/-- The data (3.16) for Δ > 1, with t = arcosh Δ: I_1 = 0, and for D ≥ 2 the function I_D(x,y), x on the circle ℝ/2πℤ, is harmonic
for |y| < t, zero for y = 0 and has there the normal derivative π(a_D(x) + Im d_D(x)/π) for the real x with sin x ≠ 0. -/
structure NormalCirc (Δ : ℝ) (hΔ : 1 < Δ) (d : ℕ → ℝ → ℂ) (I : ℕ → Circ → ℝ → ℝ) : Prop where
  one : ∀ x y, I 1 x y = 0
  harm : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) (w.re : Circ) w.im) {w | |w.im| < Real.arcosh Δ}
  zero : ∀ n x, I (n+2) x 0 = 0
  normal : ∀ n (x : ℝ), Real.sin x ≠ 0 →
    HasDerivAt (I (n+2) (x : Circ)) (π * ((circleModel Δ hΔ).a (n+2) (x : Circ) + (d (n+2) x).im / π)) 0

/-- **(3.16) with the closed forms (4.14), Δ = 1.**  If Im d_{n+1}(x)/π = f_{n+1}(x) = (s * (a_n - a_{n+2}) - 2 s * H_n)(x) for
x ≠ 0 and n ≥ 1, then the data (3.16) are equivalent to I_1 = 0, I_{n+1}(x,0) = 0 and ∂_y I_{n+1} = π (C_y/C)(a_n - H_n) for
|y| < 1 and all real x.  By `Heights.IM_momentum` and `Heights.Momentum.unique` exactly one family has these properties for
|y| < 1. -/
theorem normalLine_iff {H : ℕ → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) {d : ℕ → ℝ → ℂ}
    (hd : ∀ n x, x ≠ 0 → (d (n+2) x).im = π * lineModel.fAx H (n+1) x) {I : ℕ → ℝ → ℝ → ℝ} :
    NormalLine d I ↔ lineHeights.Momentum H I := by
  have hJ := (dataLine_iff hH).2 (lineHeights.IM_momentum hH)
  refine ⟨fun h => (dataLine_iff hH).1 ⟨h.one, h.harm, h.zero, fun n => ?_⟩, fun h => ?_⟩
  · exact normal_off one_pos (h.harm n) (hJ.harm n) (countable_singleton 0)
      (fun x hx => (h.normal n x hx).congr_deriv (by rw [XAx_of_im lineModel H n x (hd n x hx)])) (hJ.normal n)
  · have h1 := (dataLine_iff hH).2 h
    exact ⟨h1.one, h1.harm, h1.zero, fun n x hx =>
      (h1.normal n x).congr_deriv (by rw [XAx_of_im lineModel H n x (hd n x hx)])⟩

/-- **(3.16) with the closed forms (4.14), Δ > 1**: the statement of `normalLine_iff` for |y| < t = arcosh Δ on the circle, with
Im d_{n+1}(x)/π = f_{n+1}(x) for the real x with sin x ≠ 0. -/
theorem normalCirc_iff {Δ : ℝ} (hΔ : 1 < Δ) {H : ℕ → Circ → ℝ} (hH : ∀ n, Continuous (H (n+1))) {d : ℕ → ℝ → ℂ}
    (hd : ∀ n (x : ℝ), Real.sin x ≠ 0 → (d (n+2) x).im = π * (circleModel Δ hΔ).fAx H (n+1) (x : Circ))
    {I : ℕ → Circ → ℝ → ℝ} : NormalCirc Δ hΔ d I ↔ (circHeights Δ hΔ).Momentum H I := by
  have hJ := (dataCirc_iff hΔ hH).2 ((circHeights Δ hΔ).IM_momentum fun n => (Reg.of_circ (hH n)).bm)
  have hE : {x : ℝ | Real.sin x = 0}.Countable :=
    (countable_range fun k : ℤ => (k:ℝ) * π).mono fun x hx => Real.sin_eq_zero_iff.1 hx
  refine ⟨fun h => (dataCirc_iff hΔ hH).1 ⟨h.one, h.harm, h.zero, fun n x => ?_⟩, fun h => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact normal_off (I := fun x y => I (n+2) (x : Circ) y) (J := fun x y => (circHeights Δ hΔ).IM H (n+2) (x : Circ) y)
      (g := fun x => π * (circleModel Δ hΔ).XAx H (n+2) (x : Circ)) (Real.arcosh_pos hΔ) (h.harm n) (hJ.harm n) hE
      (fun x hx => (h.normal n x hx).congr_deriv (by rw [XAx_of_im (circleModel Δ hΔ) H n x (hd n x hx)]))
      (fun x => hJ.normal n x) x
  · have h1 := (dataCirc_iff hΔ hH).2 h
    exact ⟨h1.one, h1.harm, h1.zero, fun n x hx =>
      (h1.normal n x).congr_deriv (by rw [XAx_of_im (circleModel Δ hΔ) H n x (hd n x hx)])⟩

section Text
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Axis.Chars X μ}
  (h : Axis.Heights M Γ) {pr : ℝ → X} {s c : ℂ → ℂ} {ε : ℂ} {E : Set ℝ} {Q : ℂ → ℂ}

/-- Let d_D be holomorphic on the strip |y| < t without the lines x ∈ E and imaginary for y = 0, x ∉ E.  The function
I_D(x,y) = (H_D - H_0)/2 + ∫_0^y Im d_D(x+ih) dh of (3.15), H_i = log|𝗌(u_i)|, is equal there to every function that is harmonic
in the strip, vanishes for y = 0 and has the normal derivative πa_D(x) + Im d_D(x) at y = 0, x ∉ E. -/
theorem ID_of_data (hs : Differentiable ℂ s) (G : MidGeo s c h.t 0 ε E Q)
    (hU : ∀ (w : ℂ) (l : ℕ), Real.log ‖s (w/2 + l*(h.t * Complex.I))‖ = h.U (pr w.re) (w.im + 2*l*h.t)) {D : ℕ} (hD : 0 < D)
    (hsT : ∀ ζ ∈ Smooth.strip h.t, s (shiftD h.t 0 D ζ / 2) ≠ 0) {d : ℂ → ℂ} (hd : DifferentiableOn ℂ d (offLines h.t E))
    (h0 : ∀ x : ℝ, x ∉ E → (d x).re = 0) {I : X → ℝ → ℝ}
    (i1 : HarmonicOnNhd (fun w : ℂ => I (pr w.re) w.im) {w | |w.im| < h.t}) (i2 : ∀ x : ℝ, I (pr x) 0 = 0)
    (i3 : ∀ x : ℝ, x ∉ E → HasDerivAt (I (pr x)) (π * (M.a D (pr x) + (d x).im / π)) 0) {ζ : ℂ} (hζ : ζ ∈ offLines h.t E) :
    ID (edge0 s h.t 0 D) (edgeD s h.t 0 D) d ζ = I (pr ζ.re) ζ.im := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := edges_row hs G hsT
  have hsub := offLines_sub h.t E
  refine (ID_unique h.t_pos G.closed a1.differentiableOn (fun ζ hζ => a3 ζ (hsub hζ)) a2.differentiableOn
    (fun ζ hζ => a4 ζ (hsub hζ)) (fun ζ _ => a5 ζ) hd h0 (I := fun w => I (pr w.re) w.im) (i1.mono hsub)
    (fun x _ => by simpa using i2 x) (fun x _ => edge_axis h hU hD x) (fun x hx => ?_) hζ).symm
  have h4 : (fun y : ℝ => I (pr ((x:ℂ) + y * Complex.I).re) ((x:ℂ) + y * Complex.I).im) = I (pr x) := by
    funext y; simp
  rw [h4]
  refine (i3 x hx).congr_deriv ?_
  rw [mul_add, mul_div_cancel₀ _ Real.pi_ne_zero, add_comm]

end Text

/-! ### (4.14) from (3.19) -/

section Isotropic
variable {z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
  (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b)) {b : ℝ}
  {h : ℕ → ℕ → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {N : ℕ → ℕ} {d : ℕ → ℝ → ℂ → ℂ}
  (h1 : ∀ D : ℕ, 2 ≤ D → EstP P 1 0 1 {0} h F D) (hh : ∀ D : ℕ, 2 ≤ D → DifferentiableOn ℂ (d D b) (offLines 1 {0}))
  (h2 : ∀ D : ℕ, 2 ≤ D → EstDer P 1 0 1 {0} h F D N (d D b))
  (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, x₀ ≠ 0 → RespLine z (D-1) x₀ fun b => d D b x₀)
include hl hT h1 hh h2 h3

/-- The premises of Section 3.2 for every D ≥ 2 at Δ = 1, with d_D(ζ; b, z) = d D b ζ: the boundary values (P3) at the real
x ≠ 0 follow from the second line of (3.19). -/
theorem secEst_isotropic (D : ℕ) (hD : 2 ≤ D) :
    SecEst P 1 0 1 {0} h F N D (lineModel.fAx (holes (l b) (T b)) (D-1)) (d D b) :=
  ⟨h1 D hD, hh D hD, h2 D hD, fun x hx => (h3 D hD x hx).im_eq hl hT (by omega) b⟩

omit h1 hh h2 in
/-- **(4.14) for the functions of Section 3.2, Δ = 1** (04_inversion.tex:364-376, 07_thermal.tex:134-149).  Let I_1 = 0, and for
D ≥ 2 let I_D be harmonic for |y| < 1 with I_D(x,0) = 0, and ∂_y I_D(x,0) = πX_D(x), X_D = a_D + Im d_D(·; b, z)/π, for x ≠ 0.
Then X_{n+1} = (a_n - H_n)/C, that is 2 s * (a_n - H_n), for x ≠ 0, and ∂_y I_{n+1} = π (C_y/C)(a_n - H_n) for |y| < 1 and all
real x, n ≥ 1. -/
theorem momentum_isotropic {I : ℕ → ℝ → ℝ → ℝ} (hI : NormalLine (fun D x => d D b x) I) :
    (∀ n x, x ≠ 0 → lineModel.a (n+2) x + (d (n+2) b x).im / π =
      2 * lineModel.S.cv (fun y => lineModel.a (n+1) y - holes (l b) (T b) (n+1) y) x) ∧
    lineHeights.Momentum (holes (l b) (T b)) I := by
  have hH : ∀ n, BM (holes (l b) (T b) (n+1)) := fun n => (line_holes (hl b) (hT b) n).2
  have hd : ∀ n (x : ℝ), x ≠ 0 → (d (n+2) b x).im = π * lineModel.fAx (holes (l b) (T b)) (n+1) x := fun n x hx =>
    (h3 (n+2) (by omega) x hx).im_eq hl hT (by omega) b
  exact ⟨fun n x hx => (XAx_of_im lineModel _ n x (hd n x hx)).trans (lineModel.XAx_eq (by omega) (hH n) x),
    (normalLine_iff hH hd).1 hI⟩

omit h1 h2 in
/-- **The functions I_D of (3.15) are those of (4.14), Δ = 1**: for |y| < 1, x ≠ 0 and D = n + 1, n ≥ 1, the function
I_D(x,y) = (H_D - H_0)/2 + ∫_0^y Im d_D(x+ih; b, z) dh of the text, H_i = log|𝗌(u_i)|, is π (K_y * (a_n - H_n))(x), where K_y is
the integral of the kernels of C_{y'}/C over 0 ≤ y' ≤ y. -/
theorem ID_isotropic (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ offLines 1 {0}) :
    ID (edge0 id 1 0 (n+2)) (edgeD id 1 0 (n+2)) (d (n+2) b) ζ =
      lineHeights.IM (holes (l b) (T b)) (n+2) ζ.re ζ.im := by
  have hH : ∀ n, BM (holes (l b) (T b) (n+1)) := fun n => (line_holes (hl b) (hT b) n).2
  have hI := (normalLine_iff hH (d := fun D x => d D b x) fun n x hx =>
    (h3 (n+2) (by omega) x hx).im_eq hl hT (by omega) b).2 (lineHeights.IM_momentum hH)
  have e1 : ((lineHeights.t : ℝ) : ℂ) * Complex.I = Complex.I := by
    rw [show lineHeights.t = 1 from rfl, Complex.ofReal_one, one_mul]
  refine ID_of_data lineHeights (pr := id) (s := id) (c := fun _ => 1) (ε := 1) (E := {0}) (D := n+2) differentiable_id
    (geo_line (r := fun i : Fin 0 => i.elim0) ⟨1, fun i => i.elim0⟩) (fun w l => by rw [e1]; exact id_edge w l) (by omega)
    (fun ζ hζ h0 => ?_) (hh (n+2) (by omega)) (fun x hx => (h3 (n+2) (by omega) x hx).re_eq hl hT (by omega) b)
    (hI.harm n) (hI.zero n) (hI.normal n) hζ
  have h1 := congrArg Complex.im h0
  have h2 : (shiftD lineHeights.t 0 (n+2) ζ / 2).im = (ζ.im + (0 - ((n+2 : ℕ) : ℝ) * 1)) / 2 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im, shiftD_im]; rfl
  rw [id, h2, Complex.zero_im] at h1
  have h3 : |ζ.im| < 1 := hζ
  push_cast at h1
  linarith [(abs_lt.1 h3).2, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
  (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
  (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b)) {b : ℝ}
  {h : ℕ → ℕ → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {N : ℕ → ℕ} {d : ℕ → ℝ → ℂ → ℂ}
  (h1 : ∀ D : ℕ, 2 ≤ D → EstP P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0} h F D)
  (hh : ∀ D : ℕ, 2 ≤ D → DifferentiableOn ℂ (d D b) (offLines (Real.arcosh Δ) {x | Real.sin x = 0}))
  (h2 : ∀ D : ℕ, 2 ≤ D → EstDer P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0} h F D N (d D b))
  (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, Real.sin x₀ ≠ 0 → RespCirc Δ z (D-1) x₀ fun b => d D b x₀)
include hl hT h1 hh h2 h3

/-- The same for Δ > 1, with t = arcosh Δ and the real x with sin x ≠ 0. -/
theorem secEst_easyAxis (D : ℕ) (hD : 2 ≤ D) :
    SecEst P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0} h F N D
      (fun x => (circleModel Δ hΔ).fAx (holes (l b) (T b)) (D-1) (x : Circ)) (d D b) :=
  ⟨h1 D hD, hh D hD, h2 D hD, fun x hx => (h3 D hD x hx).im_eq hΔ hl hT (by omega) b⟩

omit h1 hh h2 in
/-- **(4.14) for the functions of Section 3.2, Δ > 1**, with t = arcosh Δ: the statement of `momentum_isotropic` on the circle
ℝ/2πℤ, with the normal derivative and the first identity for the real x with sin x ≠ 0. -/
theorem momentum_easyAxis {I : ℕ → Circ → ℝ → ℝ} (hI : NormalCirc Δ hΔ (fun D x => d D b x) I) :
    (∀ n (x : ℝ), Real.sin x ≠ 0 → (circleModel Δ hΔ).a (n+2) (x : Circ) + (d (n+2) b x).im / π =
      2 * (circleModel Δ hΔ).S.cv (fun y => (circleModel Δ hΔ).a (n+1) y - holes (l b) (T b) (n+1) y) (x : Circ)) ∧
    (circHeights Δ hΔ).Momentum (holes (l b) (T b)) I := by
  have hH : ∀ n, Continuous (holes (l b) (T b) (n+1)) := circ_holes hΔ (hl b) (hT b)
  have hd : ∀ n (x : ℝ), Real.sin x ≠ 0 → (d (n+2) b x).im =
      π * (circleModel Δ hΔ).fAx (holes (l b) (T b)) (n+1) (x : Circ) := fun n x hx =>
    (h3 (n+2) (by omega) x hx).im_eq hΔ hl hT (by omega) b
  exact ⟨fun n x hx => (XAx_of_im (circleModel Δ hΔ) _ n x (hd n x hx)).trans
    ((circleModel Δ hΔ).XAx_eq (by omega) (Reg.of_circ (hH n)).bm x), (normalCirc_iff hΔ hH hd).1 hI⟩

omit h1 h2 in
/-- **The functions I_D of (3.15) are those of (4.14), Δ > 1**, for |y| < t = arcosh Δ and sin x ≠ 0. -/
theorem ID_easyAxis (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ID (edge0 Complex.sin (Real.arcosh Δ) 0 (n+2)) (edgeD Complex.sin (Real.arcosh Δ) 0 (n+2)) (d (n+2) b) ζ =
      (circHeights Δ hΔ).IM (holes (l b) (T b)) (n+2) (ζ.re : Circ) ζ.im := by
  have ht := Real.arcosh_pos hΔ
  have hH : ∀ n, Continuous (holes (l b) (T b) (n+1)) := circ_holes hΔ (hl b) (hT b)
  have hI := (normalCirc_iff hΔ hH (d := fun D x => d D b x) fun n x hx =>
    (h3 (n+2) (by omega) x hx).im_eq hΔ hl hT (by omega) b).2
      ((circHeights Δ hΔ).IM_momentum fun n => (Reg.of_circ (hH n)).bm)
  refine ID_of_data (circHeights Δ hΔ) (pr := fun x : ℝ => (x : Circ)) (s := Complex.sin) (c := Complex.cos) (ε := 1)
    (E := {x | Real.sin x = 0}) (D := n+2) Complex.differentiable_sin
    (geo_circ _ (r := fun i : Fin 0 => i.elim0) ⟨1, fun i => i.elim0⟩) (sin_edge _) (by omega)
    (fun ζ hζ h0 => ?_) (hh (n+2) (by omega)) (fun x hx => (h3 (n+2) (by omega) x hx).re_eq hΔ hl hT (by omega) b)
    (hI.harm n) (fun x => hI.zero n x) (hI.normal n) hζ
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
  have h1 := congrArg Complex.im hk
  have h2 : (shiftD (Real.arcosh Δ) 0 (n+2) ζ / 2).im = (ζ.im + (0 - ((n+2 : ℕ) : ℝ) * Real.arcosh Δ)) / 2 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im, shiftD_im]
  have h3 : ((k:ℂ) * π).im = 0 := by simp
  change (shiftD (Real.arcosh Δ) 0 (n+2) ζ / 2).im = _ at h1
  rw [h2, h3] at h1
  have h4 : |ζ.im| < Real.arcosh Δ := hζ
  push_cast at h1
  nlinarith [(abs_lt.1 h4).2, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end EasyAxis

/-- **(3.15) at Δ = 1, from Section 3.2 and (3.19)**: the statement of `limitAB_isotropic` with the second line of (3.19)
(`RespLine`) at the real x₀ ≠ 0 in place of the boundary values Im d_D(x) = πf_D(x).  The functions I_D have the data (3.16)
(`NormalLine`): I_1 = 0, and I_D is harmonic for |y| < 1, zero for y = 0 and has there the normal derivative πa_D + Im d_D for
x ≠ 0. -/
theorem limitAB_isotropic_of_taylor {b z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b))
    (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℝ → ℂ → ℂ} (h1 : ∀ D : ℕ, 2 ≤ D → EstP P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F D)
    (hh : ∀ D : ℕ, 2 ≤ D → DifferentiableOn ℂ (d D b) (offLines 1 {0}))
    (h2 : ∀ D : ℕ, 2 ≤ D → EstDer P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F D (fun L => e.r * L) (d D b))
    (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, x₀ ≠ 0 → RespLine z (D-1) x₀ fun b => d D b x₀)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : NormalLine (fun D x => d D b x) I) :
    LimitAB lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 :=
  limitAB_isotropic P e he r hr hF (secEst_isotropic P hl hT h1 hh h2 h3)
    ((dataLine_iff fun n => (line_holes (hl b) (hT b) n).2).2 (momentum_isotropic hl hT h3 hI).2)

/-- **(3.15) for Δ > 1, from Section 3.2 and (3.19)**, with t = arcosh Δ, the second line of (3.19) (`RespCirc`) at the real x₀
with sin x₀ ≠ 0, and functions I_D on the circle ℝ/2πℤ with the data (3.16) (`NormalCirc`). -/
theorem limitAB_easyAxis_of_taylor {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b)) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω)) {d : ℕ → ℝ → ℂ → ℂ}
    (h1 : ∀ D : ℕ, 2 ≤ D → EstP P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F D)
    (hh : ∀ D : ℕ, 2 ≤ D → DifferentiableOn ℂ (d D b) (offLines (Real.arcosh Δ) {x | Real.sin x = 0}))
    (h2 : ∀ D : ℕ, 2 ≤ D → EstDer P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F D (fun L => e.r * L) (d D b))
    (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, Real.sin x₀ ≠ 0 → RespCirc Δ z (D-1) x₀ fun b => d D b x₀)
    {I : ℕ → Circ → ℝ → ℝ} (hI : NormalCirc Δ hΔ (fun D x => d D b x) I) :
    LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ) :=
  limitAB_easyAxis P hΔ e he r hr hF (secEst_easyAxis P hΔ hl hT h1 hh h2 h3)
    ((dataCirc_iff hΔ (circ_holes hΔ (hl b) (hT b))).2 (momentum_easyAxis hΔ hl hT h3 hI).2)

/-- **Theorem A(i) at Δ = 1, from Section 3.2 and (3.19).**  Let z ≤ 0 satisfy P_z(b,z) = ν - 1/2, and let ρ_j = T_j - H_j be the
equilibrium densities at (b,z).  Let the rM roots be invariant under conjugation, let their number divided by rL converge to ν in
probability, and let the fields be real, |𝔱| = 1.  Let F_ij be the fused eigenvalues, holomorphic for Re w ≠ 0 and given by the
sums (2.8), and let (P1) and (P2) hold for every D ≥ 2 on the strip |y| < 1 without the line x = 0: p_D → 1 in probability and
E_L|p_D((B'/B - A'/A)/(2rL) - d_D)| → 0 with d_D(·; b, z) holomorphic there.  For every D ≥ 2 and real x₀ ≠ 0 let
b ↦ d_D(x₀; b, z) be real analytic and satisfy the second line of (3.19), with the fused transfer eigenvalues of `RespLine`.  Then
Σ_j j∫ρ_j = ν, and in probability μ_L = (rL)⁻¹ Σ_i δ_{w_i} converges weakly on the sphere to
Σ_j Σ_{k=1}^j (x ↦ x + iθ_{j,k})_*(ρ_j dx), θ_{j,k} = 2k-j-1; no mass escapes to infinity. -/
theorem thmA_isotropic_of_taylor {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hν' : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℝ → ℂ → ℂ} (h1 : ∀ D : ℕ, 2 ≤ D → EstP P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F D)
    (hh : ∀ D : ℕ, 2 ≤ D → DifferentiableOn ℂ (d D b) (offLines 1 {0}))
    (h2 : ∀ D : ℕ, 2 ≤ D → EstDer P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F D (fun L => e.r * L) (d D b))
    (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, x₀ ≠ 0 → RespLine z (D-1) x₀ fun b => d D b x₀) :
    (∑' j : ℕ, (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) = ν ∧
    target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) {OnePoint.infty} = 0 ∧
    (target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(rootM (e.r * L) (r L ω)) -
      ∫ p, f p ∂(target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0) :=
  thmA_isotropic_of_est P hl hT hz hν' e he r hr hν hF (secEst_isotropic P (hl z) (hT z) h1 hh h2 h3)

/-- **Theorem A(i) for Δ > 1, from Section 3.2 and (3.19).**  As `thmA_isotropic_of_taylor`, with t = arcosh Δ,
φ(w) = sin(w/2), the strip |y| < t without the lines x ∈ πℤ, rapidities on the circle ℝ/2πℤ, θ_{j,k} = (2k-j-1)t and the
transfer eigenvalues of `RespCirc` at the real x₀ ∉ πℤ; weak convergence on the cylinder with its two ends, that is of the images
under w ↦ e^{iw} on the sphere. -/
theorem thmA_easyAxis_of_taylor {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hν' : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω)) {d : ℕ → ℝ → ℂ → ℂ}
    (h1 : ∀ D : ℕ, 2 ≤ D → EstP P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F D)
    (hh : ∀ D : ℕ, 2 ≤ D → DifferentiableOn ℂ (d D b) (offLines (Real.arcosh Δ) {x | Real.sin x = 0}))
    (h2 : ∀ D : ℕ, 2 ≤ D → EstDer P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F D (fun L => e.r * L) (d D b))
    (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, Real.sin x₀ ≠ 0 → RespCirc Δ z (D-1) x₀ fun b => d D b x₀) :
    (∑' j : ℕ, (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) = ν ∧
    (∀ i : Bool, target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl)) {Sum.inr i} = 0) ∧
    (target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl))).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ r L ω)) -
      ∫ q, f (zeta q) ∂(target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0) :=
  thmA_easyAxis_of_est P hΔ hl hT hz hν' e he r hr hν hF (secEst_easyAxis P hΔ (hl z) (hT z) h1 hh h2 h3)

/-- **(6.1), Δ = 1, from Section 3.2 and (3.19)**: the statement of `DPsi_isotropic_of_est` with the second line of (3.19)
(`RespLine`) at the real x₀ ≠ 0 in place of the boundary values Im d_D(x) = πf_D(x). -/
theorem DPsi_isotropic_of_taylor {b z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b))
    (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i)) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℝ → ℂ → ℂ} (h1 : ∀ D : ℕ, 2 ≤ D → EstP P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F D)
    (hh : ∀ D : ℕ, 2 ≤ D → DifferentiableOn ℂ (d D b) (offLines 1 {0}))
    (h2 : ∀ D : ℕ, 2 ≤ D → EstDer P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F D (fun L => e.r * L) (d D b))
    (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, x₀ ≠ 0 → RespLine z (D-1) x₀ fun b => d D b x₀) (j : ℕ) {x₁ x₂ : ℝ}
    (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ)
      (PsiO (e.h id (fun _ => 1) Complex.I L) (F L ω) (j+1) 1) ((x : ℂ) - ((j+3:ℕ)*1 : ℝ) * Complex.I) -
        -2 * T b (j+1) x|}) atTop (𝓝 0) := by
  obtain ⟨a1, a2⟩ := DPsi_isotropic_of_est P (hl b) (hT b) e he r hr hν hF (secEst_isotropic P hl hT h1 hh h2 h3) j hx
  simpa only [a1] using a2 ε hε

/-- **(6.1), Δ > 1, from Section 3.2 and (3.19)**: the statement of `DPsi_easyAxis_of_est` with the second line of (3.19)
(`RespCirc`) at the real x₀ ∉ πℤ in place of the boundary values Im d_D(x) = πf_D(x). -/
theorem DPsi_easyAxis_of_taylor {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b)) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω)) {d : ℕ → ℝ → ℂ → ℂ}
    (h1 : ∀ D : ℕ, 2 ≤ D → EstP P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F D)
    (hh : ∀ D : ℕ, 2 ≤ D → DifferentiableOn ℂ (d D b) (offLines (Real.arcosh Δ) {x | Real.sin x = 0}))
    (h2 : ∀ D : ℕ, 2 ≤ D → EstDer P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F D (fun L => e.r * L) (d D b))
    (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, Real.sin x₀ ≠ 0 → RespCirc Δ z (D-1) x₀ fun b => d D b x₀) (j : ℕ) {x₁ x₂ : ℝ}
    (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ)
      (PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (j+1) 1)
        ((x : ℂ) - ((j+3:ℕ)*Real.arcosh Δ : ℝ) * Complex.I) - -2 * T b (j+1) (x : Circ)|}) atTop (𝓝 0) := by
  obtain ⟨a1, a2⟩ := DPsi_easyAxis_of_est P hΔ (hl b) (hT b) e he r hr hν hF (secEst_easyAxis P hΔ hl hT h1 hh h2 h3) j hx
  simpa only [a1] using a2 ε hε

end Inv

#print axioms Column.RespLine.im_eq
#print axioms Column.RespCirc.im_eq
#print axioms Inv.secEst_isotropic
#print axioms Inv.secEst_easyAxis
#print axioms Inv.limitAB_isotropic_of_taylor
#print axioms Inv.limitAB_easyAxis_of_taylor
#print axioms Inv.thmA_isotropic_of_taylor
#print axioms Inv.thmA_easyAxis_of_taylor
#print axioms Inv.normalLine_iff
#print axioms Inv.normalCirc_iff
#print axioms Inv.momentum_isotropic
#print axioms Inv.momentum_easyAxis
#print axioms Inv.ID_isotropic
#print axioms Inv.ID_easyAxis
#print axioms Inv.DPsi_isotropic_of_taylor
#print axioms Inv.DPsi_easyAxis_of_taylor
end XXZ.AnnalsGibbs.TBA
end
