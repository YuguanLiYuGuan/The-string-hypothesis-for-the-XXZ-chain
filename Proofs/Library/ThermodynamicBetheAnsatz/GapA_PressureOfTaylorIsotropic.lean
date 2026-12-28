import AnnalsGibbs.ClaudeTBAProp43
import AnnalsGibbs.ClaudeTBAAxResp
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
From the Taylor coefficients at b = 0 to all real b for Δ ≥ 1 (01_introduction.tex:155-159, 07_thermal.tex:103-109, 128-133).
The functions h - h⁰, H and the pressure P = (s * h_1)(0) - b e_* of the integral equations are real analytic in b, the first two
in the uniform norm over all rows and rapidities.  Hence a real analytic function of b with the Taylor coefficients of P at b = 0
is P for every real b.  The same holds for the kernels f_{k+1} = s * (a_k - a_{k+2}) - 2 s * H_k.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

/-- Two real analytic functions on ℝ with the same derivatives of all orders at 0 are equal. -/
theorem eq_of_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E}
    (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (h : ∀ n, iteratedDeriv n f 0 = iteratedDeriv n g 0) : f = g := by
  refine hf.eq_of_eventuallyEq hg (z₀ := 0) ?_
  have hf0 := hf 0 (mem_univ _)
  have hg0 := hg 0 (mem_univ _)
  have h1 : analyticOrderAt (f - g) 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf0.sub hg0)).2 fun i _ => ?_
    rw [iteratedDeriv_sub hf0.contDiffAt hg0.contDiffAt, h i, sub_self]
  filter_upwards [analyticOrderAt_eq_top.1 h1] with x hx
  exact sub_eq_zero.1 hx

/-! ### The curves b ↦ h - h⁰ and b ↦ H -/

namespace Table
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  (D : Table Ω)

/-- h(l⁰ + u(β)) - h(l⁰) for complex β, as a bounded continuous function. -/
def cincr (β : ℂ) : Ω →ᵇ ℂ := .ofNormedAddCommGroup (D.incr (D.csol β)) (D.incr_cont (D.csol_cont β)) (‖β‖ * D.A)
  fun ω => (D.incr_le _ ω).trans ((D.csol_le β ω).trans (mul_le_mul_of_nonneg_left (D.a_le ω) (norm_nonneg _)))

theorem cincr_holomorphic : DifferentiableOn ℂ D.cincr D.domain := by
  refine differentiableOn_uniform D.isOpen_domain (fun z _ => ⟨(‖z‖ + 1) * D.A, ?_⟩) fun y β hβ => ?_
  · filter_upwards [ball_mem_nhds z one_pos] with w hw
    refine (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (mul_nonneg (norm_nonneg w) D.A_nonneg) _).trans ?_
    have := norm_sub_norm_le w z
    rw [mem_ball, dist_eq_norm] at hw
    exact mul_le_mul_of_nonneg_right (by linarith) D.A_nonneg
  · have hm : |((D.l0 y : ℂ) + D.csol β y).im| < Real.pi / 2 := by
      rw [Complex.add_im, Complex.ofReal_im, zero_add]
      exact (D.abs_im_csol_le β y).trans_lt hβ
    have h1 := (D.csol_holomorphic y β hβ).const_add (D.l0 y : ℂ)
    exact ((hasDerivAt_tsoft hm).differentiableAt.comp_differentiableWithinAt β h1).sub_const _

/-- h(l⁰ + u(β)) - h(l⁰) for real β. -/
def bincr (β : ℝ) : Ω →ᵇ ℝ := (Complex.reCLM.compLeftContinuousBounded Ω) (D.cincr β)

theorem bincr_apply (β : ℝ) (ω : Ω) : D.bincr β ω = D.rincr (D.sol β) ω := by
  change (D.incr (D.csol β) ω).re = _
  rw [incr, ← D.ofReal_sol, ← Complex.ofReal_add, tsoft_ofReal, ← Complex.ofReal_sub, Complex.ofReal_re, rincr]

theorem analytic_bincr : AnalyticOnNhd ℝ D.bincr univ := by
  intro b _
  have h1 : AnalyticAt ℂ D.cincr (b:ℂ) :=
    D.cincr_holomorphic.analyticAt (D.isOpen_domain.mem_nhds (D.ofReal_mem_domain b))
  have h2 : AnalyticAt ℝ (fun x : ℝ => D.cincr x) b :=
    (h1.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt b)
  exact ((Complex.reCLM.compLeftContinuousBounded Ω).analyticAt _).comp h2

/-- The derivative q T of h, as a bounded continuous function. -/
def bhole (β : ℝ) : Ω →ᵇ ℝ := deriv D.bincr β

theorem bhole_apply (β : ℝ) (ω : Ω) : D.bhole β ω = D.q β ω * D.dens β ω := by
  have h1 := hasDerivAt_eval (D.analytic_bincr β (mem_univ _)).differentiableAt.hasDerivAt ω
  have h2 := hasDerivAt_eval (D.hasDerivAt_sol β) ω
  have h3 : HasDerivAt (fun b => D.rincr (D.sol b) ω) (D.q β ω * D.dens β ω) β :=
    ((hasDerivAt_soft _).comp β (h2.const_add (D.l0 ω))).sub_const _
  exact h1.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun b => D.bincr_apply b ω))

theorem analytic_bhole : AnalyticOnNhd ℝ D.bhole univ := D.analytic_bincr.deriv

end Table

namespace Model
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (M : Model X μ)

/-- f ↦ (s * f_j)(x) on the bounded continuous functions of row and rapidity. -/
def evalCv (j : ℕ) (x : X) : ((ℕ × X) →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => M.S.cv (fun y => f (j, y)) x
      map_add' := fun f g => M.S.cv_add (HalfKernel.bm_row (Table.bm_of_bcf f) j)
        (HalfKernel.bm_row (Table.bm_of_bcf g) j) x
      map_smul' := fun c f => M.S.cv_mul_left c _ x } (1/2) fun f => by
        have hf := HalfKernel.bm_row (Table.bm_of_bcf f) j
        have h1 := M.S.cv_le hf (fun y => (le_abs_self _).trans (f.norm_coe_le_norm (j, y))) x
        have h2 := M.S.cv_le ((BM.const (-1:ℝ)).mul hf) (M := ‖f‖) (fun y => by
          have := (neg_abs_le (f (j, y)))
          have h3 := f.norm_coe_le_norm (j, y)
          rw [Real.norm_eq_abs] at h3
          linarith) x
        rw [M.S.cv_mul_left] at h2
        change |M.S.cv (fun y => f (j, y)) x| ≤ _
        rw [abs_le]
        constructor <;> linarith

theorem evalCv_apply (j : ℕ) (x : X) (f : (ℕ × X) →ᵇ ℝ) : M.evalCv j x f = M.S.cv (fun y => f (j, y)) x := rfl

/-- b ↦ h - h⁰ as a curve in the bounded functions on ℕ × X. -/
def η (z b : ℝ) : (ℕ × X) →ᵇ ℝ := (M.table z).bincr (M.β b)

/-- b ↦ H as a curve in the bounded functions on ℕ × X. -/
def χ (z b : ℝ) : (ℕ × X) →ᵇ ℝ := (M.table z).bhole (M.β b)

theorem η_apply (z b : ℝ) (n : ℕ) (x : X) : M.η z b (n+1, x) = M.h z b (n+1) x - soft (lref z (n+1)) := by
  unfold η
  rw [Table.bincr_apply]
  change soft (lΩ z (n+1, x) + _) - soft (lΩ z (n+1, x)) = _
  rw [lΩ_succ]; rfl

theorem χ_apply (z b : ℝ) (n : ℕ) (x : X) : M.χ z b (n+1, x) = M.H z b (n+1) x := by
  unfold χ
  rw [Table.bhole_apply, M.table_q]; rfl

/-- h - h⁰ is real analytic in b in the uniform norm over all rows and rapidities. -/
theorem analytic_η (z : ℝ) : AnalyticOnNhd ℝ (M.η z) univ :=
  (M.table z).analytic_bincr.comp M.analytic_β fun _ _ => mem_univ _

/-- H = qT is real analytic in b in the uniform norm over all rows and rapidities. -/
theorem analytic_χ (z : ℝ) : AnalyticOnNhd ℝ (M.χ z) univ :=
  (M.table z).analytic_bhole.comp M.analytic_β fun _ _ => mem_univ _

theorem analytic_cv_h (z : ℝ) (n : ℕ) (x : X) : AnalyticOnNhd ℝ (fun b => M.S.cv (M.h z b (n+1)) x) univ := by
  have e : (fun b => M.S.cv (M.h z b (n+1)) x) = fun b => M.evalCv (n+1) x (M.η z b) + soft (lref z (n+1)) / 2 := by
    funext b
    rw [evalCv_apply]
    simp only [η_apply]
    rw [M.S.cv_sub (M.h_bm z b (n+1)) (BM.const _), M.S.cv_const]; ring
  rw [e]
  exact ((M.evalCv (n+1) x).analyticOnNhd _ |>.comp (M.analytic_η z) fun _ _ => mem_univ _).add analyticOnNhd_const

theorem analytic_cv_H (z : ℝ) (n : ℕ) (x : X) : AnalyticOnNhd ℝ (fun b => M.S.cv (M.H z b (n+1)) x) univ := by
  have e : (fun b => M.S.cv (M.H z b (n+1)) x) = fun b => M.evalCv (n+1) x (M.χ z b) := by
    funext b
    rw [evalCv_apply]
    simp only [χ_apply]
  rw [e]
  exact (M.evalCv (n+1) x).analyticOnNhd _ |>.comp (M.analytic_χ z) fun _ _ => mem_univ _

/-- The pressure P = (s * h_1)(0) - b e_* of the integral equations is real analytic in b. -/
theorem analytic_P (z : ℝ) : AnalyticOnNhd ℝ (M.P z) univ :=
  (M.analytic_cv_h z 0 0).sub (analyticOnNhd_id.mul analyticOnNhd_const)

/-- f_{k+1}(x) = (s * (a_k - a_{k+2}) - 2 s * H_k)(x) is real analytic in b. -/
theorem analytic_fAx (z : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : X) : AnalyticOnNhd ℝ (fun b => M.fAx (M.H z b) k x) univ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  unfold fAx
  exact analyticOnNhd_const.sub (analyticOnNhd_const.mul (M.analytic_cv_H z n x))

/-! ### The passage from b = 0 to all real b -/

section Taylor
variable {z : ℝ} {l T : ℝ → ℕ → X → ℝ}

theorem pressure_eq {b : ℝ} {l : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l) :
    pressureTBA μ M.S.s M.a M.g b l = M.P z b := by
  unfold pressureTBA conv
  rw [← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution, P, eStar]
  congr 2
  ext x
  rw [M.nonlinear_unique hl le_rfl x]
  rfl

theorem holes_eq {b : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) {k : ℕ} (hk : 1 ≤ k) : holes l T k = M.H z b k := by
  funext x
  obtain ⟨e1, e2⟩ := M.solution_eq hl hT hk x
  rw [holes, e1, e2]; rfl

/-- The pressure of the solutions of (4.2), (4.4) is real analytic in b. -/
theorem pressure_analytic (hl : ∀ b, NonlinearTBA μ M.S.s M.g b z (l b)) :
    AnalyticOnNhd ℝ (fun b => pressureTBA μ M.S.s M.a M.g b (l b)) univ := by
  rw [show (fun b => pressureTBA μ M.S.s M.a M.g b (l b)) = M.P z from funext fun b => M.pressure_eq (hl b)]
  exact M.analytic_P z

theorem pressure_of_taylor (hl : ∀ b, NonlinearTBA μ M.S.s M.g b z (l b)) {p : ℝ → ℝ} (hp : AnalyticOnNhd ℝ p univ)
    (h : ∀ n, iteratedDeriv n p 0 = iteratedDeriv n (fun b => pressureTBA μ M.S.s M.a M.g b (l b)) 0) (b : ℝ) :
    p b = pressureTBA μ M.S.s M.a M.g b (l b) :=
  congrFun (eq_of_taylor hp (M.pressure_analytic hl) h) b

/-- f_{k+1} = s * (a_k - a_{k+2}) - 2 s * H_k at x₀, for a solution (l,T) of (4.2)-(4.4). -/
def fTBA (μ : Measure X) (s : X → ℝ) (a : ℕ → X → ℝ) (l T : ℕ → X → ℝ) (k : ℕ) (x₀ : X) : ℝ :=
  conv μ s (fun y => a k y - a (k+2) y) x₀ - 2 * conv μ s (holes l T k) x₀

theorem fTBA_eq {b : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) {k : ℕ} (hk : 1 ≤ k) (x₀ : X) :
    fTBA μ M.S.s M.a l T k x₀ = M.fAx (M.H z b) k x₀ := by
  unfold fTBA fAx conv
  rw [M.holes_eq hl hT hk, ← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution]

theorem response_analytic (hl : ∀ b, NonlinearTBA μ M.S.s M.g b z (l b))
    (hT : ∀ b, LinearTBA μ M.S.s (fun j x => fill (l b j x)) (T b)) {k : ℕ} (hk : 1 ≤ k) (x₀ : X) :
    AnalyticOnNhd ℝ (fun b => fTBA μ M.S.s M.a (l b) (T b) k x₀) univ := by
  rw [show (fun b => fTBA μ M.S.s M.a (l b) (T b) k x₀) = fun b => M.fAx (M.H z b) k x₀ from
    funext fun b => M.fTBA_eq (hl b) (hT b) hk x₀]
  exact M.analytic_fAx z hk x₀

theorem response_of_taylor (hl : ∀ b, NonlinearTBA μ M.S.s M.g b z (l b))
    (hT : ∀ b, LinearTBA μ M.S.s (fun j x => fill (l b j x)) (T b)) {k : ℕ} (hk : 1 ≤ k) (x₀ : X) {d : ℝ → ℂ}
    (hd : AnalyticOnNhd ℝ d univ)
    (h : ∀ n, iteratedDeriv n d 0 = iteratedDeriv n (fun b => ((π * fTBA μ M.S.s M.a (l b) (T b) k x₀ : ℝ) : ℂ) * Complex.I) 0)
    (b : ℝ) : d b = ((π * fTBA μ M.S.s M.a (l b) (T b) k x₀ : ℝ) : ℂ) * Complex.I := by
  have h1 := M.response_analytic hl hT hk x₀
  have h2 : AnalyticOnNhd ℝ (fun b => ((π * fTBA μ M.S.s M.a (l b) (T b) k x₀ : ℝ) : ℂ) * Complex.I) univ := fun b hb =>
    ((Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul (h1 b hb))).mul analyticAt_const
  exact congrFun (eq_of_taylor hd h2 h) b

end Taylor
end Model

/-- The kernels at Δ = 1: s(x) = 1/(4 cosh(πx/2)) and a_j(x) = j/[π(x²+j²)]. -/
theorem line_kernels : lineModel.S.s = (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2))) ∧
    lineModel.a = (fun (j : ℕ) (x : ℝ) => (j:ℝ) / (π * (x ^ 2 + (j:ℝ) ^ 2))) ∧ lineModel.g = 1 := ⟨funext sLine_one, rfl, rfl⟩

/-- **Equality for all real b from the Taylor coefficients at b = 0, Δ = 1** (01_introduction.tex:157-159,
07_thermal.tex:107-109).  Let l(b) be the solution of (4.2), (4.4) at the field z and P(b) = (s * h_1)(0) - b e_* its
pressure (4.8).  P is real analytic on ℝ, and every real analytic function p on ℝ with the derivatives of P at b = 0
equals P at every real b. -/
theorem pressure_of_taylor_isotropic {z : ℝ} {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) :
    AnalyticOnNhd ℝ (fun b => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b)) univ ∧
    ∀ p : ℝ → ℝ, AnalyticOnNhd ℝ p univ →
      (∀ n, iteratedDeriv n p 0 = iteratedDeriv n (fun b => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b)) 0) →
      ∀ b, p b = pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b) := by
  obtain ⟨hs, ha, hg⟩ := line_kernels
  rw [← hs, ← hg] at hl
  rw [← hs, ← ha, ← hg]
  exact ⟨lineModel.pressure_analytic hl, fun p hp h => lineModel.pressure_of_taylor hl hp h⟩

/-- **Equality for all real b from the Taylor coefficients at b = 0, Δ > 1**, with t = arcosh Δ and g = sinh t. -/
theorem pressure_of_taylor_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) :
    AnalyticOnNhd ℝ (fun b => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l b)) univ ∧
    ∀ p : ℝ → ℝ, AnalyticOnNhd ℝ p univ →
      (∀ n, iteratedDeriv n p 0 = iteratedDeriv n (fun b => pressureTBA volume (sCirc (Real.arcosh Δ))
        (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l b)) 0) →
      ∀ b, p b = pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
        (Real.sinh (Real.arcosh Δ)) b (l b) :=
  ⟨(circleModel Δ hΔ).pressure_analytic hl, fun _ hp h => (circleModel Δ hΔ).pressure_of_taylor hl hp h⟩

/-- **The kernel f_{k+1} for all real b, Δ = 1** (07_thermal.tex:128-133).  Let l(b), T(b) be the solutions of (4.2)-(4.4) at
the field z, and f_{k+1} = s*(a_k - a_{k+2}) - 2 s*H_k.  A real analytic function d on ℝ whose derivatives at b = 0 are those
of iπ f_{k+1}(x₀) equals iπ f_{k+1}(x₀) at every real b. -/
theorem response_of_taylor_isotropic {z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) (x₀ : ℝ) {d : ℝ → ℂ} (hd : AnalyticOnNhd ℝ d univ)
    (h : ∀ n, iteratedDeriv n d 0 = iteratedDeriv n (fun b =>
      ((π * Model.fTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) (l b) (T b) k x₀ : ℝ) : ℂ) * Complex.I) 0) (b : ℝ) :
    d b = ((π * Model.fTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) (l b) (T b) k x₀ : ℝ) : ℂ) * Complex.I := by
  obtain ⟨hs, ha, hg⟩ := line_kernels
  rw [← hs] at hT
  rw [← hs, ← hg] at hl
  rw [← hs, ← ha] at h ⊢
  exact lineModel.response_of_taylor hl hT hk x₀ hd h b

/-- **The kernel f_{k+1} for all real b, Δ > 1**, with t = arcosh Δ and g = sinh t. -/
theorem response_of_taylor_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) (x₀ : Circ) {d : ℝ → ℂ} (hd : AnalyticOnNhd ℝ d univ)
    (h : ∀ n, iteratedDeriv n d 0 = iteratedDeriv n (fun b => ((π * Model.fTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (l b) (T b) k x₀ : ℝ) : ℂ) * Complex.I) 0) (b : ℝ) :
    d b = ((π * Model.fTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (l b) (T b) k x₀ : ℝ) : ℂ) *
      Complex.I :=
  (circleModel Δ hΔ).response_of_taylor hl hT hk x₀ hd h b

#print axioms Table.analytic_bincr
#print axioms Model.analytic_χ
#print axioms pressure_of_taylor_isotropic
#print axioms pressure_of_taylor_easyAxis
#print axioms response_of_taylor_isotropic
#print axioms response_of_taylor_easyAxis
end XXZ.AnnalsGibbs.TBA
end
