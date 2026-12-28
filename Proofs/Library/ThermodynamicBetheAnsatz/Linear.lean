import AnnalsGibbs.ClaudeTBANonlinear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
The linear equation T = σ + K (q T) at the solution of the nonlinear one.

Differentiating the nonlinear equation in β shows that ∂u/∂β is a bounded
solution, and comparison shows that there is only one.  So T is analytic in β
in the uniform norm because it is the derivative of an analytic function.
The Neumann series Σ (K q)ⁿ σ = T and the bound |G K (1-q)| ≤ 1 are recorded
because the identification of the spin trace uses them.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Table
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  (D : Table Ω)

/-- q = h'(l) at l = l⁰ + u(β). -/
def q (β : ℝ) (ω : Ω) : ℝ := fill (D.l0 ω + D.sol β ω)

theorem q_pos (β : ℝ) (ω : Ω) : 0 < D.q β ω := fill_pos _
theorem q_lt_one (β : ℝ) (ω : Ω) : D.q β ω < 1 := fill_lt_one _

theorem q_cont (β : ℝ) : Continuous (D.q β) :=
  continuous_fill.comp (D.l0_cont.add (D.sol β).continuous)

theorem q_bm (β : ℝ) : BM (D.q β) :=
  ⟨(D.q_cont β).measurable, 1, fun ω => by
    rw [Real.norm_of_nonneg (D.q_pos β ω).le]; exact (D.q_lt_one β ω).le⟩

/-- The derivative of the solution, as a bounded continuous function. -/
def dens (β : ℝ) : Ω →ᵇ ℝ := deriv D.sol β

theorem hasDerivAt_sol (β : ℝ) : HasDerivAt D.sol (D.dens β) β :=
  (D.analytic_sol β (mem_univ _)).differentiableAt.hasDerivAt

theorem analytic_dens : AnalyticOnNhd ℝ D.dens univ := D.analytic_sol.deriv

theorem abs_dens_le (β : ℝ) (ω : Ω) : |D.dens β ω| ≤ D.a ω := by
  have h := hasDerivAt_eval (D.hasDerivAt_sol β) ω
  have hl : LipschitzWith (Real.toNNReal (D.a ω)) fun b => D.sol b ω :=
    LipschitzWith.of_dist_le_mul fun b b' => by
      rw [Real.coe_toNNReal _ (D.a_nonneg ω), Real.dist_eq, Real.dist_eq, mul_comm]
      exact D.abs_sol_sub_le b b' ω
  have := norm_deriv_le_of_lipschitz (x₀ := β) hl
  rwa [h.deriv, Real.coe_toNNReal _ (D.a_nonneg ω)] at this

/-- The derivative solves the linear equation. -/
theorem dens_eq (β : ℝ) (ω : Ω) :
    D.dens β ω = D.σ ω + ∫ y, D.q β y * D.dens β y ∂D.κ ω := by
  have h1 := hasDerivAt_eval (D.hasDerivAt_sol β) ω
  have hF := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := D.κ ω) (x₀ := β)
    (F := fun b y => D.rincr (D.sol b) y) (F' := fun b y => D.q b y * D.dens b y)
    (bound := fun _ => D.A) univ_mem
    (Eventually.of_forall fun b => (D.rincr_bm (bm_of_bcf _)).meas.aestronglyMeasurable)
    ((D.rincr_bm (bm_of_bcf _)).integrable _)
    ((D.q_cont β).mul (D.dens β).continuous).measurable.aestronglyMeasurable
    (Eventually.of_forall fun y b _ => by
      rw [norm_mul, Real.norm_of_nonneg (D.q_pos b y).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (D.q_lt_one b y).le).trans
        ((D.abs_dens_le b y).trans (D.a_le y)))
    (integrable_const _)
    (Eventually.of_forall fun y b _ => by
      have h := hasDerivAt_eval (D.hasDerivAt_sol b) y
      exact ((hasDerivAt_soft _).comp b (h.const_add (D.l0 y))).sub_const _)).2
  have h2 : HasDerivAt (fun b => D.sol b ω)
      (D.σ ω + ∫ y, D.q β y * D.dens β y ∂D.κ ω) β := by
    have := ((hasDerivAt_id β).mul_const (D.σ ω)).add hF
    rw [one_mul] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun b => D.sol_eq b ω)
  exact h1.unique h2

/-- Uniqueness of bounded solutions, for any weight with values in [0,1]. -/
theorem linear_unique {q : Ω → ℝ} (hq : BM q) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1)
    {f T T' : Ω → ℝ} (hT : BM T) (hT' : BM T')
    (h : ∀ ω, T ω = f ω + ∫ y, q y * T y ∂D.κ ω)
    (h' : ∀ ω, T' ω = f ω + ∫ y, q y * T' y ∂D.κ ω) : T = T' := by
  refine eq_of_norm_le D.absorbs hT hT' fun ω => ?_
  have he : T ω - T' ω = ∫ y, q y * (T y - T' y) ∂D.κ ω := by
    simp only [mul_sub]
    rw [integral_sub ((hq.mul hT).integrable _) ((hq.mul hT').integrable _), h ω, h' ω]
    ring
  rw [he]
  refine (norm_integral_le_integral_norm _).trans
    (kernel_mono (κ := D.κ) (hq.mul (hT.sub hT')).norm (hT.sub hT').norm (fun y => ?_) ω)
  rw [norm_mul, Real.norm_of_nonneg (hq0 y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hq1 y)

theorem dens_unique {β : ℝ} {T : Ω → ℝ} (hT : BM T)
    (h : ∀ ω, T ω = D.σ ω + ∫ y, D.q β y * T y ∂D.κ ω) : T = D.dens β :=
  D.linear_unique (D.q_bm β) (fun y => (D.q_pos β y).le) (fun y => (D.q_lt_one β y).le) hT
    (bm_of_bcf _) h (D.dens_eq β)

theorem dens_nonneg (β : ℝ) (ω : Ω) : 0 ≤ D.dens β ω := by
  have hT := bm_of_bcf (D.dens β)
  have h := nonpos_of_le D.absorbs (v := fun ω => 0 - D.dens β ω) ((BM.const (0:ℝ)).sub hT)
    (fun ω => ?_) ω
  · linarith
  have h1 : 0 - D.dens β ω ≤ ∫ y, D.q β y * (0 - D.dens β y) ∂D.κ ω := by
    have : ∫ y, D.q β y * (0 - D.dens β y) ∂D.κ ω = -∫ y, D.q β y * D.dens β y ∂D.κ ω := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [this]
    linarith [D.dens_eq β ω, D.σ_nonneg ω]
  refine h1.trans (kernel_mono (κ := D.κ) ((D.q_bm β).mul ((BM.const (0:ℝ)).sub hT))
    ((BM.const (0:ℝ)).sub hT).max_zero (fun y => ?_) ω)
  refine (mul_le_mul_of_nonneg_left (le_max_left _ 0) (D.q_pos β y).le).trans ?_
  exact mul_le_of_le_one_left (le_max_right _ _) (D.q_lt_one β y).le

theorem dens_le (β : ℝ) (ω : Ω) : D.dens β ω ≤ D.a ω :=
  (le_abs_self _).trans (D.abs_dens_le β ω)

/-- G σ = T, the Neumann series on the one input that is needed. -/
theorem hasSum_dens (β : ℝ) (ω : Ω) :
    HasSum (fun n => iter D.κ (D.q β) D.σ n ω) (D.dens β ω) :=
  hasSum_iter D.absorbs (D.q_bm β) (fun y => (D.q_pos β y).le) (fun y => (D.q_lt_one β y).le)
    (bm_of_bcf _) (D.dens_nonneg β) D.hσ D.σ_nonneg (D.dens_eq β) ω

/-- |G K ((1-q) f)| ≤ sup |f|: the series converges absolutely and is bounded. -/
theorem defect_le (β : ℝ) (ω : Ω) :
    Summable (fun n => iter D.κ (D.q β) (fun ω => ∫ y, (1 - D.q β y) ∂D.κ ω) n ω) ∧
      ∑' n, iter D.κ (D.q β) (fun ω => ∫ y, (1 - D.q β y) ∂D.κ ω) n ω ≤ 1 :=
  sum_iter_defect_le D.absorbs (D.q_bm β) (fun y => (D.q_pos β y).le)
    (fun y => (D.q_lt_one β y).le) ω

/-- A symmetry of the kernel and of the data is a symmetry of the solutions. -/
theorem sol_symm {R : Ω → Ω} (hR : Measurable R) (hκ : ∀ ω, D.κ (R ω) = (D.κ ω).map R)
    (hσ : ∀ ω, D.σ (R ω) = D.σ ω) (hl : ∀ ω, D.l0 (R ω) = D.l0 ω) (β : ℝ) (ω : Ω) :
    D.sol β (R ω) = D.sol β ω := by
  have hs := bm_of_bcf (D.sol β)
  have hb : BM fun ω => D.sol β (R ω) := ⟨hs.meas.comp hR, ‖D.sol β‖, fun ω =>
    (D.sol β).norm_coe_le_norm _⟩
  refine congrFun (D.sol_unique (β := β) hb fun ω => ?_) ω
  rw [D.sol_eq β (R ω), hσ, hκ, integral_map hR.aemeasurable
    (D.rincr_bm hs).meas.aestronglyMeasurable]
  simp only [rincr, hl]

theorem dens_symm {R : Ω → Ω} (hR : Measurable R) (hκ : ∀ ω, D.κ (R ω) = (D.κ ω).map R)
    (hσ : ∀ ω, D.σ (R ω) = D.σ ω) (hl : ∀ ω, D.l0 (R ω) = D.l0 ω) (β : ℝ) (ω : Ω) :
    D.dens β (R ω) = D.dens β ω := by
  have h1 := hasDerivAt_eval (D.hasDerivAt_sol β) (R ω)
  have h2 := hasDerivAt_eval (D.hasDerivAt_sol β) ω
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun b => ?_))
  exact D.sol_symm hR hκ hσ hl b ω

#print axioms analytic_dens
#print axioms dens_eq
#print axioms dens_unique
#print axioms dens_nonneg
#print axioms hasSum_dens
#print axioms defect_le
#print axioms sol_symm
end XXZ.AnnalsGibbs.TBA.Table
end
