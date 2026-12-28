import AnnalsGibbs.ClaudeTBAGapA12

/-!
The complex increment of l as the fixed point of an analytic contraction (06_hyperbolic.tex:58-64).

For real b and small complex δ the map Φ(δ, v) = 4πg δ T + G 𝒦 R(v), R(v) = log(1+e^{l+v}) - h - q v, takes a ball of the bounded
continuous complex functions of row and rapidity into itself and contracts distances by the factor 1/2.  The radius of the ball
and the bound for δ do not depend on b.  The map is complex differentiable in (δ, v).  Its fixed point solves (4.2) at b + δ
and is the increment l(b+δ) - l(b).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

theorem upC_mono {r s : ℝ} (h0 : 0 ≤ r) (h : r ≤ s) (hs : s < π/2) : upC r ≤ upC s := by
  have h1 := lowC_pos (h0.trans h) hs
  have h2 : lowC s ≤ lowC r := mul_le_mul (Real.exp_le_exp.2 (neg_le_neg h))
    (Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs⟩).le (Real.exp_pos _).le
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 h) (pow_pos h1 2) (pow_le_pow_left₀ h1.le h2 2)

theorem one_le_upC {r : ℝ} (h0 : 0 ≤ r) (hr : r < π/2) : 1 ≤ upC r := by
  have h1 : lowC 0 = 1 := by unfold lowC; simp
  have h2 : upC 0 = 1 := by unfold upC; rw [h1]; simp
  exact h2.ge.trans (upC_mono le_rfl h0 hr)

namespace Table
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (D : Table Ω)

/-- T as a complex function. -/
def cdens (β : ℝ) : Ω →ᵇ ℂ :=
  .ofNormedAddCommGroup (fun y => (D.dens β y : ℂ)) (Complex.continuous_ofReal.comp (D.dens β).continuous) D.A fun y => by
    rw [Complex.norm_real]; exact (D.abs_dens_le β y).trans (D.a_le y)

theorem cdens_le (β : ℝ) : ‖D.cdens β‖ ≤ D.A :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ D.A_nonneg fun y => by
    rw [Complex.norm_real]; exact (D.abs_dens_le β y).trans (D.a_le y)

/-- Φ(δ, v) = δ T + G κ R(v). -/
def incMap (β : ℝ) (p : ℂ × (Ω →ᵇ ℂ)) : Ω →ᵇ ℂ := p.1 • D.cdens β + D.defOp β (D.nem β p.2)

theorem incMap_apply (β : ℝ) (δ : ℂ) (v : Ω →ᵇ ℂ) (ω : Ω) :
    D.incMap β (δ, v) ω = δ * D.dens β ω + D.dsum β (D.nem β v) ω := rfl

theorem incMap_diff {r : ℝ} (hr : r < π/2) (β : ℝ) : DifferentiableOn ℂ (D.incMap β) (univ ×ˢ ball 0 r) := by
  intro p hp
  have h1 := (D.hasFDerivAt_nem hr β (mem_ball_zero_iff.1 hp.2)).differentiableAt.comp p differentiableAt_snd
  have h2 := (D.defOp β).differentiableAt.comp p h1
  exact ((differentiableAt_fst.smul_const (D.cdens β)).add h2).differentiableWithinAt

theorem cdens_eq (β : ℝ) (ω : Ω) :
    (D.dens β ω : ℂ) = D.σ ω + ∫ y, (D.q β y : ℂ) * (D.dens β y : ℂ) ∂D.κ ω := by
  have h := congrArg (fun a : ℝ => (a : ℂ)) (D.dens_eq β ω)
  simp only [Complex.ofReal_add] at h
  rw [h, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]

theorem rest_int {r : ℝ} (hr : r < π/2) (β : ℝ) {v : Ω →ᵇ ℂ} (hv : ‖v‖ ≤ r) (y : Ω) :
    ((1 - D.q β y : ℝ) : ℂ) * D.nem β v y = rest (D.l0 y + D.sol β y) (v y) := by
  rw [D.nem_apply hr β hv, mul_div_cancel₀ _ (D.dq_ne β y)]

theorem rest_bm {r : ℝ} (hr : r < π/2) (β : ℝ) {v : Ω →ᵇ ℂ} (hv : ‖v‖ ≤ r) :
    BM fun y => rest (D.l0 y + D.sol β y) (v y) := by
  have h := ((BM.const (1:ℝ)).sub (D.q_bm β)).toComplex.mul (bm_of_cbcf (D.nem β v))
  rwa [show (fun y => ((1 - D.q β y : ℝ) : ℂ) * D.nem β v y) = _ from funext (D.rest_int hr β hv)] at h

/-- W = Φ(δ, v) solves W = δσ + κR(v) + κ(q W). -/
theorem incMap_eq {r : ℝ} (hr : r < π/2) (β : ℝ) (δ : ℂ) {v : Ω →ᵇ ℂ} (hv : ‖v‖ ≤ r) (ω : Ω) : D.incMap β (δ, v) ω =
    δ * D.σ ω + (∫ y, rest (D.l0 y + D.sol β y) (v y) ∂D.κ ω) + ∫ y, (D.q β y : ℂ) * D.incMap β (δ, v) y ∂D.κ ω := by
  have hq := (D.q_bm β).toComplex
  have h1 := D.dsum_eq β (bm_of_cbcf (D.nem β v)) ω
  simp only [D.rest_int hr β hv] at h1
  have h2 : ∫ y, (D.q β y : ℂ) * D.incMap β (δ, v) y ∂D.κ ω =
      δ * (∫ y, (D.q β y : ℂ) * (D.dens β y : ℂ) ∂D.κ ω) + ∫ y, (D.q β y : ℂ) * D.dsum β (D.nem β v) y ∂D.κ ω := by
    rw [← integral_const_mul, ← integral_add (((BM.const δ).mul (hq.mul (bm_of_bcf (D.dens β)).toComplex)).integrable _)
      ((hq.mul (D.dsum_bm β (bm_of_cbcf (D.nem β v)))).integrable _)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [incMap_apply]; ring
  rw [h2, incMap_apply, h1, D.cdens_eq β ω]
  ring

/-- **Applying I - κq recovers the equation for the increment** (06_hyperbolic.tex:63-64): v = Φ(δ, v) exactly if
v = δσ + κ(log(1+e^{l+v}) - log(1+e^l)). -/
theorem incMap_fix {r : ℝ} (hr : r < π/2) (β : ℝ) (δ : ℂ) {v : Ω →ᵇ ℂ} (hv : ‖v‖ ≤ r) : D.incMap β (δ, v) = v ↔
    ∀ ω, v ω = δ * D.σ ω + ∫ y, (csoft ((D.l0 y + D.sol β y : ℝ) + v y) - soft (D.l0 y + D.sol β y)) ∂D.κ ω := by
  have hq := (D.q_bm β).toComplex
  have hR := D.rest_bm hr β hv
  have hvb := bm_of_cbcf v
  have h1 : ∀ ω, ∫ y, (csoft ((D.l0 y + D.sol β y : ℝ) + v y) - soft (D.l0 y + D.sol β y)) ∂D.κ ω =
      (∫ y, rest (D.l0 y + D.sol β y) (v y) ∂D.κ ω) + ∫ y, (D.q β y : ℂ) * v y ∂D.κ ω := by
    intro ω
    rw [← integral_add (hR.integrable _) ((hq.mul hvb).integrable _)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    unfold rest q
    ring
  constructor
  · intro h ω
    have h2 := D.incMap_eq hr β δ hv ω
    rw [h] at h2
    rw [h1, ← add_assoc]
    exact h2
  · intro h
    have hw := bm_of_cbcf (D.incMap β (δ, v))
    refine DFunLike.coe_injective (eq_of_norm_le D.absorbs hw hvb fun ω => ?_)
    have h2 : D.incMap β (δ, v) ω - v ω = ∫ y, (D.q β y : ℂ) * (D.incMap β (δ, v) y - v y) ∂D.κ ω := by
      have h3 : ∫ y, (D.q β y : ℂ) * (D.incMap β (δ, v) y - v y) ∂D.κ ω =
          (∫ y, (D.q β y : ℂ) * D.incMap β (δ, v) y ∂D.κ ω) - ∫ y, (D.q β y : ℂ) * v y ∂D.κ ω := by
        rw [← integral_sub ((hq.mul hw).integrable _) ((hq.mul hvb).integrable _)]
        exact integral_congr_ae (Eventually.of_forall fun y => mul_sub _ _ _)
      have h4 := D.incMap_eq hr β δ hv ω
      have h5 := h ω
      rw [h1] at h5
      rw [h3]
      linear_combination h4 - h5
    rw [h2]
    refine (norm_integral_le_integral_norm _).trans (kernel_mono (κ := D.κ) (hq.mul (hw.sub hvb)).norm (hw.sub hvb).norm
      (fun y => ?_) ω)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.q_pos β y).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.q_lt_one β y).le

/-- The increment u(β+δ) - u(β) solves this equation as long as it is smaller than π/2. -/
theorem increment_sol {r : ℝ} (hr : r < π/2) (β : ℝ) (δ : ℂ) (hv : ‖D.cbsol (β + δ) - D.cbsol β‖ ≤ r) (ω : Ω) :
    (D.cbsol (β + δ) - D.cbsol β) ω = δ * D.σ ω + ∫ y, (csoft ((D.l0 y + D.sol β y : ℝ) + (D.cbsol (β + δ) - D.cbsol β) y) -
      soft (D.l0 y + D.sol β y)) ∂D.κ ω := by
  have h1 : D.cbsol (β + δ) ω = (β + δ) * D.σ ω + ∫ y, D.incr (D.csol (β + δ)) y ∂D.κ ω := D.csol_eq (β + δ) ω
  have h2 : D.cbsol β ω = β * D.σ ω + ∫ y, D.incr (D.csol β) y ∂D.κ ω := D.csol_eq β ω
  have h3 : ∫ y, (csoft ((D.l0 y + D.sol β y : ℝ) + (D.cbsol (β + δ) - D.cbsol β) y) - soft (D.l0 y + D.sol β y)) ∂D.κ ω =
      (∫ y, D.incr (D.csol (β + δ)) y ∂D.κ ω) - ∫ y, D.incr (D.csol β) y ∂D.κ ω := by
    rw [← integral_sub ((D.incr_bm (D.csol_bm _)).integrable _) ((D.incr_bm (D.csol_bm _)).integrable _)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    have h4 := mem_strip_of_norm hr (D.l0 y + D.sol β y) (((D.cbsol (β + δ) - D.cbsol β).norm_coe_le_norm y).trans hv)
    have h5 : ((D.l0 y + D.sol β y : ℝ) : ℂ) + (D.cbsol (β + δ) - D.cbsol β) y = D.l0 y + D.csol (β + δ) y := by
      change _ + (D.csol (β + δ) y - D.csol β y) = _
      rw [Complex.ofReal_add, D.ofReal_sol]; ring
    rw [← tsoft_of_mem h4, h5]
    unfold incr
    rw [show (D.l0 y : ℂ) + D.csol β y = ((D.l0 y + D.sol β y : ℝ) : ℂ) by rw [Complex.ofReal_add, D.ofReal_sol], tsoft_ofReal]
    ring
  rw [h3]
  change D.cbsol (β + δ) ω - D.cbsol β ω = _
  rw [h1, h2]
  ring

/-- **The contraction** (06_hyperbolic.tex:61-63).  There are r in (0, π/2) and ε > 0 such that for all real β the map
Φ(δ, ·) takes the ball of radius r into itself if |δ| ≤ ε, contracts distances on it by the factor 1/2, and has there the only
fixed point u(β+δ) - u(β). -/
theorem inc_contraction : ∃ r ε : ℝ, 0 < r ∧ r < π/2 ∧ 0 < ε ∧ ∀ β : ℝ,
    (∀ δ : ℂ, ‖δ‖ ≤ ε → ∀ v, ‖v‖ ≤ r → ‖D.incMap β (δ, v)‖ ≤ r) ∧
    (∀ (δ : ℂ) v w, ‖v‖ ≤ r → ‖w‖ ≤ r → ‖D.incMap β (δ, v) - D.incMap β (δ, w)‖ ≤ 1/2 * ‖v - w‖) ∧
    ∀ δ : ℂ, ‖δ‖ ≤ ε → ∀ v, ‖v‖ ≤ r → (D.incMap β (δ, v) = v ↔ v = D.cbsol (β + δ) - D.cbsol β) := by
  have h1 : (1/2:ℝ) < π/2 := by linarith [Real.one_le_pi_div_two]
  set C := upC (1/2)
  have hC : 1 ≤ C := one_le_upC (by norm_num) h1
  have hA := D.A_nonneg
  set r : ℝ := 1 / (2 * C)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1/2 := by
    refine (div_le_div_iff₀ (by positivity) (by norm_num)).2 ?_
    linarith
  have hr : r < π/2 := hr1.trans_lt h1
  have hCr : C * r = 1/2 := by simp only [r]; field_simp
  have hU : upC r ≤ C := upC_mono hr0.le hr1 h1
  have hε : 0 < r / (2 * (D.A + 1)) := by positivity
  have hinc : ∀ δ : ℂ, ‖δ‖ ≤ r / (2 * (D.A + 1)) → ‖δ‖ * D.A ≤ r / 2 := by
    intro δ hδ
    have h2 := (le_div_iff₀ (by positivity)).1 hδ
    nlinarith [norm_nonneg δ]
  have hlip : ∀ (β : ℝ) (δ : ℂ) v w, ‖v‖ ≤ r → ‖w‖ ≤ r → ‖D.incMap β (δ, v) - D.incMap β (δ, w)‖ ≤ 1/2 * ‖v - w‖ := by
    intro β δ v w hv hw
    have e : D.incMap β (δ, v) - D.incMap β (δ, w) = D.defOp β (D.nem β v - D.nem β w) := by
      rw [map_sub]; exact add_sub_add_left_eq_sub _ _ _
    rw [e]
    refine ((D.defOp_le β _).trans (D.nem_sub_le hr β hv hw)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right hU hr0.le).trans hCr.le
  refine ⟨r, r / (2 * (D.A + 1)), hr0, hr, hε, fun β => ⟨fun δ hδ v hv => ?_, hlip β, fun δ hδ v hv => ?_⟩⟩
  · refine (norm_add_le _ _).trans ?_
    have h2 : ‖δ • D.cdens β‖ ≤ r / 2 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (D.cdens_le β) (norm_nonneg _)).trans (hinc δ hδ)
    have h3 : ‖D.defOp β (D.nem β v)‖ ≤ r / 2 := by
      refine ((D.defOp_le β _).trans (D.nem_le hr β hv)).trans ?_
      calc upC r * ‖v‖ ^ 2 ≤ C * r ^ 2 := mul_le_mul hU (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by linarith)
        _ = C * r * r := by ring
        _ = r / 2 := by rw [hCr]; ring
    linarith
  · have hs : ‖D.cbsol (β + δ) - D.cbsol β‖ ≤ r := by
      refine (BoundedContinuousFunction.norm_le hr0.le).2 fun ω => ?_
      have h2 := D.csol_sub_le (β + δ) β ω
      rw [add_sub_cancel_left] at h2
      refine h2.trans ((mul_le_mul_of_nonneg_left (D.a_le ω) (norm_nonneg _)).trans ((hinc δ hδ).trans (by linarith)))
    have h3 := (D.incMap_fix hr β δ hs).2 (D.increment_sol hr β δ hs)
    constructor
    · intro h
      have h4 := hlip β δ v _ hv hs
      rw [h, h3] at h4
      have h5 : ‖v - (D.cbsol (β + δ) - D.cbsol β)‖ ≤ 0 := by linarith
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)
    · intro h
      rw [h]; exact h3

end Table

/-! ### The rows of the paper -/

section Rows
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The operator h ↦ 𝒦(q h) on complex functions of row and rapidity. -/
def KqOpC (μ : Measure X) (s : X → ℝ) (q : ℕ → X → ℝ) (h : ℕ → X → ℂ) : ℕ → X → ℂ :=
  Column.KOpC μ s fun i y => (q i y : ℂ) * h i y

/-- Integration against the kernel on ℕ × X is the operator 𝒦 in the rows j ≥ 1, for bounded complex functions. -/
theorem HalfKernel.walk_rowC (S : HalfKernel X μ) {F : ℕ × X → ℂ} (hF : BM F) {h : ℕ → X → ℂ}
    (hh : ∀ i, 1 ≤ i → ∀ y, F (i, y) = h i y) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    ∫ p, F p ∂S.walk (j, x) = Column.KOpC μ S.s h j x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [Column.KOpC_eq]
  cases n with
  | zero =>
    rw [S.integral_walk_one hF.meas]
    simp only [zero_add, ite_true, hh 2 (by omega)]
  | succ n =>
    have e : ¬ (n + 1 + 1 = 1) := by omega
    rw [S.integral_walk_succ_bm hF]
    simp only [e, ite_false, Nat.add_sub_cancel, hh (n+1) (by omega), hh (n+3) (by omega)]
    have h1 := HalfKernel.bm_row hF (n+1)
    have h3 := HalfKernel.bm_row hF (n+3)
    simp only [hh (n+1) (by omega), hh (n+3) (by omega)] at h1 h3
    exact (integral_add ((HalfKernel.bm_sub_left h1 x).integrable _) ((HalfKernel.bm_sub_left h3 x).integrable _)).symm

namespace Model
variable (M : Model X μ)

theorem table_q' (z b : ℝ) {i : ℕ} (hi : 1 ≤ i) (y : X) : (M.table z).q (M.β b) (i, y) = M.q z b i y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact M.table_q z b m y

theorem table_l (z b : ℝ) {i : ℕ} (hi : 1 ≤ i) (y : X) :
    (M.table z).l0 (i, y) + (M.table z).sol (M.β b) (i, y) = M.l z b i y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  unfold l
  rw [show (M.table z).l0 (m+1, y) = lref z (m+1) from lΩ_succ z m y]

/-- The terms of the series for G 𝒦 (1-q)F in the rows j ≥ 1. -/
theorem dterm_row (z b : ℝ) {F : ℕ × X → ℂ} (hF : BM F) {f : ℕ → X → ℂ}
    (hf : ∀ i, 1 ≤ i → ∀ y, ((1 - (M.table z).q (M.β b) (i, y) : ℝ) : ℂ) * F (i, y) = f i y) (n : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (x : X) : (M.table z).dterm (M.β b) F n (j, x) = (KqOpC μ M.S.s (M.q z b))^[n] (Column.KOpC μ M.S.s f) j x := by
  obtain ⟨C, hC⟩ := hF.bdd
  have hq := (M.table z).q_bm (M.β b)
  induction n generalizing j x with
  | zero => exact M.S.walk_rowC (((BM.const (1:ℝ)).sub hq).toComplex.mul hF) hf hj x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine M.S.walk_rowC (F := fun y => ((M.table z).q (M.β b) y : ℂ) * (M.table z).dterm (M.β b) F n y)
      (hq.toComplex.mul ((M.table z).dterm_spec (M.β b) hF hC n).1) (fun i hi y => ?_) hj x
    rw [ih hi, M.table_q' z b hi]

theorem csol_row_zero (z : ℝ) (β : ℂ) (x : X) : (M.table z).csol β (0, x) = 0 := by
  rw [Table.csol_eq]
  unfold Table.step
  have h1 : (M.table z).σ (0, x) = 0 := M.σΩ_zero x
  have h2 : ∫ p, (M.table z).incr ((M.table z).csol β) p ∂(M.table z).κ (0, x) = 0 := M.S.integral_walk_zero x
  rw [h1, h2]
  simp

/-- **v = 4πg δ T + G 𝒦 R(v) is an analytic contraction** (06_hyperbolic.tex:58-64) with R(v) = log(1+e^{l+v}) - h - q v, on the
bounded continuous complex functions v of row and rapidity.  There are r in (0, π/2) and ε > 0, the same for all real b, such
that the map Φ(δ, v), given in the rows j ≥ 1 by this formula with the convergent series G = Σ (𝒦q)ⁿ applied to 𝒦R(v), is complex
differentiable for |v| < r, and for |δ| ≤ ε takes the ball |v| ≤ r into itself and contracts distances by the factor 1/2.  Its
fixed points are the solutions of v = 4πg δ e₁s + 𝒦(log(1+e^{l+v}) - h), the equation (4.2) at b + δ for l + v.  The only one in
the ball is l(b+δ) - l(b). -/
theorem increment_contraction (z : ℝ) : ∃ r ε : ℝ, 0 < r ∧ r < π/2 ∧ 0 < ε ∧ ∀ b : ℝ,
    ∃ Φ : ℂ × ((ℕ × X) →ᵇ ℂ) → ((ℕ × X) →ᵇ ℂ), DifferentiableOn ℂ Φ (univ ×ˢ ball 0 r) ∧
      (∀ (δ : ℂ) v, ‖v‖ ≤ r → (∀ x, Φ (δ, v) (0, x) = 0) ∧ ∀ j, 1 ≤ j → ∀ x,
        HasSum (fun n => (KqOpC μ M.S.s (M.q z b))^[n] (Column.KOpC μ M.S.s fun i y =>
            Complex.log (1 + Complex.exp (M.l z b i y + v (i, y))) - M.h z b i y - M.q z b i y * v (i, y)) j x)
          (Φ (δ, v) (j, x) - 4 * π * M.g * δ * M.T z b j x)) ∧
      (∀ δ : ℂ, ‖δ‖ ≤ ε → ∀ v, ‖v‖ ≤ r → ‖Φ (δ, v)‖ ≤ r) ∧
      (∀ (δ : ℂ) v w, ‖v‖ ≤ r → ‖w‖ ≤ r → ‖Φ (δ, v) - Φ (δ, w)‖ ≤ 1/2 * ‖v - w‖) ∧
      (∀ (δ : ℂ) v, ‖v‖ ≤ r → (Φ (δ, v) = v ↔ (∀ x, v (0, x) = 0) ∧ ∀ j, 1 ≤ j → ∀ x,
        v (j, x) = 4 * π * M.g * δ * (src M.S.s j x : ℝ) + Column.KOpC μ M.S.s (fun i y =>
          Complex.log (1 + Complex.exp (M.l z b i y + v (i, y))) - M.h z b i y) j x)) ∧
      ∀ δ : ℂ, ‖δ‖ ≤ ε → ∀ v, ‖v‖ ≤ r → (Φ (δ, v) = v ↔ (∀ x, v (0, x) = 0) ∧ ∀ j, 1 ≤ j → ∀ x,
        v (j, x) = M.lC z (b + δ) j x - M.l z b j x) := by
  set D := M.table z
  have hg : 0 < 4 * π * M.g := mul_pos (by positivity) M.g_pos
  obtain ⟨r, ε, hr0, hr, hε, h⟩ := D.inc_contraction
  have hn : ∀ δ : ℂ, ‖δ‖ ≤ ε / (4 * π * M.g) → ‖4 * π * M.g * δ‖ ≤ ε := by
    intro δ hδ
    have h1 := (le_div_iff₀ hg).1 hδ
    rw [show (4 * π * M.g * δ : ℂ) = ((4 * π * M.g : ℝ) : ℂ) * δ by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hg.le]
    linarith
  refine ⟨r, ε / (4 * π * M.g), hr0, hr, by positivity, fun b => ⟨fun p => D.incMap (M.β b) (4 * π * M.g * p.1, p.2), ?_, ?_,
    fun δ hδ v hv => (h (M.β b)).1 _ (hn δ hδ) v hv, fun δ v w hv hw => (h (M.β b)).2.1 _ v w hv hw, ?_, ?_⟩⟩
  · exact (D.incMap_diff hr (M.β b)).comp
      (((differentiable_fst.const_mul (4 * π * M.g : ℂ)).prodMk differentiable_snd).differentiableOn)
      fun p hp => ⟨mem_univ _, hp.2⟩
  · intro δ v hv
    have hF := Table.bm_of_cbcf (D.nem (M.β b) v)
    constructor
    · intro x
      have h1 : D.dens (M.β b) (0, x) = 0 := M.τ_zero z b x
      have h2 : D.dsum (M.β b) (D.nem (M.β b) v) (0, x) = 0 := by
        rw [D.dsum_eq _ hF, show D.κ (0, x) = M.S.walk (0, x) from rfl, M.S.integral_walk_zero, M.S.integral_walk_zero, add_zero]
      rw [Table.incMap_apply, h1, h2]; simp
    · intro j hj x
      have h1 := (D.hasSum_dterm (M.β b) hF (D.nem (M.β b) v).norm_coe_le_norm (j, x)).1
      have e : D.incMap (M.β b) (4 * π * M.g * δ, v) (j, x) - 4 * π * M.g * δ * M.T z b j x =
          D.dsum (M.β b) (D.nem (M.β b) v) (j, x) := by
        rw [Table.incMap_apply]; unfold T; ring
      rw [e]
      refine h1.congr_fun fun n => (M.dterm_row z b hF (fun i hi y => ?_) n hj x).symm
      rw [D.rest_int hr (M.β b) hv, M.table_l z b hi]
      rfl
  · intro δ v hv
    have hvb := Table.bm_of_cbcf v
    have hB : BM fun p : ℕ × X => csoft ((D.l0 p + D.sol (M.β b) p : ℝ) + v p) - soft (D.l0 p + D.sol (M.β b) p) := by
      have h1 := (D.rest_bm hr (M.β b) hv).add ((D.q_bm (M.β b)).toComplex.mul hvb)
      convert h1 using 2 with p
      unfold rest Table.q
      ring
    have e : ∀ j, 1 ≤ j → ∀ x, ∫ p, (csoft ((D.l0 p + D.sol (M.β b) p : ℝ) + v p) - soft (D.l0 p + D.sol (M.β b) p)) ∂D.κ (j, x) =
        Column.KOpC μ M.S.s (fun i y => Complex.log (1 + Complex.exp (M.l z b i y + v (i, y))) - M.h z b i y) j x := by
      intro j hj x
      refine M.S.walk_rowC hB (fun i hi y => ?_) hj x
      rw [M.table_l z b hi]
      rfl
    refine (D.incMap_fix hr (M.β b) _ hv).trans ⟨fun h1 => ⟨fun x => ?_, fun j hj x => ?_⟩, fun h1 => ?_⟩
    · have h2 := h1 (0, x)
      rw [show D.σ (0, x) = 0 from M.σΩ_zero x, show D.κ (0, x) = M.S.walk (0, x) from rfl, M.S.integral_walk_zero] at h2
      simpa using h2
    · have h2 := h1 (j, x)
      rw [e j hj x] at h2
      exact h2
    · rintro ⟨j, x⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [show D.σ (0, x) = 0 from M.σΩ_zero x, show D.κ (0, x) = M.S.walk (0, x) from rfl, M.S.integral_walk_zero, h1.1 x]
        simp
      · rw [e j hj x]
        exact h1.2 j hj x
  · intro δ hδ v hv
    have e : ((M.β b : ℝ) : ℂ) + 4 * π * M.g * δ = 4 * π * M.g * (b + δ) := by unfold β; push_cast; ring
    have h2 : ∀ j x, (D.cbsol (M.β b + 4 * π * M.g * δ) - D.cbsol (M.β b)) (j, x) = M.lC z (b + δ) j x - M.l z b j x := by
      intro j x
      change D.csol (M.β b + 4 * π * M.g * δ) (j, x) - D.csol (M.β b) (j, x) = _
      rw [e, ← D.ofReal_sol]
      unfold lC l
      push_cast
      ring
    have h0 : ∀ x, (D.cbsol (M.β b + 4 * π * M.g * δ) - D.cbsol (M.β b)) (0, x) = 0 := by
      intro x
      change D.csol _ (0, x) - D.csol _ (0, x) = 0
      rw [M.csol_row_zero, M.csol_row_zero, sub_zero]
    refine ((h (M.β b)).2.2 _ (hn δ hδ) v hv).trans ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rw [h1]
      exact ⟨h0, fun j _ x => h2 j x⟩
    · refine DFunLike.ext _ _ fun p => ?_
      obtain ⟨j, x⟩ := p
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [h1.1, h0]
      · rw [h1.2 j hj, h2]

end Model
end Rows

#print axioms Table.incMap_fix
#print axioms Table.inc_contraction
#print axioms Model.increment_contraction
end XXZ.AnnalsGibbs.TBA
end
