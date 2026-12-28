import AnnalsGibbs.ClaudeTBAGapA4
import AnnalsGibbs.ClaudeTBATayR

/-!
Two maps on the bounded continuous complex functions of row and rapidity, for the complex increment v of l in the proof of
Lemma 4.1 (06_hyperbolic.tex:55-62).

At real b the operator G 𝒦 (1-q), G = Σ (𝒦q)ⁿ, is a bounded operator of norm at most one (`Table.defOp`).  For
R(v) = log(1+e^{l+v}) - h - q v the map v ↦ R(v)/(1-q) is defined on a ball of radius r < π/2.  It is bounded by C|v|², has the
Lipschitz constant C r and is complex differentiable (`Table.nem_le`, `Table.nem_sub_le`, `Table.hasFDerivAt_nem`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

theorem BM.toComplex {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : BM f) : BM fun ω => (f ω : ℂ) := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact ⟨Complex.measurable_ofReal.comp hf.meas, M, fun ω => by rw [Complex.norm_real]; exact hM ω⟩

/-- |R(v+h) - R(v) - R'(v) h| ≤ C_r (1-q) |h|² for |v|, |v+h| ≤ r < π/2. -/
theorem rest_tangent {r : ℝ} (hr : r < π/2) (l : ℝ) {v h : ℂ} (hv : ‖v‖ ≤ r) (hh : ‖v + h‖ ≤ r) :
    ‖rest l (v + h) - rest l v - (Complex.exp (l + v) / (1 + Complex.exp (l + v)) - fill l) * h‖ ≤
      upC r * (1 - fill l) * ‖h‖ ^ 2 := by
  have h0 : 0 ≤ r := (norm_nonneg v).trans hv
  have hC : 0 ≤ upC r * (1 - fill l) := mul_nonneg (upC_pos h0 hr).le (sub_nonneg.2 (fill_lt_one l).le)
  set d : ℂ → ℂ := fun w => Complex.exp (l + w) / (1 + Complex.exp (l + w)) - fill l
  have h1 : ∀ w ∈ closedBall (0:ℂ) r, ‖d w - d v‖ ≤ upC r * (1 - fill l) * ‖w - v‖ := fun w hw =>
    (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hasDerivAt_rest' hr l (mem_closedBall_zero_iff.1 hu)).hasDerivWithinAt)
      (fun u hu => norm_fill_deriv_le hr l (mem_closedBall_zero_iff.1 hu)) (mem_closedBall_zero_iff.2 hv) hw
  have hd : ∀ w ∈ closedBall (0:ℂ) r ∩ closedBall v ‖h‖, HasDerivWithinAt (fun w => rest l w - d v * w) (d w - d v)
      (closedBall (0:ℂ) r ∩ closedBall v ‖h‖) w := fun w hw => by
    have h3 := (hasDerivAt_rest hr l (mem_closedBall_zero_iff.1 hw.1)).sub ((hasDerivAt_id w).const_mul (d v))
    rw [mul_one] at h3
    exact h3.hasDerivWithinAt
  have hb : ∀ w ∈ closedBall (0:ℂ) r ∩ closedBall v ‖h‖, ‖d w - d v‖ ≤ upC r * (1 - fill l) * ‖h‖ := fun w hw =>
    (h1 w hw.1).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hw.2) hC)
  have h2 := ((convex_closedBall (0:ℂ) r).inter (convex_closedBall v ‖h‖)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    ⟨mem_closedBall_zero_iff.2 hv, mem_closedBall_self (norm_nonneg _)⟩
    (y := v + h) ⟨mem_closedBall_zero_iff.2 hh, by rw [mem_closedBall_iff_norm, add_sub_cancel_left]⟩
  rw [add_sub_cancel_left] at h2
  have e : rest l (v + h) - rest l v - d v * h = rest l (v + h) - d v * (v + h) - (rest l v - d v * v) := by ring
  change ‖rest l (v + h) - rest l v - d v * h‖ ≤ _
  rw [e, pow_two, ← mul_assoc]
  exact h2

theorem rest_cont {Ω : Type*} [TopologicalSpace Ω] {r : ℝ} (hr : r < π/2) {l : Ω → ℝ} (hl : Continuous l) {v : Ω → ℂ}
    (hv : Continuous v) (hb : ∀ y, ‖v y‖ ≤ r) : Continuous fun y => rest (l y) (v y) := by
  have hl' : Continuous fun y => (l y : ℂ) := Complex.continuous_ofReal.comp hl
  have hs : ContinuousOn csoft strip := fun w hw => (hasDerivAt_csoft hw).continuousAt.continuousWithinAt
  have h1 : Continuous fun y => csoft ((l y : ℂ) + v y) :=
    hs.comp_continuous (hl'.add hv) fun y => mem_strip_of_norm hr (l y) (hb y)
  have h2 : Continuous fun y => (soft (l y) : ℂ) := Complex.continuous_ofReal.comp (continuous_soft.comp hl)
  have h3 : Continuous fun y => (fill (l y) : ℂ) := Complex.continuous_ofReal.comp (continuous_fill.comp hl)
  exact (h1.sub h2).sub (h3.mul hv)

theorem dfill_cont {Ω : Type*} [TopologicalSpace Ω] {r : ℝ} (hr : r < π/2) {l : Ω → ℝ} (hl : Continuous l) {v : Ω → ℂ}
    (hv : Continuous v) (hb : ∀ y, ‖v y‖ ≤ r) :
    Continuous fun y => Complex.exp (l y + v y) / (1 + Complex.exp (l y + v y)) - fill (l y) := by
  have h1 : Continuous fun y => Complex.exp ((l y : ℂ) + v y) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hl).add hv)
  have h3 : Continuous fun y => (fill (l y) : ℂ) := Complex.continuous_ofReal.comp (continuous_fill.comp hl)
  exact (h1.div (continuous_const.add h1) fun y => Complex.slitPlane_ne_zero
    (one_add_exp_slit (mem_strip_of_norm hr _ (hb y)))).sub h3

namespace Table
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (D : Table Ω)

/-! ### G κ (1-q) on bounded complex functions -/

/-- The terms (κ q)ⁿ κ((1-q) F) for real β and complex F. -/
def dterm (β : ℝ) (F : Ω → ℂ) : ℕ → Ω → ℂ
  | 0 => fun ω => ∫ y, ((1 - D.q β y : ℝ) : ℂ) * F y ∂D.κ ω
  | n + 1 => fun ω => ∫ y, (D.q β y : ℂ) * dterm β F n y ∂D.κ ω

theorem dterm_spec (β : ℝ) {F : Ω → ℂ} (hF : BM F) {C : ℝ} (hC : ∀ y, ‖F y‖ ≤ C) (n : ℕ) :
    BM (D.dterm β F n) ∧
      ∀ ω, ‖D.dterm β F n ω‖ ≤ C * iter D.κ (D.q β) (fun ω => ∫ y, (1 - D.q β y) ∂D.κ ω) n ω := by
  have hq := D.q_bm β
  have h1 : BM fun y => 1 - D.q β y := (BM.const (1:ℝ)).sub hq
  have h0 : ∀ y, 0 ≤ 1 - D.q β y := fun y => sub_nonneg.2 (D.q_lt_one β y).le
  induction n with
  | zero =>
    have hb : BM fun y => ((1 - D.q β y : ℝ) : ℂ) * F y := h1.toComplex.mul hF
    refine ⟨hb.kernel, fun ω => ?_⟩
    change ‖∫ y, ((1 - D.q β y : ℝ) : ℂ) * F y ∂D.κ ω‖ ≤ C * ∫ y, (1 - D.q β y) ∂D.κ ω
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (kernel_mono (κ := D.κ) hb.norm ((BM.const C).mul h1) (fun y => ?_) ω)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 y), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC y) (h0 y)
  | succ n ih =>
    have hb : BM fun y => (D.q β y : ℂ) * D.dterm β F n y := hq.toComplex.mul ih.1
    refine ⟨hb.kernel, fun ω => ?_⟩
    change ‖∫ y, (D.q β y : ℂ) * D.dterm β F n y ∂D.κ ω‖ ≤ C * ∫ y, D.q β y * iter D.κ (D.q β) _ n y ∂D.κ ω
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (kernel_mono (κ := D.κ) hb.norm
      ((BM.const C).mul (hq.mul (BM.iter (κ := D.κ) hq h1.kernel n))) (fun y => ?_) ω)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.q_pos β y).le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih.2 y) (D.q_pos β y).le

/-- G κ((1-q) F). -/
def dsum (β : ℝ) (F : Ω → ℂ) (ω : Ω) : ℂ := ∑' n, D.dterm β F n ω

theorem hasSum_dterm (β : ℝ) {F : Ω → ℂ} (hF : BM F) {C : ℝ} (hC : ∀ y, ‖F y‖ ≤ C) (ω : Ω) :
    HasSum (fun n => D.dterm β F n ω) (D.dsum β F ω) ∧ ‖D.dsum β F ω‖ ≤ C := by
  have h := D.defect_le β ω
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC ω)
  have h1 := h.1.mul_left C
  have h2 := fun n => (D.dterm_spec β hF hC n).2 ω
  refine ⟨(h1.of_norm_bounded h2).hasSum, (tsum_of_norm_bounded h1.hasSum h2).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left h.2 h0).trans_eq (mul_one C)

theorem dsum_bm (β : ℝ) {F : Ω → ℂ} (hF : BM F) : BM (D.dsum β F) := by
  obtain ⟨C, hC⟩ := hF.bdd
  refine ⟨measurable_of_tendsto_metrizable (f := fun N ω => ∑ n ∈ Finset.range N, D.dterm β F n ω)
    (fun N => Finset.measurable_fun_sum _ fun n _ => (D.dterm_spec β hF hC n).1.meas)
    (tendsto_pi_nhds.2 fun ω => (D.hasSum_dterm β hF hC ω).1.tendsto_sum_nat), C, fun ω => (D.hasSum_dterm β hF hC ω).2⟩

/-- S = κ((1-q) F) + κ(q S) for S = G κ((1-q) F). -/
theorem dsum_eq (β : ℝ) {F : Ω → ℂ} (hF : BM F) (ω : Ω) : D.dsum β F ω =
    (∫ y, ((1 - D.q β y : ℝ) : ℂ) * F y ∂D.κ ω) + ∫ y, (D.q β y : ℂ) * D.dsum β F y ∂D.κ ω := by
  obtain ⟨C, hC⟩ := hF.bdd
  have hs := (D.hasSum_dterm β hF hC ω).1.summable
  have hb : ∀ n, BM fun y => (D.q β y : ℂ) * D.dterm β F n y := fun n =>
    (D.q_bm β).toComplex.mul (D.dterm_spec β hF hC n).1
  have h2 := hasSum_integral_of_summable_integral_norm (μ := D.κ ω) (F := fun n y => (D.q β y : ℂ) * D.dterm β F n y)
    (fun n => (hb n).integrable _) (by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_)
        (((summable_nat_add_iff 1).2 (D.defect_le β ω).1).mul_left C)
      change _ ≤ C * ∫ y, D.q β y * iter D.κ (D.q β) (fun ω => ∫ y, (1 - D.q β y) ∂D.κ ω) n y ∂D.κ ω
      rw [← integral_const_mul]
      refine kernel_mono (κ := D.κ) (hb n).norm ((BM.const C).mul ((D.q_bm β).mul (BM.iter (κ := D.κ) (D.q_bm β)
        ((BM.const (1:ℝ)).sub (D.q_bm β)).kernel n))) (fun y => ?_) ω
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.q_pos β y).le, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((D.dterm_spec β hF hC n).2 y) (D.q_pos β y).le)
  have h1 : D.dsum β F ω = D.dterm β F 0 ω + ∑' n, D.dterm β F (n+1) ω := hs.tsum_eq_zero_add
  rw [h1]
  refine congrArg₂ (· + ·) rfl ((show ∑' n, D.dterm β F (n+1) ω = _ from h2.tsum_eq).trans ?_)
  exact integral_congr_ae (Eventually.of_forall fun y => tsum_mul_left)

theorem dsum_cont (β : ℝ) {F : Ω → ℂ} (hF : BM F) : Continuous (D.dsum β F) := by
  rw [show D.dsum β F = _ from funext (D.dsum_eq β hF)]
  exact (D.feller _ (((BM.const (1:ℝ)).sub (D.q_bm β)).toComplex.mul hF)).add
    (D.feller _ ((D.q_bm β).toComplex.mul (D.dsum_bm β hF)))

theorem dterm_add (β : ℝ) {F F' : Ω → ℂ} (hF : BM F) (hF' : BM F') (n : ℕ) (ω : Ω) :
    D.dterm β (fun y => F y + F' y) n ω = D.dterm β F n ω + D.dterm β F' n ω := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨C', hC'⟩ := hF'.bdd
  induction n generalizing ω with
  | zero =>
    have h1 := ((BM.const (1:ℝ)).sub (D.q_bm β)).toComplex
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => mul_add _ _ _))
      (integral_add ((h1.mul hF).integrable _) ((h1.mul hF').integrable _))
  | succ n ih =>
    have h1 := (D.q_bm β).toComplex
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
      (integral_add ((h1.mul (D.dterm_spec β hF hC n).1).integrable _) ((h1.mul (D.dterm_spec β hF' hC' n).1).integrable _))
    beta_reduce
    rw [ih, mul_add]

theorem dterm_smul (β : ℝ) (c : ℂ) (F : Ω → ℂ) (n : ℕ) (ω : Ω) :
    D.dterm β (fun y => c * F y) n ω = c * D.dterm β F n ω := by
  induction n generalizing ω with
  | zero =>
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) (integral_const_mul c _)
    beta_reduce; ring
  | succ n ih =>
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) (integral_const_mul c _)
    beta_reduce; rw [ih]; ring

/-- **G κ (1-q)** as a bounded operator of norm at most one on the bounded continuous complex functions. -/
def defOp (β : ℝ) : (Ω →ᵇ ℂ) →L[ℂ] (Ω →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun F => .ofNormedAddCommGroup (D.dsum β F) (D.dsum_cont β (bm_of_cbcf F)) ‖F‖ fun ω =>
        (D.hasSum_dterm β (bm_of_cbcf F) F.norm_coe_le_norm ω).2
      map_add' := fun F F' => by
        ext ω
        have h1 := (D.hasSum_dterm β (bm_of_cbcf F) F.norm_coe_le_norm ω).1
        have h2 := (D.hasSum_dterm β (bm_of_cbcf F') F'.norm_coe_le_norm ω).1
        exact ((h1.add h2).congr_fun fun n => D.dterm_add β (bm_of_cbcf F) (bm_of_cbcf F') n ω).tsum_eq
      map_smul' := fun c F => by
        ext ω
        have h1 := (D.hasSum_dterm β (bm_of_cbcf F) F.norm_coe_le_norm ω).1
        exact ((h1.mul_left c).congr_fun fun n => D.dterm_smul β c F n ω).tsum_eq } 1 fun F => by
          rw [one_mul]
          exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) fun ω =>
            (D.hasSum_dterm β (bm_of_cbcf F) F.norm_coe_le_norm ω).2

theorem defOp_apply (β : ℝ) (F : Ω →ᵇ ℂ) (ω : Ω) : D.defOp β F ω = D.dsum β F ω := rfl

theorem defOp_le (β : ℝ) (F : Ω →ᵇ ℂ) : ‖D.defOp β F‖ ≤ ‖F‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun ω => (D.hasSum_dterm β (bm_of_cbcf F) F.norm_coe_le_norm ω).2

/-! ### R(v)/(1-q) on a ball of the bounded continuous functions -/

/-- v ↦ R(v)/(1-q) with R(v) = log(1+e^{l+v}) - h - q v at l = l⁰ + u(β). -/
def nem (β : ℝ) (v : Ω →ᵇ ℂ) : Ω →ᵇ ℂ :=
  Taylor.toB fun y => rest (D.l0 y + D.sol β y) (v y) / ((1 - D.q β y : ℝ) : ℂ)

/-- R'(v)/(1-q). -/
def nemD (β : ℝ) (v : Ω →ᵇ ℂ) : Ω →ᵇ ℂ :=
  Taylor.toB fun y => (Complex.exp ((D.l0 y + D.sol β y : ℝ) + v y) / (1 + Complex.exp ((D.l0 y + D.sol β y : ℝ) + v y)) -
    D.q β y) / ((1 - D.q β y : ℝ) : ℂ)

theorem one_sub_q_pos (β : ℝ) (y : Ω) : 0 < 1 - D.q β y := sub_pos.2 (D.q_lt_one β y)

theorem norm_div_q (β : ℝ) (y : Ω) (w : ℂ) : ‖w / ((1 - D.q β y : ℝ) : ℂ)‖ = ‖w‖ / (1 - D.q β y) := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (D.one_sub_q_pos β y).le]

theorem lβ_cont (β : ℝ) : Continuous fun y => D.l0 y + D.sol β y := D.l0_cont.add (D.sol β).continuous

theorem dq_cont (β : ℝ) : Continuous fun y => ((1 - D.q β y : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_const.sub (D.q_cont β))

theorem dq_ne (β : ℝ) (y : Ω) : ((1 - D.q β y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (D.one_sub_q_pos β y).ne'

section Ball
variable {r : ℝ} (hr : r < π/2) (β : ℝ) {v w : Ω →ᵇ ℂ}
include hr

theorem nem_apply (hv : ‖v‖ ≤ r) (y : Ω) :
    D.nem β v y = rest (D.l0 y + D.sol β y) (v y) / ((1 - D.q β y : ℝ) : ℂ) := by
  have h0 : 0 ≤ r := (norm_nonneg v).trans hv
  have hy := fun y => (v.norm_coe_le_norm y).trans hv
  refine Taylor.toB_apply (C := upC r * r ^ 2) ?_ (fun y => ?_) y
  · exact (rest_cont hr (D.lβ_cont β) v.continuous hy).div (D.dq_cont β) (D.dq_ne β)
  · rw [D.norm_div_q, div_le_iff₀ (D.one_sub_q_pos β y)]
    refine ((rest_le hr (D.l0 y + D.sol β y) (hy y) (hy y)).2).trans ?_
    have h1 : 0 ≤ upC r * (1 - D.q β y) := mul_nonneg (upC_pos h0 hr).le (D.one_sub_q_pos β y).le
    calc upC r * (1 - fill (D.l0 y + D.sol β y)) * ‖v y‖ ^ 2 ≤ upC r * (1 - D.q β y) * r ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hy y) 2) h1
      _ = upC r * r ^ 2 * (1 - D.q β y) := by ring

theorem nemD_apply (hv : ‖v‖ ≤ r) (y : Ω) : D.nemD β v y =
    (Complex.exp ((D.l0 y + D.sol β y : ℝ) + v y) / (1 + Complex.exp ((D.l0 y + D.sol β y : ℝ) + v y)) - D.q β y) /
      ((1 - D.q β y : ℝ) : ℂ) := by
  have h0 : 0 ≤ r := (norm_nonneg v).trans hv
  have hy := fun y => (v.norm_coe_le_norm y).trans hv
  refine Taylor.toB_apply (C := upC r * r) ?_ (fun y => ?_) y
  · exact (dfill_cont hr (D.lβ_cont β) v.continuous hy).div (D.dq_cont β) (D.dq_ne β)
  · rw [D.norm_div_q, div_le_iff₀ (D.one_sub_q_pos β y)]
    refine (fill_increment_le hr (D.l0 y + D.sol β y) (hy y)).trans ?_
    have h1 : 0 ≤ upC r * (1 - D.q β y) := mul_nonneg (upC_pos h0 hr).le (D.one_sub_q_pos β y).le
    calc upC r * (1 - fill (D.l0 y + D.sol β y)) * ‖v y‖ ≤ upC r * (1 - D.q β y) * r := mul_le_mul_of_nonneg_left (hy y) h1
      _ = upC r * r * (1 - D.q β y) := by ring

/-- |R(v)/(1-q)| ≤ C_r |v|². -/
theorem nem_le (hv : ‖v‖ ≤ r) : ‖D.nem β v‖ ≤ upC r * ‖v‖ ^ 2 := by
  have h0 : 0 ≤ r := (norm_nonneg v).trans hv
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (upC_pos h0 hr).le (sq_nonneg _))).2 fun y => ?_
  have hy := v.norm_coe_le_norm y
  rw [D.nem_apply hr β hv, D.norm_div_q, div_le_iff₀ (D.one_sub_q_pos β y)]
  refine ((rest_le hr (D.l0 y + D.sol β y) (hy.trans hv) (hy.trans hv)).2).trans ?_
  have h1 : 0 ≤ upC r * (1 - D.q β y) := mul_nonneg (upC_pos h0 hr).le (D.one_sub_q_pos β y).le
  calc upC r * (1 - fill (D.l0 y + D.sol β y)) * ‖v y‖ ^ 2 ≤ upC r * (1 - D.q β y) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) h1
    _ = upC r * ‖v‖ ^ 2 * (1 - D.q β y) := by ring

/-- |R(v) - R(w)|/(1-q) ≤ C_r r |v - w|. -/
theorem nem_sub_le (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) : ‖D.nem β v - D.nem β w‖ ≤ upC r * r * ‖v - w‖ := by
  have h0 : 0 ≤ r := (norm_nonneg v).trans hv
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg (upC_pos h0 hr).le h0) (norm_nonneg _))).2 fun y => ?_
  have hy := (v - w).norm_coe_le_norm y
  rw [sub_apply, D.nem_apply hr β hv, D.nem_apply hr β hw, ← sub_div, D.norm_div_q,
    div_le_iff₀ (D.one_sub_q_pos β y)]
  refine ((rest_le hr (D.l0 y + D.sol β y) ((v.norm_coe_le_norm y).trans hv) ((w.norm_coe_le_norm y).trans hw)).1).trans ?_
  have h1 : 0 ≤ upC r * (1 - D.q β y) * r := mul_nonneg (mul_nonneg (upC_pos h0 hr).le (D.one_sub_q_pos β y).le) h0
  calc upC r * (1 - fill (D.l0 y + D.sol β y)) * r * ‖v y - w y‖ ≤ upC r * (1 - D.q β y) * r * ‖v - w‖ :=
        mul_le_mul_of_nonneg_left hy h1
    _ = upC r * r * ‖v - w‖ * (1 - D.q β y) := by ring

/-- v ↦ R(v)/(1-q) is complex differentiable on the open ball. -/
theorem hasFDerivAt_nem (hv : ‖v‖ < r) :
    HasFDerivAt (D.nem β) (ContinuousLinearMap.mul ℂ (Ω →ᵇ ℂ) (D.nemD β v)) v := by
  have h0 : 0 ≤ r := (norm_nonneg v).trans hv.le
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 ((Asymptotics.IsBigO.of_bound (upC r) ?_).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two))
  have h1 : ∀ᶠ h : Ω →ᵇ ℂ in 𝓝 0, ‖v + h‖ < r := by
    have h2 : Tendsto (fun h : Ω →ᵇ ℂ => ‖v + h‖) (𝓝 0) (𝓝 ‖v‖) := by
      have := (continuous_const.add continuous_id : Continuous fun h : Ω →ᵇ ℂ => v + h).norm.tendsto 0
      simpa using this
    exact h2.eventually_lt_const hv
  filter_upwards [h1] with h hh
  rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (upC_pos h0 hr).le (sq_nonneg _))).2 fun y => ?_
  have hy := h.norm_coe_le_norm y
  have h3 := (v.norm_coe_le_norm y).trans hv.le
  have h4 : ‖v y + h y‖ ≤ r := ((v + h).norm_coe_le_norm y).trans hh.le
  have e : (D.nem β (v + h) - D.nem β v - ContinuousLinearMap.mul ℂ (Ω →ᵇ ℂ) (D.nemD β v) h) y =
      (rest (D.l0 y + D.sol β y) (v y + h y) - rest (D.l0 y + D.sol β y) (v y) -
        (Complex.exp ((D.l0 y + D.sol β y : ℝ) + v y) / (1 + Complex.exp ((D.l0 y + D.sol β y : ℝ) + v y)) -
          fill (D.l0 y + D.sol β y)) * h y) / ((1 - D.q β y : ℝ) : ℂ) := by
    change D.nem β (v + h) y - D.nem β v y - D.nemD β v y * h y = _
    rw [D.nem_apply hr β hh.le, D.nem_apply hr β hv.le, D.nemD_apply hr β hv.le]
    rw [add_apply]
    unfold q
    ring
  rw [e, D.norm_div_q, div_le_iff₀ (D.one_sub_q_pos β y)]
  refine (rest_tangent hr (D.l0 y + D.sol β y) h3 h4).trans ?_
  have h5 : 0 ≤ upC r * (1 - D.q β y) := mul_nonneg (upC_pos h0 hr).le (D.one_sub_q_pos β y).le
  calc upC r * (1 - fill (D.l0 y + D.sol β y)) * ‖h y‖ ^ 2 ≤ upC r * (1 - D.q β y) * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) h5
    _ = upC r * ‖h‖ ^ 2 * (1 - D.q β y) := by ring

end Ball

#print axioms rest_tangent
#print axioms defOp_le
#print axioms hasFDerivAt_nem
end Table
end XXZ.AnnalsGibbs.TBA
end
