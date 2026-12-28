import AnnalsGibbs.ClaudeTBALinear
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
Potentials of a source for the weighted kernel: the bounded solution V = Σ (K q)ⁿ f of
V = f + K (q V) for f ≥ 0 whose free potential A = f + K A is bounded.  The two pairings
⟨g, q G f⟩ and ⟨f, q G g⟩ agree when the kernel is symmetric, term by term in the series, so no
summability over the rows is needed.  For the weight q = h'(l(β)) the potential is real analytic
in β in the uniform norm: the complex weight has modulus at most one on the strip where l is
holomorphic.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Real ENNReal BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

section Abstract
variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel Ω Ω} [IsSubMarkov κ] {q f g A U T : Ω → ℝ}

/-- The iterates increase with the weight. -/
theorem iter_le_one (hq : BM q) (hq1 : ∀ y, q y ≤ 1) (hf : BM f)
    (hf0 : ∀ y, 0 ≤ f y) (hq0 : ∀ y, 0 ≤ q y) (n : ℕ) (ω : Ω) :
    iter κ q f n ω ≤ iter κ (fun _ => 1) f n ω := by
  induction n generalizing ω with
  | zero => exact le_rfl
  | succ n ih =>
    refine kernel_mono (hq.mul (hq.iter hf n)) ((BM.const 1).mul ((BM.const 1).iter hf n))
      (fun y => ?_) ω
    exact mul_le_mul (hq1 y) (ih y) (iter_nonneg hq0 hf0 n y) zero_le_one

/-- V = f + K (q V) has a bounded solution between 0 and A if A = f + K A is bounded. -/
theorem exists_potential (hκ : Absorbs κ) (hq : BM q) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1)
    (hf : BM f) (hf0 : ∀ y, 0 ≤ f y) (hA : BM A) (hA0 : ∀ y, 0 ≤ A y)
    (h : ∀ ω, A ω = f ω + ∫ y, A y ∂κ ω) :
    ∃ V : Ω → ℝ, BM V ∧ (∀ ω, 0 ≤ V ω) ∧ (∀ ω, V ω ≤ A ω) ∧
      (∀ ω, HasSum (fun n => iter κ q f n ω) (V ω)) ∧ ∀ ω, V ω = f ω + ∫ y, q y * V y ∂κ ω := by
  have h1 : ∀ ω, HasSum (fun n => iter κ (fun _ => 1) f n ω) (A ω) :=
    hasSum_iter hκ (BM.const 1) (fun _ => zero_le_one) (fun _ => le_rfl) hA hA0 hf hf0
      (by simpa only [one_mul] using h)
  have h0 : ∀ n ω, 0 ≤ iter κ q f n ω := fun n ω => iter_nonneg hq0 hf0 n ω
  have h2 : ∀ n ω, iter κ q f n ω ≤ iter κ (fun _ => 1) f n ω := fun n ω =>
    iter_le_one hq hq1 hf hf0 hq0 n ω
  have hs : ∀ ω, Summable fun n => iter κ q f n ω := fun ω =>
    Summable.of_nonneg_of_le (h0 · ω) (h2 · ω) (h1 ω).summable
  have hV0 : ∀ ω, 0 ≤ ∑' n, iter κ q f n ω := fun ω => tsum_nonneg (h0 · ω)
  have hVA : ∀ ω, ∑' n, iter κ q f n ω ≤ A ω := fun ω =>
    ((hs ω).tsum_le_tsum (h2 · ω) (h1 ω).summable).trans (h1 ω).tsum_eq.le
  have hV : BM fun ω => ∑' n, iter κ q f n ω := by
    obtain ⟨N, hN⟩ := hA.bdd
    refine ⟨measurable_of_tendsto_metrizable (f := fun n ω => ∑ i ∈ Finset.range n, iter κ q f i ω)
      (fun n => Finset.measurable_fun_sum _ fun i _ => (hq.iter hf i).meas)
      (tendsto_pi_nhds.2 fun ω => (hs ω).hasSum.tendsto_sum_nat), N, fun ω => ?_⟩
    rw [Real.norm_of_nonneg (hV0 ω)]
    exact (hVA ω).trans ((le_abs_self _).trans (hN ω))
  refine ⟨fun ω => ∑' n, iter κ q f n ω, hV, hV0, hVA, fun ω => (hs ω).hasSum, fun ω => ?_⟩
  have h3 : HasSum (fun n => iter κ q f (n+1) ω) (∫ y, q y * ∑' n, iter κ q f n y ∂κ ω) := by
    refine hasSum_integral_of_dominated_convergence (F := fun n y => q y * iter κ q f n y)
      (fun n y => iter κ q f n y)
      (fun n => (hq.mul (hq.iter hf n)).meas.aestronglyMeasurable)
      (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall hs) (hV.integrable _)
      (Eventually.of_forall fun y => (hs y).hasSum.mul_left (q y))
    rw [Real.norm_of_nonneg (mul_nonneg (hq0 y) (h0 n y))]
    exact mul_le_of_le_one_left (h0 n y) (hq1 y)
  change ∑' n, iter κ q f n ω = f ω + ∫ y, q y * ∑' n, iter κ q f n y ∂κ ω
  rw [(hs ω).tsum_eq_zero_add, h3.tsum_eq]
  rfl

/-- Symmetry of κ with respect to m. -/
def SymmK (κ : Kernel Ω Ω) (m : Measure Ω) : Prop :=
  ∀ F G : Ω → ℝ≥0∞, Measurable F → Measurable G →
    ∫⁻ ω, F ω * ∫⁻ p, G p ∂κ ω ∂m = ∫⁻ ω, G ω * ∫⁻ p, F p ∂κ ω ∂m

theorem ofReal_kernel (hf : BM f) (hf0 : ∀ y, 0 ≤ f y) (ω : Ω) :
    ENNReal.ofReal (∫ y, f y ∂κ ω) = ∫⁻ y, ENNReal.ofReal (f y) ∂κ ω :=
  ofReal_integral_eq_lintegral_ofReal (hf.integrable _) (Eventually.of_forall hf0)

/-- ⟨g q, (K q)^n f⟩ = ⟨f q, (K q)^n g⟩. -/
theorem iter_pair {m : Measure Ω} (hs : SymmK κ m) (hq : BM q) (hq0 : ∀ y, 0 ≤ q y)
    (hf : BM f) (hf0 : ∀ y, 0 ≤ f y) (hg : BM g) (hg0 : ∀ y, 0 ≤ g y) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (g ω * q ω * iter κ q f n ω) ∂m =
      ∫⁻ ω, ENNReal.ofReal (f ω * q ω * iter κ q g n ω) ∂m := by
  induction n generalizing g with
  | zero => exact lintegral_congr fun ω => by simp only [iter]; congr 1; ring
  | succ n ih =>
    have hi : BM (iter κ q f n) := hq.iter hf n
    have hi0 : ∀ ω, 0 ≤ iter κ q f n ω := iter_nonneg hq0 hf0 n
    have e1 : ∀ ω, ENNReal.ofReal (g ω * q ω * iter κ q f (n+1) ω) =
        ENNReal.ofReal (g ω * q ω) * ∫⁻ p, ENNReal.ofReal (q p * iter κ q f n p) ∂κ ω := fun ω => by
      rw [ENNReal.ofReal_mul (mul_nonneg (hg0 ω) (hq0 ω)), ← ofReal_kernel (hq.mul hi)
        fun y => mul_nonneg (hq0 y) (hi0 y)]
      rfl
    have e2 : ∀ ω, ENNReal.ofReal (q ω * iter κ q f n ω) * ∫⁻ p, ENNReal.ofReal (g p * q p) ∂κ ω =
        ENNReal.ofReal ((∫ y, q y * g y ∂κ ω) * q ω * iter κ q f n ω) := fun ω => by
      rw [← ofReal_kernel (hg.mul hq) fun y => mul_nonneg (hg0 y) (hq0 y),
        ← ENNReal.ofReal_mul (mul_nonneg (hq0 ω) (hi0 ω))]
      congr 1
      simp only [mul_comm (g _)]
      ring
    simp only [e1]
    rw [hs _ _ (hg.mul hq).meas.ennreal_ofReal (hq.mul hi).meas.ennreal_ofReal]
    simp only [e2]
    rw [ih (hq.mul hg).kernel fun ω => integral_nonneg fun y => mul_nonneg (hq0 y) (hg0 y)]
    simp only [iter_succ']

/-- ⟨g, q G f⟩ = ⟨f, q G g⟩ for G = Σ (K q)^n and nonnegative f, g. -/
theorem green_pair {m : Measure Ω} (hs : SymmK κ m) (hq : BM q) (hq0 : ∀ y, 0 ≤ q y)
    (hf : BM f) (hf0 : ∀ y, 0 ≤ f y) (hg : BM g) (hg0 : ∀ y, 0 ≤ g y)
    (hU : ∀ ω, HasSum (fun n => iter κ q f n ω) (U ω))
    (hT : ∀ ω, HasSum (fun n => iter κ q g n ω) (T ω)) :
    ∫⁻ ω, ENNReal.ofReal (g ω * q ω * U ω) ∂m = ∫⁻ ω, ENNReal.ofReal (f ω * q ω * T ω) ∂m := by
  have key : ∀ {f g U : Ω → ℝ}, BM f → (∀ y, 0 ≤ f y) → BM g → (∀ y, 0 ≤ g y) →
      (∀ ω, HasSum (fun n => iter κ q f n ω) (U ω)) →
      ∫⁻ ω, ENNReal.ofReal (g ω * q ω * U ω) ∂m =
        ∑' n, ∫⁻ ω, ENNReal.ofReal (g ω * q ω * iter κ q f n ω) ∂m := by
    intro f g U hf hf0 hg hg0 hU
    rw [← lintegral_tsum fun n => ((hg.mul hq).mul (hq.iter hf n)).meas.ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun ω => ?_
    have h := (hU ω).mul_left (g ω * q ω)
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg
      (mul_nonneg (hg0 ω) (hq0 ω)) (iter_nonneg hq0 hf0 n ω)) h.summable]
  rw [key hf hf0 hg hg0 hU, key hg hg0 hf hf0 hT]
  exact tsum_congr fun n => iter_pair hs hq hq0 hf hf0 hg hg0 n
end Abstract

/-! ### Analytic dependence of the potentials on the weight -/

/-- exp w/(1 + exp w) after truncation of the imaginary part to the strip. -/
def tfill (w : ℂ) : ℂ := Complex.exp (trunc w) / (1 + Complex.exp (trunc w))

theorem continuous_trunc : Continuous trunc :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun v w => by
    simpa [dist_eq_norm] using trunc_lipschitz w v).continuous

theorem continuous_tfill : Continuous tfill :=
  (Complex.continuous_exp.comp continuous_trunc).div
    (continuous_const.add (Complex.continuous_exp.comp continuous_trunc)) fun w =>
      Complex.slitPlane_ne_zero (one_add_exp_slit (trunc_mem w))

theorem norm_tfill_le (w : ℂ) : ‖tfill w‖ ≤ 1 := by
  rw [tfill, norm_div]
  exact div_le_one_of_le₀ (norm_exp_le (trunc_mem w)) (norm_nonneg _)

theorem tfill_ofReal (x : ℝ) : tfill x = fill x := by
  rw [tfill, trunc_of_mem (ofReal_mem_strip x), fill]
  push_cast
  rfl

theorem differentiableAt_tfill {w : ℂ} (hw : |w.im| < π / 2) : DifferentiableAt ℂ tfill w := by
  have h : DifferentiableAt ℂ (fun v => Complex.exp v / (1 + Complex.exp v)) w :=
    Complex.differentiableAt_exp.div ((differentiableAt_const _).add Complex.differentiableAt_exp)
      (Complex.slitPlane_ne_zero (one_add_exp_slit (w := w) hw.le))
  refine h.congr_of_eventuallyEq ?_
  have ho : IsOpen {v : ℂ | |v.im| < π / 2} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [ho.mem_nhds hw] with v hv
  rw [tfill, trunc_of_mem (le_of_lt hv)]

namespace Table
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  (D : Table Ω)

/-- q for complex β. -/
def cq (β : ℂ) (ω : Ω) : ℂ := tfill (D.l0 ω + D.csol β ω)

theorem cq_cont (β : ℂ) : Continuous (D.cq β) :=
  continuous_tfill.comp ((Complex.continuous_ofReal.comp D.l0_cont).add (D.csol_cont β))

theorem cq_le (β : ℂ) (ω : Ω) : ‖D.cq β ω‖ ≤ 1 := norm_tfill_le _

theorem cq_real (β : ℝ) (ω : Ω) : D.cq β ω = D.q β ω := by
  rw [cq, ← D.ofReal_sol, ← Complex.ofReal_add, tfill_ofReal]; rfl

theorem cq_holomorphic (ω : Ω) : DifferentiableOn ℂ (fun β => D.cq β ω) D.domain := by
  intro β hβ
  have hm : |((D.l0 ω : ℂ) + D.csol β ω).im| < π / 2 := by
    rw [Complex.add_im, Complex.ofReal_im, zero_add]
    exact (D.abs_im_csol_le β ω).trans_lt hβ
  exact (differentiableAt_tfill hm).comp_differentiableWithinAt β
    ((D.csol_holomorphic ω β hβ).const_add _)

variable {f A : Ω → ℝ}

/-- The terms (K q)ⁿ f for complex β. -/
def cterm (f : Ω → ℝ) (β : ℂ) : ℕ → Ω → ℂ
  | 0 => fun ω => f ω
  | n + 1 => fun ω => ∫ y, D.cq β y * cterm f β n y ∂D.κ ω

theorem cterm_spec (hf : BM f) (hfc : Continuous f) (hf0 : ∀ ω, 0 ≤ f ω) (β : ℂ) (n : ℕ) :
    Continuous (D.cterm f β n) ∧ ∀ ω, ‖D.cterm f β n ω‖ ≤ iter D.κ (fun _ => 1) f n ω := by
  induction n with
  | zero =>
    exact ⟨Complex.continuous_ofReal.comp hfc, fun ω => by
      simp only [cterm, iter, Complex.norm_real, Real.norm_of_nonneg (hf0 ω), le_refl]⟩
  | succ n ih =>
    have hi : BM (iter D.κ (fun _ => 1) f n) := (BM.const (1:ℝ)).iter hf n
    have h1 : ∀ y, ‖D.cq β y * D.cterm f β n y‖ ≤ iter D.κ (fun _ => 1) f n y := fun y => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (D.cq_le β y)).trans (ih.2 y)
    have hb : BM fun y => D.cq β y * D.cterm f β n y := by
      obtain ⟨N, hN⟩ := hi.bdd
      exact ⟨((D.cq_cont β).mul ih.1).measurable, N, fun y =>
        (h1 y).trans ((le_abs_self _).trans (hN y))⟩
    refine ⟨D.feller _ hb, fun ω => ?_⟩
    refine (norm_integral_le_integral_norm _).trans (kernel_mono (κ := D.κ) hb.norm
      ((BM.const 1).mul hi) (fun y => ?_) ω)
    rw [one_mul]
    exact h1 y

theorem cterm_real (β : ℝ) (n : ℕ) (ω : Ω) : D.cterm f β n ω = iter D.κ (D.q β) f n ω := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    simp only [cterm, iter, ih, D.cq_real, ← Complex.ofReal_mul]
    exact integral_complex_ofReal

theorem cterm_holomorphic (hf : BM f) (hfc : Continuous f) (hf0 : ∀ ω, 0 ≤ f ω) (n : ℕ) (ω : Ω) :
    DifferentiableOn ℂ (fun β => D.cterm f β n ω) D.domain := by
  induction n generalizing ω with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    have hi : BM (iter D.κ (fun _ => 1) f n) := (BM.const (1:ℝ)).iter hf n
    obtain ⟨N, hN0, hN⟩ := hi.exists_nonneg
    have hb : ∀ β y, ‖D.cq β y * D.cterm f β n y‖ ≤ N := fun β y => by
      rw [norm_mul]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (D.cq_le β y)).trans
        ((D.cterm_spec hf hfc hf0 β n).2 y)).trans ((le_abs_self _).trans (hN y))
    let F : ℂ → Ω →ᵇ ℂ := fun β => .ofNormedAddCommGroup (fun y => D.cq β y * D.cterm f β n y)
      ((D.cq_cont β).mul (D.cterm_spec hf hfc hf0 β n).1) N (hb β)
    have hF : DifferentiableOn ℂ F D.domain :=
      differentiableOn_uniform D.isOpen_domain (fun z _ => ⟨N, Eventually.of_forall fun w =>
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN0 _⟩)
        fun y => (D.cq_holomorphic y).mul (ih y)
    exact (D.pair ω).differentiable.comp_differentiableOn hF

/-- The potential V(β) = Σ (K q)ⁿ f of a nonnegative source f with finite free potential A is
real analytic in β in the uniform norm, solves V = f + K (q V) and satisfies 0 ≤ V ≤ A. -/
theorem analytic_potential (hf : BM f) (hfc : Continuous f) (hf0 : ∀ ω, 0 ≤ f ω) (hA : BM A)
    (hA0 : ∀ ω, 0 ≤ A ω) (h : ∀ ω, A ω = f ω + ∫ y, A y ∂D.κ ω) :
    ∃ V : ℝ → (Ω →ᵇ ℝ), AnalyticOnNhd ℝ V univ ∧ ∀ β : ℝ,
      (∀ ω, V β ω = f ω + ∫ y, D.q β y * V β y ∂D.κ ω) ∧ (∀ ω, 0 ≤ V β ω ∧ V β ω ≤ A ω) ∧
      ∀ ω, HasSum (fun n => iter D.κ (D.q β) f n ω) (V β ω) := by
  have hsp := D.cterm_spec hf hfc hf0
  have h1 : ∀ ω, HasSum (fun n => iter D.κ (fun _ => 1) f n ω) (A ω) :=
    hasSum_iter D.absorbs (BM.const 1) (fun _ => zero_le_one) (fun _ => le_rfl) hA hA0 hf hf0
      (by simpa only [one_mul] using h)
  have hi0 : ∀ n ω, 0 ≤ iter D.κ (fun _ => 1) f n ω := fun n ω =>
    iter_nonneg (fun _ => zero_le_one) hf0 n ω
  obtain ⟨N, hN0, hN⟩ := hA.exists_nonneg
  have hs : ∀ β ω, Summable fun n => D.cterm f β n ω := fun β ω =>
    Summable.of_norm_bounded (h1 ω).summable fun n => (hsp β n).2 ω
  have hle : ∀ β ω, ‖∑' n, D.cterm f β n ω‖ ≤ A ω := fun β ω =>
    (tsum_of_norm_bounded (h1 ω) fun n => (hsp β n).2 ω)
  have hleN : ∀ β ω, ‖∑' n, D.cterm f β n ω‖ ≤ N := fun β ω =>
    (hle β ω).trans ((le_abs_self _).trans (hN ω))
  have hm : ∀ β, Measurable fun ω => ∑' n, D.cterm f β n ω := fun β =>
    measurable_of_tendsto_metrizable (f := fun n ω => ∑ i ∈ Finset.range n, D.cterm f β i ω)
      (fun n => Finset.measurable_fun_sum _ fun i _ => (hsp β i).1.measurable)
      (tendsto_pi_nhds.2 fun ω => (hs β ω).hasSum.tendsto_sum_nat)
  have heq : ∀ β ω, ∑' n, D.cterm f β n ω =
      f ω + ∫ y, D.cq β y * ∑' n, D.cterm f β n y ∂D.κ ω := by
    intro β ω
    have h3 : HasSum (fun n => D.cterm f β (n+1) ω)
        (∫ y, D.cq β y * ∑' n, D.cterm f β n y ∂D.κ ω) := by
      refine hasSum_integral_of_dominated_convergence
        (F := fun n y => D.cq β y * D.cterm f β n y)
        (fun n y => iter D.κ (fun _ => 1) f n y)
        (fun n => ((D.cq_cont β).mul (hsp β n).1).measurable.aestronglyMeasurable)
        (fun n => Eventually.of_forall fun y => ?_)
        (Eventually.of_forall fun y => (h1 y).summable) ?_
        (Eventually.of_forall fun y => (hs β y).hasSum.mul_left (D.cq β y))
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (D.cq_le β y)).trans ((hsp β n).2 y)
      · simp only [fun y => (h1 y).tsum_eq]
        exact hA.integrable _
    rw [(hs β ω).tsum_eq_zero_add, h3.tsum_eq]
    rfl
  have hc : ∀ β, Continuous fun ω => ∑' n, D.cterm f β n ω := by
    intro β
    rw [funext (heq β)]
    refine (Complex.continuous_ofReal.comp hfc).add (D.feller _
      ⟨(D.cq_cont β).measurable.mul (hm β), N, fun y => ?_⟩)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.cq_le β y)).trans (hleN β y)
  let F : ℂ → Ω →ᵇ ℂ := fun β =>
    .ofNormedAddCommGroup (fun ω => ∑' n, D.cterm f β n ω) (hc β) N (hleN β)
  have hF : DifferentiableOn ℂ F D.domain :=
    differentiableOn_uniform D.isOpen_domain (fun z _ => ⟨N, Eventually.of_forall fun w =>
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN0 _⟩) fun ω =>
      Complex.differentiableOn_tsum_of_summable_norm (h1 ω).summable
        (fun n => D.cterm_holomorphic hf hfc hf0 n ω) D.isOpen_domain fun n β _ => (hsp β n).2 ω
  have hre : ∀ (β : ℝ) ω, HasSum (fun n => iter D.κ (D.q β) f n ω) (F β ω).re := by
    intro β ω
    have h5 : HasSum (fun n => (D.cterm f β n ω).re) (F β ω).re :=
      Complex.hasSum_re (hs β ω).hasSum
    simpa only [D.cterm_real, Complex.ofReal_re] using h5
  refine ⟨fun β => (Complex.reCLM.compLeftContinuousBounded Ω) (F β), fun b _ => ?_, fun β => ?_⟩
  · have h1 : AnalyticAt ℂ F (b:ℂ) :=
      hF.analyticAt (D.isOpen_domain.mem_nhds (D.ofReal_mem_domain b))
    have h2 : AnalyticAt ℝ (fun x : ℝ => F x) b :=
      (h1.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt b)
    exact ((Complex.reCLM.compLeftContinuousBounded Ω).analyticAt _).comp h2
  · obtain ⟨W, hW, hW0, hWA, hWs, hWe⟩ := exists_potential (κ := D.κ) D.absorbs (D.q_bm β)
      (fun y => (D.q_pos β y).le) (fun y => (D.q_lt_one β y).le) hf hf0 hA hA0 h
    have e : ∀ ω, (F β ω).re = W ω := fun ω => (hre β ω).unique (hWs ω)
    have e' : ∀ ω, (Complex.reCLM.compLeftContinuousBounded Ω) (F β) ω = W ω := e
    simp only [e']
    exact ⟨hWe, fun ω => ⟨hW0 ω, hWA ω⟩, hWs⟩
end Table

#print axioms exists_potential
#print axioms green_pair
#print axioms Table.analytic_potential
end XXZ.AnnalsGibbs.TBA
end
