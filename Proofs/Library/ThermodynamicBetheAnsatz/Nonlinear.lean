import AnnalsGibbs.ClaudeTBAPositive
import AnnalsGibbs.ClaudeTBASoft
import AnnalsGibbs.ClaudeTBAUniform
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
The nonlinear equation u = β σ + K (h(l⁰ + u) - h(l⁰)) for complex β.

The iteration from zero is run with the extension `tsoft` of h, which does not
increase distances on the whole plane.  Hence successive differences are
bounded by |β| Kⁿσ, whose sum is |β| a.  For Im β in a fixed strip the
imaginary part stays below π/2, where the extension agrees with h and is
holomorphic.  This gives existence, the bound |u| ≤ |β| a, and holomorphy in
β with a strip that does not depend on the row.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

/-- A positive kernel with its source σ, the solution a of (I - K) a = σ and
the constant reference solution l⁰ = K h(l⁰). -/
structure Table (Ω : Type*) [TopologicalSpace Ω] [MeasurableSpace Ω] where
  κ : Kernel Ω Ω
  sub : IsSubMarkov κ
  absorbs : Absorbs κ
  feller : ∀ f : Ω → ℂ, BM f → Continuous fun ω => ∫ y, f y ∂κ ω
  σ : Ω → ℝ
  a : Ω → ℝ
  l0 : Ω → ℝ
  hσ : BM σ
  σ_nonneg : ∀ ω, 0 ≤ σ ω
  σ_cont : Continuous σ
  ha : BM a
  a_nonneg : ∀ ω, 0 ≤ a ω
  green : ∀ ω, a ω = σ ω + ∫ y, a y ∂κ ω
  l0_cont : Continuous l0
  l0_int : ∀ ω, Integrable (fun y => soft (l0 y)) (κ ω)
  l0_eq : ∀ ω, l0 ω = ∫ y, soft (l0 y) ∂κ ω

namespace Table
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  (D : Table Ω)

instance : IsSubMarkov D.κ := D.sub

/-- A common bound for the kernels a. -/
def A : ℝ := D.ha.exists_nonneg.choose

theorem A_nonneg : 0 ≤ D.A := D.ha.exists_nonneg.choose_spec.1

theorem a_le (ω : Ω) : D.a ω ≤ D.A :=
  (le_abs_self _).trans (D.ha.exists_nonneg.choose_spec.2 ω)

/-- The increment of h along u. -/
def incr (u : Ω → ℂ) (y : Ω) : ℂ := tsoft (D.l0 y + u y) - soft (D.l0 y)

theorem incr_sub_le (u v : Ω → ℂ) (y : Ω) : ‖D.incr u y - D.incr v y‖ ≤ ‖u y - v y‖ := by
  have h := tsoft_lipschitz (D.l0 y + v y) (D.l0 y + u y)
  simpa [incr] using h

theorem incr_le (u : Ω → ℂ) (y : Ω) : ‖D.incr u y‖ ≤ ‖u y‖ := by
  have h := D.incr_sub_le u 0 y
  simpa [incr, tsoft_ofReal] using h

theorem incr_meas {u : Ω → ℂ} (hu : Measurable u) : Measurable (D.incr u) := by
  refine (continuous_tsoft.measurable.comp ?_).sub ?_
  · exact (Complex.measurable_ofReal.comp D.l0_cont.measurable).add hu
  · exact Complex.measurable_ofReal.comp (continuous_soft.measurable.comp D.l0_cont.measurable)

theorem incr_bm {u : Ω → ℂ} (hu : BM u) : BM (D.incr u) := by
  obtain ⟨M, hM⟩ := hu.bdd
  exact ⟨D.incr_meas hu.meas, M, fun ω => (D.incr_le u ω).trans (hM ω)⟩

theorem incr_cont {u : Ω → ℂ} (hu : Continuous u) : Continuous (D.incr u) := by
  refine (continuous_tsoft.comp ?_).sub ?_
  · exact (Complex.continuous_ofReal.comp D.l0_cont).add hu
  · exact Complex.continuous_ofReal.comp (continuous_soft.comp D.l0_cont)

/-- One step of the iteration. -/
def step (β : ℂ) (u : Ω → ℂ) (ω : Ω) : ℂ := β * D.σ ω + ∫ y, D.incr u y ∂D.κ ω

theorem step_sub_le {β β' : ℂ} {u v : Ω → ℂ} (hu : BM u) (hv : BM v) (ω : Ω) :
    ‖D.step β u ω - D.step β' v ω‖ ≤ ‖β - β'‖ * D.σ ω + ∫ y, ‖u y - v y‖ ∂D.κ ω := by
  have he : D.step β u ω - D.step β' v ω =
      (β - β') * D.σ ω + ∫ y, (D.incr u y - D.incr v y) ∂D.κ ω := by
    unfold step
    rw [integral_sub ((D.incr_bm hu).integrable _) ((D.incr_bm hv).integrable _)]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.σ_nonneg ω)]
  · exact (norm_integral_le_integral_norm _).trans
      (kernel_mono ((D.incr_bm hu).sub (D.incr_bm hv)).norm (hu.sub hv).norm
        (D.incr_sub_le u v) ω)

theorem step_cont {β : ℂ} {u : Ω → ℂ} (hu : BM u) : Continuous (D.step β u) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp D.σ_cont)).add (D.feller _ (D.incr_bm hu))

/-- The iterates, starting from zero. -/
def approx (β : ℂ) : ℕ → Ω → ℂ
  | 0 => 0
  | n + 1 => D.step β (approx β n)

theorem approx_spec (β : ℂ) (n : ℕ) :
    Continuous (D.approx β n) ∧ ∀ ω, ‖D.approx β n ω‖ ≤ ‖β‖ * D.a ω := by
  induction n with
  | zero =>
    exact ⟨continuous_const, fun ω => by
      simpa [approx] using mul_nonneg (norm_nonneg β) (D.a_nonneg ω)⟩
  | succ n ih =>
    have hb : BM (D.approx β n) := ⟨ih.1.measurable, ‖β‖ * D.A, fun ω =>
      (ih.2 ω).trans (mul_le_mul_of_nonneg_left (D.a_le ω) (norm_nonneg _))⟩
    refine ⟨D.step_cont hb, fun ω => ?_⟩
    have h := D.step_sub_le (β := β) (β' := 0) hb (BM.const (0:ℂ)) ω
    have h0 : D.step 0 (fun _ => (0:ℂ)) ω = 0 := by simp [step, incr, tsoft_ofReal]
    rw [h0, sub_zero, sub_zero] at h
    refine h.trans ?_
    rw [D.green ω, mul_add, ← integral_const_mul]
    refine add_le_add le_rfl ?_
    simp only [sub_zero]
    exact kernel_mono (κ := D.κ) hb.norm ((BM.const ‖β‖).mul D.ha) ih.2 ω

theorem approx_bm (β : ℂ) (n : ℕ) : BM (D.approx β n) :=
  ⟨(D.approx_spec β n).1.measurable, ‖β‖ * D.A, fun ω => ((D.approx_spec β n).2 ω).trans
    (mul_le_mul_of_nonneg_left (D.a_le ω) (norm_nonneg _))⟩

/-- Two values of β. -/
theorem approx_sub_le (β β' : ℂ) (n : ℕ) (ω : Ω) :
    ‖D.approx β n ω - D.approx β' n ω‖ ≤ ‖β - β'‖ * D.a ω := by
  induction n generalizing ω with
  | zero => simpa [approx] using mul_nonneg (norm_nonneg (β - β')) (D.a_nonneg ω)
  | succ n ih =>
    refine (D.step_sub_le (D.approx_bm β n) (D.approx_bm β' n) ω).trans ?_
    rw [D.green ω, mul_add, ← integral_const_mul]
    refine add_le_add le_rfl ?_
    exact kernel_mono (κ := D.κ) ((D.approx_bm β n).sub (D.approx_bm β' n)).norm
      ((BM.const ‖β - β'‖).mul D.ha) ih ω

/-- The terms Kⁿσ. -/
def green_term (n : ℕ) (ω : Ω) : ℝ := iter D.κ (fun _ => 1) D.σ n ω

theorem hasSum_green (ω : Ω) : HasSum (fun n => D.green_term n ω) (D.a ω) :=
  hasSum_iter D.absorbs (BM.const 1) (fun _ => zero_le_one) (fun _ => le_rfl) D.ha D.a_nonneg
    D.hσ D.σ_nonneg (fun ω => by simpa using D.green ω) ω

theorem approx_succ_le (β : ℂ) (n : ℕ) (ω : Ω) :
    ‖D.approx β n ω - D.approx β (n+1) ω‖ ≤ ‖β‖ * D.green_term n ω := by
  induction n generalizing ω with
  | zero =>
    simp only [approx, step, green_term, iter]
    have : ∫ y, D.incr (0 : Ω → ℂ) y ∂D.κ ω = 0 := by simp [incr, tsoft_ofReal]
    simp [this, abs_of_nonneg (D.σ_nonneg ω)]
  | succ n ih =>
    refine (D.step_sub_le (β := β) (β' := β) (D.approx_bm β n) (D.approx_bm β (n+1)) ω).trans ?_
    have hg : BM (D.green_term n) := (BM.const (1:ℝ)).iter D.hσ n
    simp only [sub_self, norm_zero, zero_mul, zero_add]
    refine (kernel_mono ((D.approx_bm β n).sub (D.approx_bm β (n+1))).norm
      ((BM.const ‖β‖).mul hg) ih ω).trans ?_
    rw [integral_const_mul]
    simp [green_term, iter]

theorem summable_bound (β : ℂ) (ω : Ω) : Summable fun n => ‖β‖ * D.green_term n ω :=
  (D.hasSum_green ω).summable.mul_left _

/-- The solution for complex β. -/
def csol (β : ℂ) (ω : Ω) : ℂ := limUnder atTop fun n => D.approx β n ω

theorem tendsto_approx (β : ℂ) (ω : Ω) :
    Tendsto (fun n => D.approx β n ω) atTop (𝓝 (D.csol β ω)) :=
  (cauchySeq_of_dist_le_of_summable _ (fun n => by
    rw [dist_eq_norm]; exact D.approx_succ_le β n ω) (D.summable_bound β ω)).tendsto_limUnder

theorem approx_tail (β : ℂ) (n : ℕ) (ω : Ω) :
    dist (D.approx β n ω) (D.csol β ω) ≤ ‖β‖ * ∑' m, D.green_term (m + n) ω := by
  have h := dist_le_tsum_of_dist_le_of_tendsto _ (fun n => by
    rw [dist_eq_norm]; exact D.approx_succ_le β n ω) (D.summable_bound β ω)
    (D.tendsto_approx β ω) n
  simp only [tsum_mul_left] at h
  simpa only [add_comm n] using h

theorem csol_le (β : ℂ) (ω : Ω) : ‖D.csol β ω‖ ≤ ‖β‖ * D.a ω :=
  le_of_tendsto' (D.tendsto_approx β ω).norm fun n => (D.approx_spec β n).2 ω

theorem csol_sub_le (β β' : ℂ) (ω : Ω) : ‖D.csol β ω - D.csol β' ω‖ ≤ ‖β - β'‖ * D.a ω :=
  le_of_tendsto' ((D.tendsto_approx β ω).sub (D.tendsto_approx β' ω)).norm
    fun n => D.approx_sub_le β β' n ω

theorem csol_bm (β : ℂ) : BM (D.csol β) :=
  ⟨measurable_of_tendsto_metrizable (fun n => (D.approx_bm β n).meas)
    (tendsto_pi_nhds.2 (D.tendsto_approx β)), ‖β‖ * D.A, fun ω => (D.csol_le β ω).trans
      (mul_le_mul_of_nonneg_left (D.a_le ω) (norm_nonneg _))⟩

theorem csol_eq (β : ℂ) (ω : Ω) : D.csol β ω = D.step β (D.csol β) ω := by
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (D.tendsto_approx β ω)) ?_
  refine tendsto_const_nhds.add ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖β‖ * D.A)
    (fun n => (D.incr_bm (D.approx_bm β n)).meas.aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun y => (D.incr_le _ y).trans (((D.approx_spec β n).2 y).trans
      (mul_le_mul_of_nonneg_left (D.a_le y) (norm_nonneg _))))
    (Eventually.of_forall fun y => ?_)
  exact ((continuous_tsoft.tendsto _).comp ((D.tendsto_approx β y).const_add _)).sub_const _

theorem csol_cont (β : ℂ) : Continuous (D.csol β) := by
  have h : D.csol β = D.step β (D.csol β) := funext (D.csol_eq β)
  rw [h]
  exact D.step_cont (D.csol_bm β)

/-- Real β give real iterates. -/
theorem approx_real (b : ℝ) (n : ℕ) (ω : Ω) : (D.approx b n ω).im = 0 := by
  induction n generalizing ω with
  | zero => simp [approx]
  | succ n ih =>
    have he : ∀ y, D.incr (D.approx b n) y =
        ((soft (D.l0 y + (D.approx b n y).re) - soft (D.l0 y) : ℝ) : ℂ) := by
      intro y
      have : D.approx b n y = ((D.approx b n y).re : ℂ) := Complex.ext rfl (by simp [ih y])
      rw [incr, this, ← Complex.ofReal_add, tsoft_ofReal]
      push_cast
      simp
    simp only [approx, step, he]
    rw [integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_im]

theorem csol_real (b : ℝ) (ω : Ω) : (D.csol b ω).im = 0 :=
  tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (D.tendsto_approx b ω))
    (by simp [Function.comp_def, D.approx_real])

theorem abs_im_approx_le (β : ℂ) (n : ℕ) (ω : Ω) :
    |(D.approx β n ω).im| ≤ |β.im| * D.A := by
  have h := D.approx_sub_le β (β.re : ℂ) n ω
  have hβ : ‖β - (β.re : ℂ)‖ = |β.im| := by
    have : β - (β.re : ℂ) = (β.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hβ] at h
  have h2 : (D.approx β n ω).im = (D.approx β n ω - D.approx (β.re : ℂ) n ω).im := by
    rw [Complex.sub_im, D.approx_real, sub_zero]
  rw [h2]
  exact ((Complex.abs_im_le_norm _).trans h).trans
    (mul_le_mul_of_nonneg_left (D.a_le ω) (abs_nonneg _))

theorem abs_im_csol_le (β : ℂ) (ω : Ω) : |(D.csol β ω).im| ≤ |β.im| * D.A :=
  le_of_tendsto' ((Complex.continuous_im.tendsto _).comp (D.tendsto_approx β ω)).abs
    fun n => D.abs_im_approx_le β n ω

/-- The strip of β on which everything is holomorphic. -/
def domain : Set ℂ := {β | |β.im| * D.A < Real.pi / 2}

theorem isOpen_domain : IsOpen D.domain :=
  isOpen_lt (by fun_prop) continuous_const

theorem ofReal_mem_domain (b : ℝ) : (b:ℂ) ∈ D.domain := by
  simp only [domain, mem_ofPred_eq, Complex.ofReal_im, abs_zero, zero_mul]
  positivity

theorem bm_of_cbcf (f : Ω →ᵇ ℂ) : BM f := ⟨f.continuous.measurable, ‖f‖, f.norm_coe_le_norm⟩

/-- Integration against κ ω as a functional on bounded continuous functions. -/
def pair (ω : Ω) : (Ω →ᵇ ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ y, f y ∂D.κ ω
      map_add' := fun f g => integral_add ((bm_of_cbcf f).integrable _) ((bm_of_cbcf g).integrable _)
      map_smul' := fun c f => integral_const_mul c _ } 1
    fun f => by
      rw [one_mul]
      exact norm_kernel_le (norm_nonneg _) f.norm_coe_le_norm ω

theorem pair_apply (ω : Ω) (f : Ω →ᵇ ℂ) : D.pair ω f = ∫ y, f y ∂D.κ ω := rfl

/-- Integrals of the increments of a holomorphic family. -/
theorem step_holomorphic {u : ℂ → Ω → ℂ} (hc : ∀ β, Continuous (u β))
    (hb : ∀ β ω, ‖u β ω‖ ≤ ‖β‖ * D.A) (hi : ∀ β ω, |(u β ω).im| ≤ |β.im| * D.A)
    (hd : ∀ ω, DifferentiableOn ℂ (fun β => u β ω) D.domain) (ω : Ω) :
    DifferentiableOn ℂ (fun β => D.step β (u β) ω) D.domain := by
  let N : ℂ → Ω →ᵇ ℂ := fun β => .ofNormedAddCommGroup (D.incr (u β)) (D.incr_cont (hc β))
    (‖β‖ * D.A) fun y => (D.incr_le _ y).trans (hb β y)
  have hN : DifferentiableOn ℂ N D.domain := by
    refine differentiableOn_uniform D.isOpen_domain (fun z _ => ⟨(‖z‖ + 1) * D.A, ?_⟩)
      fun y β hβ => ?_
    · filter_upwards [ball_mem_nhds z one_pos] with w hw
      refine (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
        (mul_nonneg (norm_nonneg w) D.A_nonneg) _).trans ?_
      have := norm_sub_norm_le w z
      rw [mem_ball, dist_eq_norm] at hw
      exact mul_le_mul_of_nonneg_right (by linarith) D.A_nonneg
    · have hm : |((D.l0 y : ℂ) + u β y).im| < Real.pi / 2 := by
        rw [Complex.add_im, Complex.ofReal_im, zero_add]
        exact (hi β y).trans_lt hβ
      have h1 := (hd y β hβ).const_add (D.l0 y : ℂ)
      exact ((hasDerivAt_tsoft hm).differentiableAt.comp_differentiableWithinAt β h1).sub_const _
  have h := (D.pair ω).differentiable.comp_differentiableOn hN
  exact (differentiableOn_id.mul_const _).add h

theorem approx_holomorphic (n : ℕ) (ω : Ω) :
    DifferentiableOn ℂ (fun β => D.approx β n ω) D.domain := by
  induction n generalizing ω with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    exact D.step_holomorphic (fun β => (D.approx_spec β n).1)
      (fun β ω => ((D.approx_spec β n).2 ω).trans
        (mul_le_mul_of_nonneg_left (D.a_le ω) (norm_nonneg _)))
      (fun β ω => D.abs_im_approx_le β n ω) ih ω

theorem csol_holomorphic (ω : Ω) : DifferentiableOn ℂ (fun β => D.csol β ω) D.domain := by
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop) (F := fun n β => D.approx β n ω)
    ?_ (Eventually.of_forall fun n => D.approx_holomorphic n ω) D.isOpen_domain
  refine TendstoLocallyUniformly.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε z
  have ht : Tendsto (fun n => (‖z‖ + 1) * ∑' m, D.green_term (m + n) ω) atTop (𝓝 0) := by
    simpa using (tendsto_sum_nat_add fun n => D.green_term n ω).const_mul (‖z‖ + 1)
  refine ⟨ball z 1, ball_mem_nhds z one_pos, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn w hw
  rw [dist_comm]
  refine (D.approx_tail w n ω).trans_lt (lt_of_le_of_lt ?_ hn)
  have h1 := norm_sub_norm_le w z
  rw [mem_ball, dist_eq_norm] at hw
  refine mul_le_mul_of_nonneg_right (by linarith) (tsum_nonneg fun m => ?_)
  exact iter_nonneg (fun _ => zero_le_one) D.σ_nonneg _ _

/-- The solution as a bounded continuous function. -/
def cbsol (β : ℂ) : Ω →ᵇ ℂ :=
  .ofNormedAddCommGroup (D.csol β) (D.csol_cont β) (‖β‖ * D.A) fun ω =>
    (D.csol_le β ω).trans (mul_le_mul_of_nonneg_left (D.a_le ω) (norm_nonneg _))

theorem cbsol_apply (β : ℂ) (ω : Ω) : D.cbsol β ω = D.csol β ω := rfl

/-- Holomorphy in the uniform norm on a strip about the real axis. -/
theorem cbsol_holomorphic : DifferentiableOn ℂ D.cbsol D.domain := by
  refine differentiableOn_uniform D.isOpen_domain (fun z _ => ⟨(‖z‖ + 1) * D.A, ?_⟩)
    D.csol_holomorphic
  filter_upwards [ball_mem_nhds z one_pos] with w hw
  refine (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (norm_nonneg w) D.A_nonneg) _).trans ?_
  have := norm_sub_norm_le w z
  rw [mem_ball, dist_eq_norm] at hw
  exact mul_le_mul_of_nonneg_right (by linarith) D.A_nonneg

/-- The real solution u(β) = l(β) - l⁰ for real β. -/
def sol (β : ℝ) : Ω →ᵇ ℝ :=
  (Complex.reCLM.compLeftContinuousBounded Ω) (D.cbsol β)

theorem ofReal_sol (β : ℝ) (ω : Ω) : (D.sol β ω : ℂ) = D.csol β ω :=
  Complex.ext rfl (by simp [D.csol_real β ω])

theorem analytic_sol : AnalyticOnNhd ℝ D.sol univ := by
  intro b _
  have h1 : AnalyticAt ℂ D.cbsol (b:ℂ) :=
    D.cbsol_holomorphic.analyticAt (D.isOpen_domain.mem_nhds (D.ofReal_mem_domain b))
  have h2 : AnalyticAt ℝ (fun x : ℝ => D.cbsol x) b :=
    (h1.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt b)
  exact ((Complex.reCLM.compLeftContinuousBounded Ω).analyticAt _).comp h2

theorem abs_sol_le (β : ℝ) (ω : Ω) : |D.sol β ω| ≤ |β| * D.a ω := by
  have h := D.csol_le β ω
  rwa [← D.ofReal_sol, Complex.norm_real, Complex.norm_real] at h

theorem abs_sol_sub_le (β β' : ℝ) (ω : Ω) :
    |D.sol β ω - D.sol β' ω| ≤ |β - β'| * D.a ω := by
  have h := D.csol_sub_le β β' ω
  rwa [← D.ofReal_sol, ← D.ofReal_sol, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real] at h

theorem bm_of_bcf (f : Ω →ᵇ ℝ) : BM f := ⟨f.continuous.measurable, ‖f‖, f.norm_coe_le_norm⟩

/-- The increment of h for real u. -/
def rincr (u : Ω → ℝ) (y : Ω) : ℝ := soft (D.l0 y + u y) - soft (D.l0 y)

theorem rincr_sub_le (u v : Ω → ℝ) (y : Ω) : |D.rincr u y - D.rincr v y| ≤ |u y - v y| := by
  have h := soft_lipschitz (D.l0 y + u y) (D.l0 y + v y)
  simpa [rincr] using h

theorem rincr_bm {u : Ω → ℝ} (hu : BM u) : BM (D.rincr u) := by
  obtain ⟨M, hM⟩ := hu.bdd
  refine ⟨(continuous_soft.measurable.comp (D.l0_cont.measurable.add hu.meas)).sub
    (continuous_soft.measurable.comp D.l0_cont.measurable), M, fun ω => ?_⟩
  have h := D.rincr_sub_le u 0 ω
  simp only [rincr, Pi.zero_apply, add_zero, sub_self, sub_zero] at h
  exact h.trans (hM ω)

theorem sol_eq (β : ℝ) (ω : Ω) :
    D.sol β ω = β * D.σ ω + ∫ y, D.rincr (D.sol β) y ∂D.κ ω := by
  have h := D.csol_eq β ω
  have hi : ∀ y, D.incr (D.csol β) y = ((D.rincr (D.sol β) y : ℝ) : ℂ) := by
    intro y
    rw [incr, ← D.ofReal_sol, ← Complex.ofReal_add, tsoft_ofReal, rincr]
    push_cast
    ring
  rw [step] at h
  simp only [hi] at h
  rw [integral_complex_ofReal, ← D.ofReal_sol] at h
  exact_mod_cast h

/-- Uniqueness among all bounded measurable real increments. -/
theorem sol_unique {β : ℝ} {u : Ω → ℝ} (hu : BM u)
    (h : ∀ ω, u ω = β * D.σ ω + ∫ y, D.rincr u y ∂D.κ ω) : u = D.sol β := by
  have hs := bm_of_bcf (D.sol β)
  refine eq_of_norm_le D.absorbs hu hs fun ω => ?_
  have he : u ω - D.sol β ω = ∫ y, (D.rincr u y - D.rincr (D.sol β) y) ∂D.κ ω := by
    rw [integral_sub ((D.rincr_bm hu).integrable _) ((D.rincr_bm hs).integrable _), h ω,
      D.sol_eq β ω]
    ring
  rw [he]
  exact (norm_integral_le_integral_norm _).trans
    (kernel_mono ((D.rincr_bm hu).sub (D.rincr_bm hs)).norm (hu.sub hs).norm
      (D.rincr_sub_le _ _) ω)

/-- Translation to the equation l = β σ + K h(l). -/
theorem integral_soft {u : Ω → ℝ} (hu : BM u) (ω : Ω) :
    ∫ y, soft (D.l0 y + u y) ∂D.κ ω = D.l0 ω + ∫ y, D.rincr u y ∂D.κ ω := by
  conv_rhs => rw [D.l0_eq ω]
  rw [← integral_add (D.l0_int ω) ((D.rincr_bm hu).integrable _)]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp [rincr])

#print axioms cbsol_holomorphic
#print axioms analytic_sol
#print axioms sol_eq
#print axioms sol_unique
#print axioms abs_sol_le
#print axioms integral_soft
end Table
end XXZ.AnnalsGibbs.TBA
end
