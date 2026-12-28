import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Positive kernels of mass at most one with an absorbing boundary.

Here κ is a kernel on Ω and (K f)(ω) = ∫ f dκ(ω).  The one assumption that
replaces the probabilistic argument of the manuscript is `Absorbs`: a bounded
d ≥ 0 with d ≤ K d vanishes.  Comparison, uniqueness, the convergence of
Neumann series on a given source and the bound for G K (1-q) follow from it.
No bounded inverse of I - K is assumed, and none exists for the walk.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace XXZ.AnnalsGibbs.TBA

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bounded measurable functions, bounded everywhere rather than almost everywhere. -/
structure BM {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (f : Ω → E) : Prop where
  meas : Measurable f
  bdd : ∃ M, ∀ ω, ‖f ω‖ ≤ M

namespace BM
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {f g : Ω → E}

omit [BorelSpace E] [SecondCountableTopology E] in
theorem exists_nonneg (hf : BM f) : ∃ M, 0 ≤ M ∧ ∀ ω, ‖f ω‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact ⟨max M 0, le_max_right _ _, fun ω => (hM ω).trans (le_max_left _ _)⟩

omit [BorelSpace E] [SecondCountableTopology E] in
theorem const (c : E) : BM fun _ : Ω => c := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem integrable (hf : BM f) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact Integrable.of_bound hf.meas.aestronglyMeasurable M (Eventually.of_forall hM)

theorem add (hf : BM f) (hg : BM g) : BM fun ω => f ω + g ω := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, M + N, fun ω => (norm_add_le _ _).trans (add_le_add (hM ω) (hN ω))⟩

theorem sub (hf : BM f) (hg : BM g) : BM fun ω => f ω - g ω := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hg.bdd
  exact ⟨hf.meas.sub hg.meas, M + N, fun ω => (norm_sub_le _ _).trans (add_le_add (hM ω) (hN ω))⟩

omit [SecondCountableTopology E] in
theorem norm (hf : BM f) : BM fun ω => ‖f ω‖ := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact ⟨hf.meas.norm, M, fun ω => by simpa using hM ω⟩

theorem mul {𝕜 : Type*} [RCLike 𝕜] {f g : Ω → 𝕜} (hf : BM f) (hg : BM g) :
    BM fun ω => f ω * g ω := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg
  obtain ⟨N, _, hN⟩ := hg.exists_nonneg
  refine ⟨hf.meas.mul hg.meas, M * N, fun ω => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM ω) (hN ω) (norm_nonneg _) hM0

theorem max_zero {f : Ω → ℝ} (hf : BM f) : BM fun ω => max (f ω) 0 := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg
  refine ⟨hf.meas.max measurable_const, M, fun ω => ?_⟩
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hM ω)) hM0

theorem of_le {f g : Ω → ℝ} (hf : Measurable f) (hg : BM g) (h0 : ∀ ω, 0 ≤ f ω)
    (h : ∀ ω, f ω ≤ g ω) : BM f := by
  obtain ⟨M, hM⟩ := hg.bdd
  exact ⟨hf, M, fun ω => by
    rw [Real.norm_of_nonneg (h0 ω)]
    exact ((h ω).trans (le_abs_self _)).trans (hM ω)⟩
end BM

/-- Mass at most one at every point. -/
class IsSubMarkov (κ : Kernel Ω Ω) : Prop where
  mass_le : ∀ ω, κ ω univ ≤ 1

instance (κ : Kernel Ω Ω) [h : IsSubMarkov κ] : IsFiniteKernel κ :=
  ⟨⟨1, ENNReal.one_lt_top, h.mass_le⟩⟩

/-- Bounded nonnegative subharmonic functions vanish. -/
def Absorbs (κ : Kernel Ω Ω) : Prop :=
  ∀ d : Ω → ℝ, BM d → (∀ ω, 0 ≤ d ω) → (∀ ω, d ω ≤ ∫ y, d y ∂κ ω) → ∀ ω, d ω = 0

variable {κ : Kernel Ω Ω} [IsSubMarkov κ]

theorem mass_real_le (ω : Ω) : (κ ω).real univ ≤ 1 := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using IsSubMarkov.mass_le ω)

theorem norm_kernel_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ y, ‖f y‖ ≤ M) (ω : Ω) : ‖∫ y, f y ∂κ ω‖ ≤ M := by
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hM)).trans ?_
  exact mul_le_of_le_one_right hM0 (mass_real_le ω)

theorem BM.kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : Ω → E} (hf : BM f) :
    BM fun ω => ∫ y, f y ∂κ ω := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg
  exact ⟨hf.meas.stronglyMeasurable.integral_kernel.measurable, M, norm_kernel_le hM0 hM⟩

theorem kernel_mono {f g : Ω → ℝ} (hf : BM f) (hg : BM g) (h : ∀ y, f y ≤ g y) (ω : Ω) :
    ∫ y, f y ∂κ ω ≤ ∫ y, g y ∂κ ω :=
  integral_mono (hf.integrable _) (hg.integrable _) h

omit [IsSubMarkov κ] in
/-- Comparison: a bounded v with v ≤ K v₊ is nonpositive. -/
theorem nonpos_of_le (hκ : Absorbs κ) {v : Ω → ℝ} (hv : BM v)
    (h : ∀ ω, v ω ≤ ∫ y, max (v y) 0 ∂κ ω) (ω : Ω) : v ω ≤ 0 := by
  have h0 := hκ (fun ω => max (v ω) 0) hv.max_zero (fun ω => le_max_right _ _)
    (fun ω => max_le (h ω) (integral_nonneg fun y => le_max_right _ _)) ω
  exact (le_max_left _ _).trans h0.le

omit [IsSubMarkov κ] in
theorem le_of_sub_le (hκ : Absorbs κ) {u v : Ω → ℝ} (hu : BM u) (hv : BM v)
    (h : ∀ ω, u ω - v ω ≤ ∫ y, max (u y - v y) 0 ∂κ ω) (ω : Ω) : u ω ≤ v ω :=
  sub_nonpos.1 (nonpos_of_le hκ (hu.sub hv) h ω)

omit [IsSubMarkov κ] in
/-- Uniqueness: |u - v| ≤ K |u - v| forces u = v. -/
theorem eq_of_norm_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (hκ : Absorbs κ) {u v : Ω → E}
    (hu : BM u) (hv : BM v) (h : ∀ ω, ‖u ω - v ω‖ ≤ ∫ y, ‖u y - v y‖ ∂κ ω) : u = v := by
  funext ω
  exact sub_eq_zero.1 (norm_eq_zero.1
    (hκ (fun ω => ‖u ω - v ω‖) (hu.sub hv).norm (fun _ => norm_nonneg _) h ω))

/-- The n-th iterate of f ↦ K (q f). -/
def iter (κ : Kernel Ω Ω) (q f : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => f
  | n + 1 => fun ω => ∫ y, q y * iter κ q f n y ∂κ ω

section Iterates
variable {q f g a σ : Ω → ℝ}

theorem BM.iter (hq : BM q) (hf : BM f) (n : ℕ) : BM (iter κ q f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (hq.mul ih).kernel

omit [IsSubMarkov κ] in
theorem iter_nonneg (hq0 : ∀ y, 0 ≤ q y) (hf : ∀ y, 0 ≤ f y) (n : ℕ) (ω : Ω) :
    0 ≤ iter κ q f n ω := by
  induction n generalizing ω with
  | zero => exact hf ω
  | succ n ih => exact integral_nonneg fun y => mul_nonneg (hq0 y) (ih y)

theorem iter_mono (hq : BM q) (hq0 : ∀ y, 0 ≤ q y) (hf : BM f) (hg : BM g)
    (h : ∀ y, f y ≤ g y) (n : ℕ) (ω : Ω) : iter κ q f n ω ≤ iter κ q g n ω := by
  induction n generalizing ω with
  | zero => exact h ω
  | succ n ih =>
    exact kernel_mono (hq.mul (hq.iter hf n)) (hq.mul (hq.iter hg n))
      (fun y => mul_le_mul_of_nonneg_left (ih y) (hq0 y)) ω

theorem iter_add (hq : BM q) (hf : BM f) (hg : BM g) (n : ℕ) (ω : Ω) :
    iter κ q (fun y => f y + g y) n ω = iter κ q f n ω + iter κ q g n ω := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    simp only [iter, ih, mul_add]
    exact integral_add ((hq.mul (hq.iter hf n)).integrable _) ((hq.mul (hq.iter hg n)).integrable _)

omit [IsSubMarkov κ] in
theorem iter_succ' (n : ℕ) :
    iter κ q f (n + 1) = iter κ q (fun ω => ∫ y, q y * f y ∂κ ω) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext ω
    change ∫ y, q y * iter κ q f (n+1) y ∂κ ω = _
    rw [ih]
    rfl

/-- Iterates of a bounded nonnegative superharmonic function tend to zero.  In
the manuscript this is the vanishing survival probability. -/
theorem tendsto_iter (hκ : Absorbs κ) (hq : BM q) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1)
    (ha : BM a) (ha0 : ∀ y, 0 ≤ a y) (hs : ∀ ω, ∫ y, q y * a y ∂κ ω ≤ a ω) (ω : Ω) :
    Tendsto (fun n => iter κ q a n ω) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := ha.exists_nonneg
  have hanti : ∀ ω, Antitone fun n => iter κ q a n ω := by
    intro ω
    refine antitone_nat_of_succ_le fun n => ?_
    rw [iter_succ']
    exact iter_mono hq hq0 (hq.mul ha).kernel ha hs n ω
  have hle : ∀ n ω, iter κ q a n ω ≤ M := fun n ω =>
    (hanti ω (Nat.zero_le n)).trans ((le_abs_self _).trans (hM ω))
  have hlim : ∀ ω, ∃ d, Tendsto (fun n => iter κ q a n ω) atTop (𝓝 d) := fun ω =>
    ⟨_, tendsto_atTop_ciInf (hanti ω) ⟨0, by rintro _ ⟨n, rfl⟩; exact iter_nonneg hq0 ha0 n ω⟩⟩
  choose d hd using hlim
  have hd0 : ∀ ω, 0 ≤ d ω := fun ω =>
    ge_of_tendsto' (hd ω) fun n => iter_nonneg hq0 ha0 n ω
  have hdM : ∀ ω, d ω ≤ M := fun ω => le_of_tendsto' (hd ω) fun n => hle n ω
  have hdm : BM d := by
    refine ⟨measurable_of_tendsto_metrizable (fun n => (hq.iter ha n).meas) (tendsto_pi_nhds.2 hd),
      M, fun ω => ?_⟩
    rw [Real.norm_of_nonneg (hd0 ω)]
    exact hdM ω
  have hfix : ∀ ω, d ω = ∫ y, q y * d y ∂κ ω := by
    intro ω
    have h1 : Tendsto (fun n => iter κ q a (n+1) ω) atTop (𝓝 (∫ y, q y * d y ∂κ ω)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M)
        (fun n => (hq.mul (hq.iter ha n)).meas.aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun y => ?_)
        (Eventually.of_forall fun y => (hd y).const_mul (q y))
      rw [Real.norm_of_nonneg (mul_nonneg (hq0 y) (iter_nonneg hq0 ha0 n y))]
      exact (mul_le_of_le_one_left (iter_nonneg hq0 ha0 n y) (hq1 y)).trans (hle n y)
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hd ω)) h1
  have hz := hκ d hdm hd0 fun ω => by
    conv_lhs => rw [hfix ω]
    exact kernel_mono (hq.mul hdm) hdm (fun y => mul_le_of_le_one_left (hd0 y) (hq1 y)) ω
  simpa [hz ω] using hd ω

/-- A bounded nonnegative solution of a = σ + K (q a) is the sum of its Neumann series. -/
theorem hasSum_iter (hκ : Absorbs κ) (hq : BM q) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1)
    (ha : BM a) (ha0 : ∀ y, 0 ≤ a y) (hσ : BM σ) (hσ0 : ∀ y, 0 ≤ σ y)
    (h : ∀ ω, a ω = σ ω + ∫ y, q y * a y ∂κ ω) (ω : Ω) :
    HasSum (fun n => iter κ q σ n ω) (a ω) := by
  have hstep : ∀ n ω, iter κ q a n ω = iter κ q σ n ω + iter κ q a (n+1) ω := by
    intro n ω
    rw [iter_succ', ← iter_add hq hσ (hq.mul ha).kernel]
    congr 1
    funext y
    exact h y
  have hsum : ∀ N, ∑ n ∈ Finset.range N, iter κ q σ n ω = a ω - iter κ q a N ω := by
    intro N
    induction N with
    | zero => simp [iter]
    | succ N ih => rw [Finset.sum_range_succ, ih]; linarith [hstep N ω]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => iter_nonneg hq0 hσ0 n ω)]
  simp only [hsum]
  have := tendsto_iter hκ hq hq0 hq1 ha ha0
    (fun ω => by linarith [h ω, hσ0 ω]) ω
  simpa using this.const_sub (a ω)

/-- The bound for G K (1-q) on bounded inputs. -/
theorem sum_iter_defect_le (hκ : Absorbs κ) (hq : BM q) (hq0 : ∀ y, 0 ≤ q y)
    (hq1 : ∀ y, q y ≤ 1) (ω : Ω) :
    Summable (fun n => iter κ q (fun ω => ∫ y, (1 - q y) ∂κ ω) n ω) ∧
      ∑' n, iter κ q (fun ω => ∫ y, (1 - q y) ∂κ ω) n ω ≤ 1 := by
  have h1 : BM fun _ : Ω => (1:ℝ) := BM.const 1
  have hd : BM fun ω => ∫ y, (1 - q y) ∂κ ω := (h1.sub hq).kernel
  have hd0 : ∀ ω, 0 ≤ ∫ y, (1 - q y) ∂κ ω := fun ω =>
    integral_nonneg fun y => sub_nonneg.2 (hq1 y)
  have hs : BM fun ω => 1 - ∫ y, q y * 1 ∂κ ω := h1.sub (hq.mul h1).kernel
  have hle : ∀ ω, ∫ y, (1 - q y) ∂κ ω ≤ 1 - ∫ y, q y * 1 ∂κ ω := by
    intro ω
    have : ∫ y, (1 - q y) ∂κ ω = (κ ω).real univ - ∫ y, q y * 1 ∂κ ω := by
      simp only [mul_one]
      rw [integral_sub (integrable_const _) (hq.integrable _)]
      simp
    rw [this]
    linarith [mass_real_le (κ := κ) ω]
  have hG := hasSum_iter hκ hq hq0 hq1 h1 (fun _ => zero_le_one) hs
    (fun ω => (hd0 ω).trans (hle ω)) (fun ω => by ring) ω
  have hb : ∀ n, iter κ q (fun ω => ∫ y, (1 - q y) ∂κ ω) n ω ≤
      iter κ q (fun ω => 1 - ∫ y, q y * 1 ∂κ ω) n ω := fun n => iter_mono hq hq0 hd hs hle n ω
  have hS := Summable.of_nonneg_of_le (fun n => iter_nonneg hq0 hd0 n ω) hb hG.summable
  exact ⟨hS, (hS.tsum_le_tsum hb hG.summable).trans hG.tsum_eq.le⟩
end Iterates

#print axioms nonpos_of_le
#print axioms eq_of_norm_le
#print axioms tendsto_iter
#print axioms hasSum_iter
#print axioms sum_iter_defect_le
end XXZ.AnnalsGibbs.TBA
end
