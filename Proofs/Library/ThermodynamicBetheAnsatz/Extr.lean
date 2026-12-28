import AnnalsGibbs.ClaudeTBAPotC
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
Subsequences for Section 5.1.  The sphere is metrizable, bounded sequences of measures on it have weakly convergent
subsequences, and smallness in probability of countably many error functions can be tested on deterministic choices of
the samples with summable errors.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open scoped LogQuad

/-! ### The sphere -/

/-- w ↦ (w, 1)/(1+|w|²), zero at infinity. -/
def sphEmb (p : OnePoint ℂ) : ℂ × ℝ := p.elim (0, 0) fun w => (((1 + ‖w‖^2)⁻¹ : ℝ) • w, (1 + ‖w‖^2)⁻¹)

theorem sphEmb_cont : Continuous sphEmb := by
  unfold sphEmb
  rw [OnePoint.continuous_iff]
  constructor
  · simp only [OnePoint.elim_infty, OnePoint.elim_some]
    rw [coclosedCompact_eq_cocompact]
    have hn : Tendsto (fun w : ℂ => ‖w‖⁻¹) (cocompact ℂ) (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
    have hb : ∀ w : ℂ, (1 + ‖w‖^2)⁻¹ * ‖w‖ ≤ ‖w‖⁻¹ := by
      intro w
      rcases (norm_nonneg w).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [inv_mul_le_iff₀ (by positivity)]
        rw [← div_eq_mul_inv, le_div_iff₀ h]
        nlinarith
    refine Tendsto.prodMk_nhds ?_ ?_
    · refine squeeze_zero_norm (fun w => ?_) hn
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact hb w
    · refine squeeze_zero' (Eventually.of_forall fun w => by positivity) ?_ hn
      filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with w hw
      refine le_trans ?_ (hb w)
      have : 0 ≤ (1 + ‖w‖^2)⁻¹ := by positivity
      nlinarith
  · simp only [OnePoint.elim_some]
    have h1 : Continuous fun w : ℂ => (1 + ‖w‖^2)⁻¹ :=
      (by fun_prop : Continuous fun w : ℂ => 1 + ‖w‖^2).inv₀ fun w => by positivity
    exact (h1.smul continuous_id).prodMk h1

theorem sphEmb_inj : Function.Injective sphEmb := by
  intro p q h
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have h2 : (0:ℝ) = (1 + ‖w‖^2)⁻¹ := congrArg Prod.snd h
      have : 0 < (1 + ‖w‖^2)⁻¹ := by positivity
      exact absurd h2 this.ne
  | coe z =>
    induction q using OnePoint.rec with
    | infty =>
      have h2 : (1 + ‖z‖^2)⁻¹ = (0:ℝ) := congrArg Prod.snd h
      have : 0 < (1 + ‖z‖^2)⁻¹ := by positivity
      exact absurd h2 this.ne'
    | coe w =>
      have h2 : (1 + ‖z‖^2)⁻¹ = (1 + ‖w‖^2)⁻¹ := congrArg Prod.snd h
      have h3 : ((1 + ‖z‖^2)⁻¹ : ℝ) • z = ((1 + ‖w‖^2)⁻¹ : ℝ) • w := congrArg Prod.fst h
      rw [h2] at h3
      have h4 : ((1 + ‖w‖^2)⁻¹ : ℝ) ≠ 0 := by positivity
      rw [smul_right_injective ℂ h4 h3]

instance : TopologicalSpace.MetrizableSpace (OnePoint ℂ) :=
  (sphEmb_cont.isClosedEmbedding sphEmb_inj).isEmbedding.metrizableSpace

instance : TopologicalSpace.SeparableSpace (OnePoint ℂ) :=
  OnePoint.denseRange_coe.separableSpace OnePoint.continuous_coe

/-- Bounded sequences of measures on the sphere have weakly convergent subsequences. -/
theorem seq_compact {m : ℕ → FiniteMeasure (OnePoint ℂ)} {C : NNReal} (hm : ∀ k, (m k).mass ≤ C) :
    ∃ (φ : ℕ → ℕ) (m₀ : FiniteMeasure (OnePoint ℂ)), StrictMono φ ∧ Tendsto (m ∘ φ) atTop (𝓝 m₀) := by
  obtain ⟨c, -, φ, hφ, h1⟩ := isCompact_Icc.tendsto_subseq (x := fun k => (m k).mass) (fun k => ⟨zero_le, hm k⟩ : ∀ k, (m k).mass ∈ Icc 0 C)
  obtain ⟨π₀, ψ, hψ, h2⟩ := CompactSpace.tendsto_subseq fun k => (m (φ k)).normalize
  refine ⟨φ ∘ ψ, c • π₀.toFiniteMeasure, hφ.comp hψ, ?_⟩
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h3 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h2) f
  have h4 : Tendsto (fun k => (((m (φ (ψ k))).mass : NNReal) : ℝ)) atTop (𝓝 (c:ℝ)) :=
    (NNReal.tendsto_coe.2 h1).comp hψ.tendsto_atTop
  have h5 := h4.mul h3
  have e : ∀ (a : NNReal) (ρ : ProbabilityMeasure (OnePoint ℂ)), ∫ x, f x ∂((a • ρ.toFiniteMeasure : FiniteMeasure (OnePoint ℂ)) : Measure (OnePoint ℂ)) =
      (a:ℝ) * ∫ x, f x ∂(ρ : Measure (OnePoint ℂ)) := by
    intro a ρ
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
    rfl
  rw [e]
  refine h5.congr fun k => ?_
  rw [← e]
  congr 1
  exact congrArg _ (FiniteMeasure.self_eq_mass_smul_normalize (m (φ (ψ k)))).symm

/-! ### Summable subsequences -/

theorem tsum_ne_top_of_le {c : ℕ → ℝ≥0∞} {i : ℕ} (h1 : ∀ k, c k ≠ ⊤) (h2 : ∀ k, i ≤ k → c k ≤ 2⁻¹ ^ k) : ∑' k, c k ≠ ⊤ := by
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := i)]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ => h1 k, ?_⟩
  have h3 : ∑' k, c (k + i) ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ k := tsum_le_tsum fun k => (h2 _ (by omega)).trans
    (pow_le_pow_right_of_le_one' (by simp) (by omega))
  refine (h3.trans_lt ?_).ne
  rw [ENNReal.tsum_geometric]
  simp

theorem extract_summable {b : ℕ → ℕ → ℝ≥0∞} (hb : ∀ i, Tendsto (b i) atTop (𝓝 0)) (hf : ∀ i k, b i k ≠ ⊤) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∑' k, b i (φ k) ≠ ⊤ := by
  have h1 : ∀ n : ℕ, ∀ᶠ k in atTop, ∀ i ≤ n, b i k ≤ 2⁻¹ ^ n := fun n =>
    (Set.finite_Iic n).eventually_all.2 fun i _ => (ENNReal.tendsto_nhds_zero.1 (hb i)) _ (ENNReal.pow_pos (by simp) n)
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_eventually h1
  exact ⟨φ, hφ, fun i => tsum_ne_top_of_le (i := i) (fun k => hf i _) fun k hk => h2 k i hk⟩

theorem ae_of_sum {X : Type*} [MeasurableSpace X] {lam : Measure X} {g : ℕ → X → ℝ≥0∞} (hm : ∀ k, AEMeasurable (g k) lam)
    (h : ∑' k, ∫⁻ x, g k x ∂lam ≠ ⊤) : ∀ᵐ x ∂lam, Tendsto (fun k => g k x) atTop (𝓝 0) := by
  have h1 : ∀ᵐ x ∂lam, ∑' k, g k x < ⊤ := ae_lt_top' (AEMeasurable.tsum hm) (by rwa [lintegral_tsum hm])
  filter_upwards [h1] with x hx using ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne

/-- If countably many errors a_i(L,ω) tend to zero in mean, then a family of events B_L has probability tending to zero
as soon as no deterministic choice ω_k ∈ B_{L_k}, L_k increasing, has summable errors for each i. -/
theorem prob_core {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {a : ℕ → ∀ L, Ω L → ℝ≥0∞} (ha : ∀ i, Tendsto (fun L => ∫⁻ ω, a i L ω ∂P L) atTop (𝓝 0))
    (hf : ∀ i L ω, a i L ω ≠ ⊤) {B : ∀ L, Set (Ω L)}
    (hB : ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)), StrictMono φ → (∀ i, ∑' k, a i (φ k) (ω k) ≠ ⊤) → ∃ k, ω k ∉ B (φ k)) :
    Tendsto (fun L => P L (B L)) atTop (𝓝 0) := by
  by_contra hcon
  rw [ENNReal.tendsto_nhds_zero] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hfr⟩ := hcon
  have h1 : ∀ n : ℕ, ∃ᶠ L in atTop, ε < P L (B L) ∧ ∫⁻ ω, ∑ i ∈ Finset.range (n+1), a i L ω ∂P L ≤ ε * 2⁻¹ ^ n := by
    intro n
    refine hfr.and_eventually ?_
    have h2 : Tendsto (fun L => ∫⁻ ω, ∑ i ∈ Finset.range (n+1), a i L ω ∂P L) atTop (𝓝 0) := by
      have h3 : Tendsto (fun L => ∑ i ∈ Finset.range (n+1), ∫⁻ ω, a i L ω ∂P L) atTop (𝓝 (∑ i ∈ Finset.range (n+1), 0)) :=
        tendsto_finsetSum _ fun i _ => ha i
      rw [Finset.sum_const_zero] at h3
      refine h3.congr fun L => ?_
      rw [lintegral_finsetSum _ fun i _ => Measurable.of_discrete]
    exact (ENNReal.tendsto_nhds_zero.1 h2) _ (ENNReal.mul_pos hε.ne' (ENNReal.pow_pos (by simp) n).ne')
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  have h3 : ∀ n, ∃ ω ∈ B (φ n), ∑ i ∈ Finset.range (n+1), a i (φ n) ω < 2⁻¹ ^ n := by
    intro n
    by_contra h4
    push Not at h4
    have h5 := mul_meas_ge_le_lintegral₀ (μ := P (φ n)) (f := fun ω => ∑ i ∈ Finset.range (n+1), a i (φ n) ω)
      Measurable.of_discrete.aemeasurable (2⁻¹ ^ n)
    have h6 : P (φ n) (B (φ n)) ≤ P (φ n) {ω | 2⁻¹ ^ n ≤ ∑ i ∈ Finset.range (n+1), a i (φ n) ω} := measure_mono fun ω hω => h4 ω hω
    have h7 : (2⁻¹ ^ n : ℝ≥0∞) * P (φ n) (B (φ n)) ≤ 2⁻¹ ^ n * ε := by
      calc _ ≤ _ := by gcongr
        _ ≤ _ := h5
        _ ≤ ε * 2⁻¹ ^ n := (h2 n).2
        _ = _ := mul_comm _ _
    have h8 : (2⁻¹ ^ n : ℝ≥0∞) ≠ 0 := (ENNReal.pow_pos (by simp) n).ne'
    have h9 : (2⁻¹ ^ n : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    exact absurd ((ENNReal.mul_le_mul_iff_right h8 h9).1 h7) (not_le.2 (h2 n).1)
  choose ω hω h4 using h3
  obtain ⟨k, hk⟩ := hB φ ω hφ fun i => tsum_ne_top_of_le (i := i) (fun k => hf i _ _) fun k hk =>
    (Finset.single_le_sum (f := fun i => a i (φ k) (ω k)) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))).trans (h4 k).le
  exact hk (hω k)

/-! ### Symmetry and the coordinate e^{iw} -/

/-- Invariance under a continuous map is preserved by weak limits. -/
theorem inv_lim {J : OnePoint ℂ → OnePoint ℂ} (hJ : Continuous J) {m : ℕ → FiniteMeasure (OnePoint ℂ)} {m₀ : FiniteMeasure (OnePoint ℂ)}
    (h : Tendsto m atTop (𝓝 m₀)) (hm : ∀ k, (m k : Measure (OnePoint ℂ)).map J = m k) : (m₀ : Measure (OnePoint ℂ)).map J = m₀ := by
  have h1 := FiniteMeasure.tendsto_map_of_tendsto_of_continuous m m₀ h hJ
  have h2 : ∀ k, (m k).map J = m k := fun k => by
    apply Subtype.ext
    rw [FiniteMeasure.val_eq_toMeasure, FiniteMeasure.toMeasure_map, hm k]; rfl
  simp only [h2] at h1
  have h3 := tendsto_nhds_unique h1 h
  have h4 := congrArg (fun ρ : FiniteMeasure (OnePoint ℂ) => (ρ : Measure (OnePoint ℂ))) h3
  simpa only [FiniteMeasure.toMeasure_map] using h4

theorem conj_cont : Continuous (OnePoint.map (starRingEnd ℂ)) := by
  have h := (Complex.conjCLE.toHomeomorph).onePointCongr.continuous
  exact h

theorem meas_elim_gen {β : Type*} [MeasurableSpace β] {a : β} {f : ℂ → β} (hf : Measurable f) :
    Measurable fun p : OnePoint ℂ => p.elim a f := by
  classical
  intro s hs
  have h2 : (fun p : OnePoint ℂ => p.elim a f) ⁻¹' s = ((↑) : ℂ → OnePoint ℂ) '' (f ⁻¹' s) ∪ {p | p = OnePoint.infty ∧ a ∈ s} := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp
    | coe w => simp
  rw [h2]
  refine (LogQuad.coe_embedding.measurableSet_image.2 (hf hs)).union ?_
  by_cases h : a ∈ s
  · simp only [h, and_true]; exact measurableSet_singleton _
  · simp only [h, and_false]; exact MeasurableSet.empty

open Axis in
/-- The inverse of e^{iw}. -/
def zinv (p : OnePoint ℂ) : Cyl := by
  classical
  exact p.elim (.inr false) fun w => if w = 0 then .inr true else .inl (((Complex.arg w : ℝ) : Circ), -Real.log ‖w‖)

open Axis in
theorem zinv_meas : Measurable zinv := by
  classical
  unfold zinv
  refine meas_elim_gen (Measurable.ite (measurableSet_singleton (0:ℂ)) measurable_const (measurable_inl.comp ?_))
  exact ((AddCircle.continuous_mk' _).measurable.comp Complex.measurable_arg).prodMk ((Real.measurable_log.comp measurable_norm).neg)

theorem zeta_zinv (p : OnePoint ℂ) : zeta (zinv p) = p := by
  classical
  induction p using OnePoint.rec with
  | infty => rfl
  | coe w =>
    by_cases h : w = 0
    · subst h
      have : zinv ((0:ℂ) : OnePoint ℂ) = .inr true := by simp [zinv]
      rw [this]; rfl
    · have h1 : zinv (w : OnePoint ℂ) = .inl (((Complex.arg w : ℝ) : Circ), -Real.log ‖w‖) := by simp [zinv, h]
      rw [h1]
      change ((zC ((Complex.arg w : ℝ) : Circ) (-Real.log ‖w‖) : ℂ) : OnePoint ℂ) = w
      congr 1
      rw [zC_coe, neg_neg, Real.exp_log (norm_pos_iff.2 h), Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, Complex.re_add_im]

open Axis in
theorem zinv_zeta (c : Cyl) : zinv (zeta c) = c := by
  classical
  rcases c with ⟨x, v⟩ | b
  · have h1 : zinv (zeta (.inl (x, v))) = .inl (((Complex.arg (zC x v) : ℝ) : Circ), -Real.log ‖zC x v‖) := by
      change zinv ((zC x v : ℂ) : OnePoint ℂ) = _
      simp [zinv, zC_ne]
    rw [h1, zC_norm, Real.log_exp, neg_neg]
    congr 2
    apply AddCircle.injective_toCircle (T := 2*π) Real.two_pi_pos.ne'
    apply Subtype.ext
    have h2 := Complex.norm_mul_exp_arg_mul_I (zC x v)
    have h3 : (AddCircle.toCircle ((Complex.arg (zC x v) : ℝ) : Circ) : ℂ) = Complex.exp (Complex.arg (zC x v) * Complex.I) := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
      congr 2
      have e : 2 * π / (2 * π) * Complex.arg (zC x v) = Complex.arg (zC x v) := by field_simp
      rw [e]
    rw [h3]
    have h4 : ((‖zC x v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (zC_ne x v))
    refine mul_left_cancel₀ h4 (h2.trans ?_)
    rw [zC_norm]; rfl
  · cases b with
    | true => simp [zeta, zinv]
    | false => rfl

/-- w ↦ w̄ in the coordinate ζ = e^{iw} is ζ ↦ 1/ζ̄. -/
def invS (p : OnePoint ℂ) : OnePoint ℂ := by
  classical
  exact p.elim ((0:ℂ) : OnePoint ℂ) fun w => if w = 0 then OnePoint.infty else (((starRingEnd ℂ w)⁻¹ : ℂ) : OnePoint ℂ)

open Axis in
theorem zeta_conj (c : Cyl) : zeta (conjCyl c) = invS (zeta c) := by
  classical
  rcases c with ⟨x, v⟩ | b
  · change ((zC x (-v) : ℂ) : OnePoint ℂ) = invS ((zC x v : ℂ) : OnePoint ℂ)
    have h1 : invS ((zC x v : ℂ) : OnePoint ℂ) = (((starRingEnd ℂ (zC x v))⁻¹ : ℂ) : OnePoint ℂ) := by simp [invS, zC_ne]
    rw [h1]
    congr 1
    unfold zC
    rw [map_mul, Complex.conj_ofReal, mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]
  · cases b with
    | true => simp [conjCyl, zeta, invS]
    | false => simp [conjCyl, zeta, invS]

theorem invS_cont : Continuous invS := by
  classical
  unfold invS
  rw [OnePoint.continuous_iff]
  have hc : ∀ {l : Filter ℂ} {w : ℂ}, Tendsto (fun z : ℂ => (starRingEnd ℂ z)⁻¹) l (𝓝 w) →
      Tendsto (fun z : ℂ => (((starRingEnd ℂ z)⁻¹ : ℂ) : OnePoint ℂ)) l (𝓝 (w : OnePoint ℂ)) := fun h =>
    (OnePoint.continuous_coe.tendsto _).comp h
  constructor
  · simp only [OnePoint.elim_infty, OnePoint.elim_some]
    rw [coclosedCompact_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => (starRingEnd ℂ z)⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
      refine this.congr fun z => ?_
      rw [norm_inv, RCLike.norm_conj]
    refine (hc h1).congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with z hz
    rw [ite_eq_right (norm_pos_iff.1 hz)]
  · simp only [OnePoint.elim_some]
    rw [continuous_iff_continuousAt]
    intro w
    by_cases h : w = 0
    · subst h
      rw [continuousAt_iff_punctured_nhds]
      simp only [ite_true]
      have h1 : Tendsto (fun z : ℂ => (starRingEnd ℂ z)⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        have h2 : Tendsto (fun z : ℂ => ‖z⁻¹‖) (𝓝[≠] 0) atTop := tendsto_norm_atTop_iff_cobounded.2 tendsto_inv₀_nhdsNE_zero
        refine h2.congr fun z => ?_
        rw [norm_inv, norm_inv, RCLike.norm_conj]
      have h2 : Tendsto (fun z : ℂ => (((starRingEnd ℂ z)⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
        rw [← coclosedCompact_eq_cocompact] at h1
        exact OnePoint.tendsto_coe_infty.comp h1
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ 0 := hz
      rw [ite_eq_right hz']
    · have h1 : ContinuousAt (fun z : ℂ => (starRingEnd ℂ z)⁻¹) w :=
        (Complex.continuous_conj.continuousAt).inv₀ (by simpa using h)
      have h2 : ContinuousAt (fun z : ℂ => (((starRingEnd ℂ z)⁻¹ : ℂ) : OnePoint ℂ)) w := OnePoint.continuous_coe.continuousAt.comp h1
      refine h2.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h] with z hz
      rw [ite_eq_right hz]

open Axis in
/-- A weak limit of measures on the cylinder, conjugation invariant if they are. -/
theorem circ_limit {m : ℕ → Measure Cyl} [∀ L, IsFiniteMeasure (m L)] {π₀ : FiniteMeasure (OnePoint ℂ)}
    (h : Tendsto (fun L => sph (m L)) atTop (𝓝 π₀)) (hm : ∀ L, (m L).map conjCyl = m L) :
    ∃ (m₀ : Measure Cyl) (_ : IsFiniteMeasure m₀), sph m₀ = π₀ ∧ m₀.map conjCyl = m₀ := by
  haveI : IsFiniteMeasure ((π₀ : Measure (OnePoint ℂ)).map zinv) := inferInstance
  refine ⟨(π₀ : Measure (OnePoint ℂ)).map zinv, inferInstance, ?_, ?_⟩
  · apply Subtype.ext
    change ((π₀ : Measure (OnePoint ℂ)).map zinv).map zeta = _
    rw [Measure.map_map zeta_meas zinv_meas, show zeta ∘ zinv = id from funext zeta_zinv, Measure.map_id]
    rfl
  · have h1 := inv_lim invS_cont h fun L => by
      change ((m L).map zeta).map invS = (m L).map zeta
      rw [Measure.map_map invS_cont.measurable zeta_meas, show invS ∘ zeta = zeta ∘ conjCyl from (funext zeta_conj).symm,
        ← Measure.map_map zeta_meas meas_conjCyl, hm L]
    have h2 : conjCyl ∘ zinv = zinv ∘ invS := by
      ext p
      rw [Function.comp_apply, Function.comp_apply, ← zinv_zeta (conjCyl (zinv p)), zeta_conj, zeta_zinv]
    rw [Measure.map_map meas_conjCyl zinv_meas, h2, ← Measure.map_map zinv_meas invS_cont.measurable, h1]

#print axioms seq_compact
#print axioms prob_core
#print axioms circ_limit

end XXZ.AnnalsGibbs.TBA.Lim
