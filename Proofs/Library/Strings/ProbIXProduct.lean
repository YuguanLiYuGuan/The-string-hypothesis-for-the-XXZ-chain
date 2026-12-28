import StringsIX.ProbIXDiagonal
import StringsIX.Large
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Failure in a finite sample space times the observation space.
The weighted section estimate first yields small area in probability,
then the deterministic extraction lemma applies. -/
noncomputable section
namespace XXZ.StringsIX.ProbIX
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 250000

open scoped Classical
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {X J T : Type} [MeasurableSpace X]
  {μ : Measure X} {F : J → Sigma ι → Set X} {Z : Sigma ι → T} {z : T}

def average (w : Prob.Weights ι) (A : Sigma ι → ℝ≥0∞) (n : ℕ) :=
  ∑ i, ENNReal.ofReal (w.p n i) * A ⟨n,i⟩

theorem markov (w : Prob.Weights ι) (A : Sigma ι → ℝ≥0∞) (δ : ℝ≥0∞) (n : ℕ) :
    ENNReal.ofReal (Prob.fail w {y | A y ≤ δ} n) * δ ≤ average w A n := by
  rw [Prob.fail,ENNReal.ofReal_sum_of_nonneg,Finset.sum_mul,average]
  · apply Finset.sum_le_sum
    intro i _
    simp only [Set.mem_ofPred_eq]
    split_ifs with h
    · simp
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) bot_le
  intro i _
  split_ifs
  · exact le_rfl
  exact w.pos _ _

theorem area_tendsto (w : Prob.Weights ι) (A : Sigma ι → ℝ≥0∞)
    (h : Tendsto (average w A) atTop (𝓝 0)) :
    Tendsto A (Prob.large w) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  rw [Prob.eventually_iff]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : 0 < ENNReal.ofReal ε * δ := ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr hε,hδ⟩
  filter_upwards [h.eventually (gt_mem_nhds ht)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Prob.pos _ _ _)]
  by_contra! hle
  have ha := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) (show 0 ≤ δ from bot_le)
  exact hn.not_ge (ha.trans (markov w A δ n))

def SmallAverage (w : Prob.Weights ι) (μ : Measure X) (F : J → Sigma ι → Set X) : Prop :=
  ∀ j, Tendsto (average w (fun y => μ (F j y))) atTop (𝓝 0)

theorem small_of_average {w : Prob.Weights ι} (h : SmallAverage w μ F) :
    Small (Prob.large w) μ F :=
  fun j => area_tendsto w _ (h j)

theorem concentration_average [Countable J] [TopologicalSpace T]
    (w : Prob.Weights ι) (hf : SmallAverage w μ F)
    (hc : CompactAlong Sigma.fst Z) (hu : Identifies Sigma.fst μ F Z z) :
    Tendsto Z (Prob.large w) (𝓝 z) :=
  concentration (Prob.length w) (small_of_average hf) hc hu

theorem failure_probability [TopologicalSpace T] (w : Prob.Weights ι)
    (h : Tendsto Z (Prob.large w) (𝓝 z)) {U : Set T} (hU : U ∈ 𝓝 z) :
    Tendsto (Prob.fail w {y | Z y ∈ U}) atTop (𝓝 0) :=
  (Prob.eventually_iff w _).mp (h.eventually_mem hU)

theorem success_probability [TopologicalSpace T] (w : Prob.Weights ι)
    (h : Tendsto Z (Prob.large w) (𝓝 z)) {U : Set T} (hU : U ∈ 𝓝 z) :
    Tendsto (fun n => ∑ i : ι n, if Z ⟨n,i⟩ ∈ U then w.p n i else 0)
      atTop (𝓝 1) := by
  have hf := failure_probability w h hU
  have ht : Tendsto (fun n => ∑ i, w.p n i) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (w.total.mono fun _ hn => hn.symm)
  have hh := ht.sub hf
  rw [sub_zero] at hh
  refine hh.congr fun n => ?_
  rw [Prob.fail,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> simp

section Pointwise
variable (w : Prob.Weights ι)

def pointFailure (w : Prob.Weights ι) (E : Sigma ι → Set X) (n : ℕ) (x : X) :=
  ∑ i, (E ⟨n,i⟩).indicator (fun _ => ENNReal.ofReal (w.p n i)) x

omit [MeasurableSpace X] in
theorem pointFailure_eq (E : Sigma ι → Set X) (n : ℕ) (x : X) :
    pointFailure w E n x = ENNReal.ofReal (Prob.fail w {y | x ∉ E y} n) := by
  rw [Prob.fail,ENNReal.ofReal_sum_of_nonneg,pointFailure]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : x ∈ E ⟨n,i⟩ <;> simp [h]
  intro i _
  split_ifs
  · exact le_rfl
  exact w.pos _ _

theorem average_eq_integral {E : Sigma ι → Set X}
    (h : ∀ y, MeasurableSet (E y)) (n : ℕ) :
    average w (fun y => μ (E y)) n = ∫⁻ x, pointFailure w E n x ∂μ := by
  unfold pointFailure average
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (h _))]
  exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_const (h _) _).symm

/-- Integrate over a separate finite-area region for each test.
Only eventual normalization of the sample law is needed. -/
theorem average_of_pointwise (h : ∀ j y, MeasurableSet (F j y))
    (hb : ∀ j, ∃ T, MeasurableSet T ∧ μ T ≠ ∞ ∧ ∀ y, F j y ⊆ T)
    (hp : ∀ j, ∀ᵐ x ∂μ, ∀ᶠ y in Prob.large w, x ∉ F j y) : SmallAverage w μ F := by
  intro j
  obtain ⟨T,hT,hf,he⟩ := hb j
  have hm (n : ℕ) : Measurable (pointFailure w (F j) n) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (h j _)
  have ht : ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      pointFailure w (F j) n x ≤ T.indicator (fun _ => (1:ℝ≥0∞)) x := by
    filter_upwards [w.total] with n hn
    refine ae_of_all μ fun x => ?_
    rw [pointFailure_eq]
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx,← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [← hn,Prob.fail]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact w.pos _ _
      exact le_rfl
    have hx' : ∀ y, x ∉ F j y := fun y hy => hx (he y hy)
    simp [Prob.fail,hx',hx]
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => pointFailure w (F j) n x) atTop (𝓝 0) := by
    filter_upwards [hp j] with x hx
    simpa only [pointFailure_eq,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((Prob.eventually_iff w _).mp hx)
  have hd := tendsto_lintegral_filter_of_dominated_convergence'
    (μ:=μ) (F:=pointFailure w (F j)) (f:=fun _ => 0) _
    (Eventually.of_forall fun n => (hm n).aemeasurable) ht
    (by rw [lintegral_indicator_const hT,one_mul]; exact hf) hl
  rw [lintegral_zero] at hd
  exact hd.congr fun n => (average_eq_integral w (h j) n).symm

end Pointwise

section Product
variable [∀ n, MeasurableSpace (ι n)] [∀ n, MeasurableSingletonClass (ι n)]

def sampleLaw (w : Prob.Weights ι) (n : ℕ) : Measure (ι n) :=
  Measure.sum fun i => ENNReal.ofReal (w.p n i) • Measure.dirac i

def failureSet (F : J → Sigma ι → Set X) (j : J) (n : ℕ) : Set (ι n × X) :=
  {q | q.2 ∈ F j ⟨n,q.1⟩}

omit [∀ n, MeasurableSingletonClass (ι n)] in
theorem sampleLaw_mass (w : Prob.Weights ι) :
    ∀ᶠ n in atTop, sampleLaw w n univ = 1 := by
  filter_upwards [w.total] with n hn
  rw [sampleLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => w.pos n i),hn,ENNReal.ofReal_one]


theorem sampleLaw_apply (w : Prob.Weights ι) (n : ℕ) (E : Set (ι n)) :
    sampleLaw w n E = ENNReal.ofReal (∑ i, if i ∈ E then w.p n i else 0) := by
  rw [sampleLaw,Measure.sum_apply_of_countable,tsum_fintype,ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ E <;> simp [Measure.dirac_apply,h]
  intro i _
  split_ifs
  · exact w.pos _ _
  exact le_rfl

theorem sampleLaw_success [TopologicalSpace T] (w : Prob.Weights ι)
    (h : Tendsto Z (Prob.large w) (𝓝 z)) {U : Set T} (hU : U ∈ 𝓝 z) :
    Tendsto (fun n => sampleLaw w n {i | Z ⟨n,i⟩ ∈ U}) atTop (𝓝 1) := by
  have hh := ENNReal.tendsto_ofReal (success_probability w h hU)
  rw [ENNReal.ofReal_one] at hh
  exact hh.congr fun n => (sampleLaw_apply w n {i | Z ⟨n,i⟩ ∈ U}).symm

theorem sampleLaw_open [TopologicalSpace T] (w : Prob.Weights ι)
    (h : Tendsto Z (Prob.large w) (𝓝 z)) {U : Set T} (ho : IsOpen U) (hz : z ∈ U) :
    Tendsto (fun n => sampleLaw w n {i | Z ⟨n,i⟩ ∈ U}) atTop (𝓝 1) :=
  sampleLaw_success w h (ho.mem_nhds hz)

theorem measurable_failureSet (h : ∀ j y, MeasurableSet (F j y)) (j : J) (n : ℕ) :
    MeasurableSet (failureSet F j n) := by
  have he : failureSet F j n = ⋃ i : ι n, ({i} ×ˢ F j ⟨n,i⟩) := by
    ext ⟨i,x⟩
    simp [failureSet]
  rw [he]
  exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod (h j _)

variable [SFinite μ]

theorem product_eq (w : Prob.Weights ι) (h : ∀ j y, MeasurableSet (F j y))
    (j : J) (n : ℕ) :
    (sampleLaw w n).prod μ (failureSet F j n) =
      average w (fun y => μ (F j y)) n := by
  rw [Measure.prod_apply (measurable_failureSet h j n),sampleLaw,lintegral_sum_measure,
    tsum_fintype,average]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
  rfl

theorem average_of_product (w : Prob.Weights ι) (h : ∀ j y, MeasurableSet (F j y))
    (hf : ∀ j, Tendsto (fun n => (sampleLaw w n).prod μ (failureSet F j n)) atTop (𝓝 0)) :
    SmallAverage w μ F := by
  intro j
  exact (hf j).congr fun n => product_eq w h j n

theorem concentration_product [Countable J] [TopologicalSpace T]
    (w : Prob.Weights ι) (h : ∀ j y, MeasurableSet (F j y))
    (hf : ∀ j, Tendsto (fun n => (sampleLaw w n).prod μ (failureSet F j n)) atTop (𝓝 0))
    (hc : CompactAlong Sigma.fst Z) (hu : Identifies Sigma.fst μ F Z z) :
    Tendsto Z (Prob.large w) (𝓝 z) :=
  concentration_average w (average_of_product w h hf) hc hu

end Product

#print axioms XXZ.StringsIX.ProbIX.pointFailure_eq
#print axioms XXZ.StringsIX.ProbIX.average_eq_integral
#print axioms XXZ.StringsIX.ProbIX.average_of_pointwise
#print axioms XXZ.StringsIX.ProbIX.markov
#print axioms XXZ.StringsIX.ProbIX.area_tendsto
#print axioms XXZ.StringsIX.ProbIX.small_of_average
#print axioms XXZ.StringsIX.ProbIX.concentration_average
#print axioms XXZ.StringsIX.ProbIX.failure_probability
#print axioms XXZ.StringsIX.ProbIX.success_probability
#print axioms XXZ.StringsIX.ProbIX.sampleLaw_mass
#print axioms XXZ.StringsIX.ProbIX.sampleLaw_apply
#print axioms XXZ.StringsIX.ProbIX.sampleLaw_success
#print axioms XXZ.StringsIX.ProbIX.sampleLaw_open
#print axioms XXZ.StringsIX.ProbIX.measurable_failureSet
#print axioms XXZ.StringsIX.ProbIX.product_eq
#print axioms XXZ.StringsIX.ProbIX.average_of_product
#print axioms XXZ.StringsIX.ProbIX.concentration_product
end XXZ.StringsIX.ProbIX
end
