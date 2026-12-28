import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Step 70, step70_det.md §2. Empirical measures of arbitrary
subsets of one row. The denominator is the original chain length,
even after passing to subsequences and deleting centres. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ENNReal NNReal Classical
namespace XXZ.Step70.Angles.Potential

variable {n : ℕ → ℕ} {l M : ℝ} {I J : ℕ → Finset ℝ} {μ ν : FiniteMeasure ℝ}

def centreMeasure (n : ℕ) (I : Finset ℝ) : FiniteMeasure ℝ :=
  ⟨ENNReal.ofReal ((n:ℝ)⁻¹) • (∑ x ∈ I, Measure.dirac x),⟨by
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩

theorem centreMeasure_integral (n : ℕ) (I : Finset ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂(centreMeasure n I : Measure ℝ)) = (∑ x ∈ I, f x)/n := by
  have hd (x : ℝ) (_ : x ∈ I) : Integrable f (Measure.dirac x) := integrable_dirac (by finiteness)
  simp only [centreMeasure,FiniteMeasure.toMeasure_mk,integral_smul_measure,
    integral_finsetSum_measure hd,integral_dirac,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (n:ℝ)⁻¹),smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm]

theorem centreMeasure_mass (n : ℕ) (I : Finset ℝ) :
    ((centreMeasure n I).mass:ℝ) = (I.card:ℝ)/n := by
  have h := centreMeasure_integral n I (fun _ => 1)
  rw [integral_const,FiniteMeasure.measureReal_eq_coe_coeFn,smul_eq_mul,mul_one,
    Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact h

theorem centreMeasure_support {s : Set ℝ} (n : ℕ) {T : Finset ℝ}
    (hs : MeasurableSet s) (h : ∀ x ∈ T, x ∈ s) :
    centreMeasure n T sᶜ = 0 := by
  have hz := centreMeasure_integral n T (sᶜ.indicator (1:ℝ → ℝ))
  rw [integral_indicator_one hs.compl,Finset.sum_eq_zero (fun x hx =>
    Set.indicator_of_notMem (notMem_compl_iff.mpr (h x hx)) _),zero_div] at hz
  rw [FiniteMeasure.measureReal_eq_coe_coeFn] at hz
  exact_mod_cast hz

theorem centreMeasure_add (n : ℕ) {S T : Finset ℝ} (h : S ⊆ T) :
    centreMeasure n S + centreMeasure n (T \ S) = centreMeasure n T := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_add]
  simp only [centreMeasure,FiniteMeasure.toMeasure_mk]
  rw [←smul_add,add_comm,Finset.sum_sdiff h]

/-- A compact set of finite measures is enough for a subsequence
argument here. At positive mass, normalize and retain the mass as a
second coordinate. When the masses converge to zero, normalization
is unnecessary. -/
theorem subseq_finite {K : Set (FiniteMeasure ℝ)} {u : ℕ → FiniteMeasure ℝ}
    (hk : IsCompact K) (h0 : 0 ∈ K) (hu : ∀ᶠ i in atTop, u i ∈ K) :
    ∃ ν ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 ν) := by
  obtain ⟨m,_,φ,hφ,hlim⟩ := (hk.image FiniteMeasure.continuous_mass).tendsto_subseq'
    (x:=fun i => (u i).mass) (hu.mono fun i h => mem_image_of_mem _ h).frequently
  by_cases hm : m = 0
  · subst m
    exact ⟨0,h0,φ,hφ,FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hlim⟩
  let c := m/2
  have hp : 0 < m := pos_iff_ne_zero.mpr hm
  have hc : 0 < c := half_pos hp
  let T := K ∩ {ν : FiniteMeasure ℝ | c ≤ ν.mass}
  have hT : IsCompact T :=
    hk.inter_right (isClosed_le continuous_const FiniteMeasure.continuous_mass)
  let F := fun ν : FiniteMeasure ℝ => (ν.normalize,ν.mass)
  have hf : ContinuousOn F T := by
    intro ν hν
    have hμ : ν ≠ 0 := ν.mass_ne_zero_iff.mp (hc.trans_le hν.2).ne'
    exact ((show ContinuousAt FiniteMeasure.normalize ν from
      FiniteMeasure.tendsto_normalize_of_tendsto tendsto_id hμ).prodMk
      FiniteMeasure.continuous_mass.continuousAt).continuousWithinAt
  have hv : ∀ᶠ i in atTop, u (φ i) ∈ T := by
    filter_upwards [hφ.tendsto_atTop.eventually hu,
      hlim.eventually_const_lt (half_lt_self hp)] with i hi hi' using ⟨hi,hi'.le⟩
  obtain ⟨_,⟨ν,hν,rfl⟩,ψ,hψ,ht⟩ := (hT.image_of_continuousOn hf).tendsto_subseq'
    (x:=fun i => F (u (φ i))) (hv.mono fun i hi => mem_image_of_mem _ hi).frequently
  exact ⟨ν,hν.1,φ ∘ ψ,hφ.comp hψ,
    FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass ht.fst_nhds ht.snd_nhds⟩

theorem weak_compact (hs : ∀ᶠ i in atTop, ∀ x ∈ I i, x ∈ Icc l M)
    {C : ℝ} (hb : ∀ᶠ i in atTop, ((I i).card:ℝ)/n i ≤ C) :
    ∃ ν : FiniteMeasure ℝ, (∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc l M) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i => centreMeasure (n (φ i)) (I (φ i))) atTop (𝓝 ν) := by
  let K := {ν : FiniteMeasure ℝ | ν.mass ≤ C.toNNReal ∧ ν (Icc l M)ᶜ = 0}
  have hk : IsCompact K :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact _ isCompact_Icc
  have hs' : ∀ᶠ i in atTop, centreMeasure (n i) (I i) ∈ K := by
    filter_upwards [hs,hb] with i hi hi'
    refine ⟨?_,centreMeasure_support _ measurableSet_Icc hi⟩
    rw [←NNReal.coe_le_coe,centreMeasure_mass]
    exact hi'.trans (Real.le_coe_toNNReal C)
  obtain ⟨ν,hν,φ,hφ,h⟩ := subseq_finite hk (by simp [K]) hs'
  exact ⟨ν,ae_iff.mpr ((ν.null_iff_toMeasure_null _).mp hν.2),φ,hφ,h⟩

theorem weak_subset (hw : Tendsto (fun i => centreMeasure (n i) (I i)) atTop (𝓝 μ))
    (hs : ∀ᶠ i in atTop, ∀ x ∈ I i, x ∈ Icc l M)
    (hJ : ∀ᶠ i in atTop, J i ⊆ I i) :
    ∃ τ : Measure ℝ, τ ≤ (μ : Measure ℝ) ∧ (∀ᵐ x ∂τ, x ∈ Icc l M) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ g : ℝ →ᵇ ℝ,
        Tendsto (fun i => (∑ x ∈ J (φ i), g x)/n (φ i)) atTop (𝓝 (∫ x, g x ∂τ)) := by
  let C := (μ.mass:ℝ)+1
  have hC : ∀ᶠ i in atTop, ((I i).card:ℝ)/n i ≤ C := by
    have ht := (NNReal.continuous_coe.tendsto μ.mass).comp
      ((FiniteMeasure.continuous_mass.tendsto μ).comp hw)
    filter_upwards [ht.eventually_le_const (lt_add_one _)] with i hi
    simpa only [Function.comp_apply,centreMeasure_mass] using hi
  have hs' : ∀ᶠ i in atTop, ∀ x ∈ J i, x ∈ Icc l M :=
    (hs.and hJ).mono fun _ h x hx => h.1 x (h.2 hx)
  have hb : ∀ᶠ i in atTop, ((J i).card:ℝ)/n i ≤ C := by
    filter_upwards [hC,hJ] with i hi hi' using
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hi'))
        (Nat.cast_nonneg _)).trans hi
  obtain ⟨ν,hν,φ,hφ,hφ'⟩ := weak_compact hs' hb
  let R := fun i => I (φ i) \ J (φ i)
  have hs'' : ∀ᶠ i in atTop, ∀ x ∈ R i, x ∈ Icc l M :=
    (hφ.tendsto_atTop.eventually hs).mono fun _ h x hx => h x (Finset.sdiff_subset hx)
  have hb' : ∀ᶠ i in atTop, ((R i).card:ℝ)/n (φ i) ≤ C := by
    filter_upwards [hφ.tendsto_atTop.eventually hC] with i hi using
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
        (Nat.cast_nonneg _)).trans hi
  obtain ⟨ρ,_,ψ,hψ,hψ'⟩ := weak_compact (n:=n ∘ φ) hs'' hb'
  have hsum : ν+ρ = μ := by
    apply tendsto_nhds_unique _ (hw.comp (hφ.comp hψ).tendsto_atTop)
    refine ((hφ'.comp hψ.tendsto_atTop).add hψ').congr' ?_
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually hJ] with i hi using
      centreMeasure_add _ hi
  refine ⟨ν,?_,hν,φ,hφ,?_⟩
  · rw [←hsum,FiniteMeasure.toMeasure_add]
    intro s
    change (ν : Measure ℝ) s ≤ (ν : Measure ℝ) s + (ρ : Measure ℝ) s
    exact le_add_right le_rfl
  intro g
  simpa only [centreMeasure_integral] using
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hφ' g

end XXZ.Step70.Angles.Potential
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction Classical
namespace XXZ.Step70.Angles.Potential

theorem weak_indexed {ι : ℕ → Type*} {I : ∀ i, Finset (ι i)} {x : ∀ i, ι i → ℝ}
    {μ : FiniteMeasure ℝ} {n : ℕ → ℕ} {S : ℕ → Finset ℝ} {l M : ℝ}
    (hw : Tendsto (fun i => centreMeasure (n i) (S i)) atTop (𝓝 μ))
    (hs : ∀ᶠ i in atTop, ∀ y ∈ S i, y ∈ Icc l M)
    (hx : ∀ᶠ i in atTop, ∀ j ∈ I i, x i j ∈ S i)
    (hi : ∀ᶠ i in atTop, InjOn (x i) (↑(I i) : Set (ι i))) :
    ∃ τ : Measure ℝ, τ ≤ (μ : Measure ℝ) ∧ (∀ᵐ y ∂τ, y ∈ Icc l M) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ g : ℝ →ᵇ ℝ,
        Tendsto (fun i => (∑ j ∈ I (φ i), g (x (φ i) j))/n (φ i)) atTop
          (𝓝 (∫ y, g y ∂τ)) := by
  let J := fun i => (I i).image (x i)
  have hJ : ∀ᶠ i in atTop, J i ⊆ S i := by
    filter_upwards [hx] with i hi
    exact Finset.image_subset_iff.mpr hi
  obtain ⟨τ,hτ,hs',φ,hφ,ht⟩ := weak_subset hw hs hJ
  refine ⟨τ,hτ,hs',φ,hφ,fun g => (ht g).congr' ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hi] with i hi'
  unfold J
  rw [Finset.sum_image hi']

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §5. A row selected to accuracy
1/k² on each of k equal intervals gives the required weak limit as
k increases. The proof uses the modulus of continuity of the test
function on the fixed interval. -/
noncomputable section
open Set Metric Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction Classical
namespace XXZ.Step70.Angles.Potential

variable {n i k : ℕ} {l M a b η r : ℝ} {T : Finset ℝ} {μ : Measure ℝ}
  [IsFiniteMeasure μ] {g : ℝ →ᵇ ℝ}

def division (l M : ℝ) (k i : ℕ) := l + i * ((M-l)/k)

theorem division_zero (l M : ℝ) (k : ℕ) : division l M k 0 = l := by simp [division]

theorem division_last (l M : ℝ) (hk : 0 < k) : division l M k k = M := by
  have hp : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [division,mul_div_cancel₀ _ hp]
  ring

theorem division_mono (h : l < M) (hk : 0 < k) : StrictMono (division l M k) := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
    (div_pos (sub_pos.mpr h) (Nat.cast_pos.mpr hk))) _

theorem division_inside (h : l < M) (hi : i < k) :
    l ≤ division l M k i ∧ division l M k i < division l M k (i+1) ∧
      division l M k (i+1) ≤ M := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by omega)
  have hm := division_mono h hk
  exact ⟨(division_zero _ _ _).symm.trans_le (hm.monotone (Nat.zero_le _)),
    hm (Nat.lt_succ_self _),(hm.monotone hi).trans_eq (division_last _ _ hk)⟩

theorem division_width (l M : ℝ) (k i : ℕ) :
    division l M k (i+1) - division l M k i = (M-l)/k := by
  unfold division
  push_cast
  ring

theorem division_disjoint (h : l < M) (hk : 0 < k) {I : ℕ → Finset ℝ}
    (hi : ∀ i < k, ∀ x ∈ I i, x ∈ Ioc (division l M k i) (division l M k (i+1))) :
    (↑(Finset.range k) : Set ℕ).PairwiseDisjoint I := by
  have hm := division_mono h hk
  intro i h1 j h2 hne
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨h₁,h₂⟩ := hi i (Finset.mem_range.mp h1) x hx
  obtain ⟨h₃,h₄⟩ := hi j (Finset.mem_range.mp h2) x hy
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact h₃.not_ge (h₂.trans (hm.monotone h'))
  exact h₁.not_ge (h₄.trans (hm.monotone h'))

omit [IsFiniteMeasure μ] in
theorem division_integral (h : l < M) (hk : 0 < k) (f : ℝ → ℝ) (hf : Integrable f μ) :
    (∑ i ∈ Finset.range k, ∫ x in Ioc (division l M k i) (division l M k (i+1)), f x ∂μ) =
      ∫ x in Ioc l M, f x ∂μ := by
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (f:=f) (μ:=μ) (a:=division l M k) (n:=k) (fun _ _ => hf.intervalIntegrable)
  have he' (i : ℕ) :
      (∫ x in (division l M k i)..(division l M k (i+1)), f x ∂μ) =
        ∫ x in Ioc (division l M k i) (division l M k (i+1)), f x ∂μ :=
    intervalIntegral.integral_of_le ((division_mono h hk).monotone (Nat.le_succ i))
  simp_rw [he'] at he
  rw [division_zero,division_last _ _ hk,intervalIntegral.integral_of_le h.le] at he
  exact he

theorem division_mass (h : l < M) (hk : 0 < k) :
    (∑ i ∈ Finset.range k, μ.real (Ioc (division l M k i) (division l M k (i+1)))) =
      μ.real (Ioc l M) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    division_integral h hk (fun _ => 1) (integrable_const (μ:=μ) _)

theorem interval_test (hη : 0 ≤ η)
    (hu : ∀ x ∈ Ioc a b, |g x - g b| ≤ η) (hT : ∀ x ∈ T, x ∈ Ioc a b)
    (hb : |(T.card:ℝ)/n - μ.real (Ioc a b)| ≤ r) :
    |(∑ x ∈ T, g x)/n - ∫ x in Ioc a b, g x ∂μ| ≤
      2*η*μ.real (Ioc a b)+(‖g‖+η)*r := by
  have h₁ : |(∑ x ∈ T, g x)/n - (T.card:ℝ)/n*g b| ≤ (T.card:ℝ)/n*η := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hv := (Finset.abs_sum_le_sum_abs (fun x => g x-g b) T).trans
      (Finset.sum_le_sum (fun x hx => hu x (hT x hx)))
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] using hv
  have h₂ : |(∫ x in Ioc a b, g x ∂μ) - μ.real (Ioc a b)*g b| ≤ η*μ.real (Ioc a b) := by
    rw [← smul_eq_mul,← setIntegral_const,← integral_sub ((g.integrable μ).restrict)
      (integrable_const _),←Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun x hx => by rw [Real.norm_eq_abs];exact hu x hx)
  have h₃ : |(T.card:ℝ)/n*g b - μ.real (Ioc a b)*g b| ≤ r*‖g‖ := by
    rw [←sub_mul,abs_mul]
    exact mul_le_mul hb (by rw [←Real.norm_eq_abs];exact g.norm_coe_le_norm _)
      (abs_nonneg _) ((abs_nonneg _).trans hb)
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hη
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

def Divided (μ : Measure ℝ) (l M : ℝ) (n k : ℕ) (T : Finset ℝ) : Prop :=
  ∃ I : ℕ → Finset ℝ, T = (Finset.range k).biUnion I ∧
    ∀ i < k, (∀ x ∈ I i, x ∈ Ioc (division l M k i) (division l M k (i+1))) ∧
      |((I i).card:ℝ)/n - μ.real (Ioc (division l M k i) (division l M k (i+1)))| ≤ 1/(k:ℝ)^2

theorem Divided.test (h : l < M) (hk : 0 < k) (hd : Divided μ l M n k T)
    (hη : 0 ≤ η) (hu : ∀ x ∈ Icc l M, ∀ y ∈ Icc l M,
      dist x y ≤ (M-l)/k → |g x-g y| ≤ η) :
    |(∑ x ∈ T, g x)/n - ∫ x in Ioc l M, g x ∂μ| ≤
      2*η*μ.real (Ioc l M)+(‖g‖+η)/k := by
  obtain ⟨I,rfl,hI⟩ := hd
  have hdis := division_disjoint h hk (I:=I) (fun i hi => (hI i hi).1)
  rw [Finset.sum_biUnion hdis,Finset.sum_div,
    ← division_integral h hk _ (g.integrable μ),←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu' (i : ℕ) (hi : i ∈ Finset.range k) (x : ℝ)
      (hx : x ∈ Ioc (division l M k i) (division l M k (i+1))) :
      |g x - g (division l M k (i+1))| ≤ η := by
    obtain ⟨hl,ha,hb⟩ := division_inside h (Finset.mem_range.mp hi)
    refine hu x ⟨hl.trans hx.1.le,hx.2.trans hb⟩ _ ⟨hl.trans ha.le,hb⟩ ?_
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2),←division_width l M k i]
    linarith [hx.1]
  have he := Finset.sum_le_sum (s:=Finset.range k) fun i hi =>
    interval_test hη (hu' i hi) (hI i (Finset.mem_range.mp hi)).1 (hI i (Finset.mem_range.mp hi)).2
  refine he.trans_eq ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,division_mass h hk,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  have hp : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  field_simp

end XXZ.Step70.Angles.Potential
end

noncomputable section
open Set Metric Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction Classical
namespace XXZ.Step70.Angles.Potential

variable {n k : ℕ → ℕ} {l M : ℝ} {T : ℕ → Finset ℝ} {μ : Measure ℝ}
  [IsFiniteMeasure μ]

theorem division_weak (h : l < M) (hk : Tendsto k atTop atTop)
    (hd : ∀ᶠ i in atTop, Divided μ l M (n i) (k i) (T i)) :
    Tendsto (fun i => centreMeasure (n i) (T i)) atTop
      (𝓝 (⟨μ.restrict (Ioc l M),inferInstance⟩ : FiniteMeasure ℝ)) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g =>
    Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp : 0 ≤ μ.real (Ioc l M) := measureReal_nonneg
  let η := ε/(4*(μ.real (Ioc l M)+1))
  have hη : 0 < η := by unfold η;positivity
  have hη' : 2*η*μ.real (Ioc l M) < ε/2 := by
    have heq : η*(4*(μ.real (Ioc l M)+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (g.continuous.continuousOn : ContinuousOn g (Icc l M))) η hη
  have ht (b : ℝ) : Tendsto (fun i => b/(k i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  filter_upwards [hd,hk.eventually (eventually_gt_atTop 0),(ht (M-l)).eventually_lt_const hδ,
    (ht (‖g‖+η)).eventually_lt_const (half_pos he)] with i hi hk' hδ' he'
  rw [Real.dist_eq,centreMeasure_integral,FiniteMeasure.toMeasure_mk]
  refine (hi.test (g:=g) h hk' hη.le ?_).trans_lt (by linarith)
  intro x hx y hy hxy
  rw [←Real.dist_eq]
  exact (hu x hx y hy (hxy.trans_lt hδ')).le

theorem increasing_precision {P : ℕ → ℕ → Prop}
    (h : ∀ k, 0 < k → ∀ᶠ i in atTop, P k i) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ i in atTop, P (k i) i := by
  let k := fun i => Nat.findGreatest (fun m => P m i) i
  refine ⟨k,tendsto_atTop.mpr ?_,?_⟩
  · intro m
    filter_upwards [h (m+1) (Nat.succ_pos m),eventually_ge_atTop (m+1)] with i hi hi'
    exact (Nat.le_succ _).trans (Nat.le_findGreatest (P:=fun t => P t i) hi' hi)
  filter_upwards [h 1 one_pos,eventually_ge_atTop 1] with i hi hi'
  exact Nat.findGreatest_spec (P:=fun t => P t i) hi' hi

/-- The predicate may include finite-length conditions on the
original roots in addition to membership in the given window. -/
theorem choose_weak {Ω : ℕ → Type*} {P : ∀ i, Ω i → ℝ → Prop}
    {G : ∀ i, Ω i → Prop} (h : l < M)
    (hs : ∀ a b, l ≤ a → a < b → b ≤ M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ ω, G i ω → ∃ I : Finset ℝ, (∀ x ∈ I, x ∈ Ioc a b ∧ P i ω x) ∧
        |(I.card:ℝ)/i - μ.real (Ioc a b)| ≤ ε) :
    ∃ T : ∀ i, Ω i → Finset ℝ,
      (∀ᶠ i in atTop, ∀ ω, G i ω → ∀ x ∈ T i ω, x ∈ Ioc l M ∧ P i ω x) ∧
      ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ∀ i, Ω (n i),
        (∀ᶠ i in atTop, G (n i) (w i)) →
        Tendsto (fun i => centreMeasure (n i) (T (n i) (w i))) atTop
          (𝓝 (⟨μ.restrict (Ioc l M),inferInstance⟩ : FiniteMeasure ℝ)) := by
  let Q := fun k i (ω : Ω i) => ∃ T : Finset ℝ, (∀ x ∈ T, x ∈ Ioc l M ∧ P i ω x) ∧
    Divided μ l M i k T
  have hq (k) (hk : 0 < k) : ∀ᶠ i in atTop, ∀ ω, G i ω → Q k i ω := by
    have hx : ∀ᶠ i in atTop, ∀ j ∈ Finset.range k, ∀ ω, G i ω → ∃ I : Finset ℝ,
        (∀ x ∈ I, x ∈ Ioc (division l M k j) (division l M k (j+1)) ∧ P i ω x) ∧
        |(I.card:ℝ)/i - μ.real (Ioc (division l M k j) (division l M k (j+1)))| ≤
          1/(k:ℝ)^2 := by
      refine (eventually_all_finset _).mpr ?_
      intro j hj
      obtain ⟨hl,ha,hb⟩ := division_inside h (Finset.mem_range.mp hj)
      exact hs _ _ hl ha hb _ (by positivity)
    filter_upwards [hx] with i hi ω hω
    choose! I hI using fun j hj => hi j hj ω hω
    refine ⟨(Finset.range k).biUnion I,?_,I,rfl,?_⟩
    · intro x hx
      obtain ⟨j,hj,hx'⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hl,_,hb⟩ := division_inside h (Finset.mem_range.mp hj)
      obtain ⟨⟨h1,h2⟩,hp⟩ := (hI j hj).1 x hx'
      exact ⟨⟨hl.trans_lt h1,h2.trans hb⟩,hp⟩
    intro j hj
    exact ⟨fun x hx => ((hI j (Finset.mem_range.mpr hj)).1 x hx).1,
      (hI j (Finset.mem_range.mpr hj)).2⟩
  obtain ⟨k,hk,hq⟩ := increasing_precision (P:=fun k i => ∀ ω, G i ω → Q k i ω) hq
  let T := fun i (ω : Ω i) => if he : Q (k i) i ω then he.choose else ∅
  have ht : ∀ᶠ i in atTop, ∀ ω, G i ω →
      (∀ x ∈ T i ω, x ∈ Ioc l M ∧ P i ω x) ∧ Divided μ l M i (k i) (T i ω) := by
    filter_upwards [hq] with i hi ω hω
    simpa only [T,dite_eq_left (hi ω hω)] using (hi ω hω).choose_spec
  refine ⟨T,ht.mono fun _ h ω hω => (h ω hω).1,?_⟩
  intro n hn w hw
  refine division_weak h (hk.comp hn) ?_
  filter_upwards [hn.eventually ht,hw] with i hi hi' using (hi (w i) hi').2

end XXZ.Step70.Angles.Potential
end
