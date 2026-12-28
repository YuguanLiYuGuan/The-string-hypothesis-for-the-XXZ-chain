import StringsIX.GridIXDensity
import StringsIX.GridIXWeak

/-! The counting measures of the available positions tend weakly on
each fixed real interval to the density extracted from the phase.
The probability normalization in the π-system argument is internal.
The conclusion keeps the original mass per rL. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

open MeasureTheory
open scoped ENNReal NNReal

variable {F : ℕ → ℂ → ℂ} {U : Set ℂ} {a d b M x y : ℝ}
    {T : ℝ → ℝ} {N : ℕ → ℝ}

theorem Regular.subinterval (h : Regular F N U b M a d)
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ d) : Regular F N U b M x y :=
  ⟨hxy,fun z hz => h.slice z ⟨hx.trans hz.1,hz.2.trans hy⟩,h.grow,h.bounds⟩

theorem Density.subinterval (h : Density F a d T) (hx : a ≤ x) (hy : y ≤ d) :
    Density F x y T := by
  filter_upwards [h] with z hz hs
  exact hz ⟨hx.trans_lt hs.1,hs.2.trans hy⟩

def target (T : ℝ → ℝ) (a d : ℝ) (hi : IntegrableOn T (Ioc a d))
    (hp : 0 ≤ᵐ[volume.restrict (Ioc a d)] T) : FiniteMeasure ℝ :=
  ⟨(volume.restrict (Ioc a d)).withDensity (fun x => ENNReal.ofReal (T x)),by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact lt_top_iff_ne_top.mpr
      ((lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hp).mpr hi)⟩

theorem target_apply (hi : IntegrableOn T (Ioc a d))
    (hp : 0 ≤ᵐ[volume.restrict (Ioc a d)] T) {A : Set ℝ} (ha : MeasurableSet A) :
    (target T a d hi hp A:ℝ) = ∫ x in A ∩ Ioc a d, T x := by
  change ((volume.restrict (Ioc a d)).withDensity (fun x => ENNReal.ofReal (T x))).real A = _
  rw [measureReal_def,withDensity_apply _ ha,← Measure.restrict_restrict ha]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hp)
    hi.aestronglyMeasurable.restrict).symm

def Regular.measure (h : Regular F N U b M a d) (ht : Density F a d T) : FiniteMeasure ℝ :=
  target T a d (h.integrable ht) ((h.limits ht).mono fun _ hx => hx.1)

theorem Regular.measure_apply (h : Regular F N U b M a d) (ht : Density F a d T)
    {A : Set ℝ} (ha : MeasurableSet A) :
    (h.measure ht A:ℝ) = ∫ x in A ∩ Ioc a d, T x :=
  target_apply _ _ ha

def available (F : ℕ → ℂ → ℂ) (N : ℕ → ℝ) (a d : ℝ) (i : ℕ) :=
  counting (positions (F i) (N i) a d) (N i)

theorem positions_inter (P : ℂ → ℂ) (n : ℝ) :
    Ioc x y ∩ positions P n a d = positions P n (max x a) (min y d) := by
  ext z
  simp only [positions,mem_ofPred_eq,mem_inter_iff,mem_Ioc,max_lt_iff,le_min_iff]
  tauto

theorem Regular.weak (h : Regular F N U b M a d) (ht : Density F a d T) :
    Tendsto (available F N a d) atTop (𝓝 (h.measure ht)) := by
  apply finite_weak
  · rw [← NNReal.tendsto_coe]
    have hm : ((h.measure ht).mass:ℝ) = ∫ x in Ioc a d, T x := by
      simpa only [FiniteMeasure.mass,univ_inter] using h.measure_apply ht MeasurableSet.univ
    rw [hm]
    apply (h.count_tendsto ht).congr'
    filter_upwards [h.bounds,h.grow.eventually_gt_atTop 0] with i hi hn
    exact (counting_mass (hi.finite hn h.order h.slice) hn).symm
  intro x y _
  rw [← NNReal.tendsto_coe,h.measure_apply ht measurableSet_Ioc,Ioc_inter_Ioc]
  have he : Tendsto (fun i => ((positions (F i) (N i) (max x a) (min y d)).ncard:ℝ) / N i)
      atTop (𝓝 (∫ z in Ioc (max x a) (min y d), T z)) := by
    rcases le_total (max x a) (min y d) with hl|hl
    · exact (h.subinterval (le_max_right _ _) hl (min_le_right _ _)).count_tendsto
        (ht.subinterval (le_max_right _ _) (min_le_right _ _))
    simp only [positions,Ioc_eq_empty_of_le hl,notMem_empty,false_and,ofPred_false,ncard_empty,
      Nat.cast_zero,zero_div,setIntegral_empty]
    exact tendsto_const_nhds
  apply he.congr'
  filter_upwards [h.bounds,h.grow.eventually_gt_atTop 0] with i hi hn
  simp only [available,counting_apply (hi.finite hn h.order h.slice) hn,positions_inter]

#print axioms XXZ.StringsIX.GridIX.Regular.subinterval
#print axioms XXZ.StringsIX.GridIX.Density.subinterval
#print axioms XXZ.StringsIX.GridIX.target_apply
#print axioms XXZ.StringsIX.GridIX.Regular.measure_apply
#print axioms XXZ.StringsIX.GridIX.positions_inter
#print axioms XXZ.StringsIX.GridIX.Regular.weak
end XXZ.StringsIX.GridIX
end
