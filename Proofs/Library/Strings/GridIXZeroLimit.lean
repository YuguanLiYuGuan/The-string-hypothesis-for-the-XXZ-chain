import StringsIX.GridIXBox
import StringsIX.GridIXLimit
import StringsIX.GridIXTransfer

/-! All phase zeros over the fixed half-open interval. Control both
endpoints by allowing the phase levels to move by M E / b. Project to
the real line first and use the shrinking imaginary displacement last. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

open MeasureTheory
open scoped NNReal

variable {F : ℕ → ℂ → ℂ} {U : Set ℂ} {a d b M x y σ : ℝ}
    {T : ℝ → ℝ} {N E : ℕ → ℝ}

structure Phase (F : ℕ → ℂ → ℂ) (N E : ℕ → ℝ) (U : Set ℂ) (b M a d σ : ℝ) : Prop
    extends Regular F N U b M a d where
  sign : σ = 1 ∨ σ = -1
  domain : IsOpen U
  small : Tendsto E atTop (𝓝 0)
  flat : ∀ᶠ i in atTop, ∀ x ∈ Icc a d, |(F i x).im| ≤ E i

def zeroMeasure (F : ℕ → ℂ → ℂ) (N : ℕ → ℝ) (σ : ℝ) (U : Set ℂ) (a d : ℝ) (i : ℕ) :=
  counting (zeros (F i) σ (N i) U a d) (N i)

variable (h : Phase F N E U b M a d σ)
include h

theorem Phase.subinterval (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ d) :
    Phase F N E U b M x y σ :=
  ⟨h.toRegular.subinterval hx hxy hy,h.sign,h.domain,h.small,
    h.flat.mono fun _ he z hz => he z ⟨hx.trans hz.1,hz.2.trans hy⟩⟩

theorem Phase.radius :
    ∃ R : ℝ, 0 < R ∧ (∀ x ∈ Icc a d, closedBall (x:ℂ) R ⊆ U) ∧
      ∀ᶠ i in atTop, E i / b < R := by
  have hk : IsCompact (Complex.ofReal '' Icc a d) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨R,hr,hd⟩ := hk.exists_cthickening_subset_open h.domain (image_subset_iff.mpr h.slice)
  have ht : Tendsto (fun i => E i / b) atTop (𝓝 0) := by
    simpa only [zero_div] using h.small.div_const b
  exact ⟨R,hr,fun x hx => (closedBall_subset_cthickening (mem_image_of_mem _ hx) R).trans hd,
    ht.eventually (gt_mem_nhds hr)⟩

theorem Phase.zeros_finite :
    ∀ᶠ i in atTop, (zeros (F i) σ (N i) U a d).Finite := by
  filter_upwards [h.bounds,h.grow.eventually_gt_atTop 0,h.flat] with i hi hn he
  exact hi.zeros_finite h.sign hn h.order h.slice he

theorem Phase.axis : NearAxis (zeroMeasure F N σ U a d) a d (fun i => E i / b) := by
  filter_upwards [h.zeros_finite,h.bounds,h.grow.eventually_gt_atTop 0,h.flat] with i hf hi hn he
  filter_upwards [counting_ae hf (N i)] with z hz
  have hx := Ioc_subset_Icc_self hz.2.1
  exact ⟨hx,(hi.project hz.1 (h.slice _ hx)
    (index_level h.sign hn hz.2.2) (he _ hx)).1⟩

theorem Phase.count_tendsto (ht : Density F a d T) :
    Tendsto (fun i => ((zeros (F i) σ (N i) U a d).ncard:ℝ) / N i) atTop
      (𝓝 (∫ x in Ioc a d, T x)) := by
  obtain ⟨R,_,hd,hr⟩ := h.radius
  have hh : Tendsto (fun i => 2*M*(E i/b) + 1/N i) atTop (𝓝 0) := by
    simpa only [zero_div,mul_zero,add_zero] using
      ((h.small.div_const b).const_mul (2*M)).add
        (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) h.grow)
  have herr : Tendsto (fun i => ((zeros (F i) σ (N i) U a d).ncard:ℝ) / N i -
      ((F i d).re - (F i a).re)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [h.bounds,h.grow.eventually_gt_atTop 0,h.flat,hr] with i hi hn he hR
    exact hi.zeros_error h.sign hn h.order h.slice he hR hd
  simpa only [sub_add_cancel,zero_add] using herr.add (h.toRegular.increment ht)

omit h in
theorem zeros_inter (P : ℂ → ℂ) (n : ℝ) :
    Complex.re ⁻¹' Ioc x y ∩ zeros P σ n U a d = zeros P σ n U (max x a) (min y d) := by
  ext z
  simp only [zeros,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_Ioc,max_lt_iff,le_min_iff]
  tauto

theorem Phase.projected (ht : Density F a d T) :
    Tendsto (fun i => (zeroMeasure F N σ U a d i).map Complex.re)
      atTop (𝓝 (h.toRegular.measure ht)) := by
  apply finite_weak
  · rw [← NNReal.tendsto_coe]
    have hm : ((h.toRegular.measure ht).mass:ℝ) = ∫ x in Ioc a d, T x := by
      simpa only [FiniteMeasure.mass,univ_inter] using
        h.toRegular.measure_apply ht MeasurableSet.univ
    rw [hm]
    apply (h.count_tendsto ht).congr'
    filter_upwards [h.zeros_finite,h.grow.eventually_gt_atTop 0] with i hf hn
    rw [FiniteMeasure.mass,FiniteMeasure.map_apply _ Complex.continuous_re.measurable
      MeasurableSet.univ,preimage_univ]
    exact (counting_mass hf hn).symm
  intro x y _
  rw [← NNReal.tendsto_coe,h.toRegular.measure_apply ht measurableSet_Ioc,Ioc_inter_Ioc]
  have he : Tendsto (fun i =>
      ((zeros (F i) σ (N i) U (max x a) (min y d)).ncard:ℝ) / N i) atTop
      (𝓝 (∫ z in Ioc (max x a) (min y d), T z)) := by
    rcases le_total (max x a) (min y d) with hl|hl
    · exact (h.subinterval (le_max_right _ _) hl (min_le_right _ _)).count_tendsto
        (ht.subinterval (le_max_right _ _) (min_le_right _ _))
    have hz (i : ℕ) : zeros (F i) σ (N i) U (max x a) (min y d) = ∅ := by
      ext z
      simp [zeros,Ioc_eq_empty_of_le hl]
    simp only [hz,Ioc_eq_empty_of_le hl,ncard_empty,Nat.cast_zero,zero_div,setIntegral_empty]
    exact tendsto_const_nhds
  apply he.congr'
  filter_upwards [h.zeros_finite,h.grow.eventually_gt_atTop 0] with i hi hn
  rw [FiniteMeasure.map_apply _ Complex.continuous_re.measurable measurableSet_Ioc]
  simp only [zeroMeasure,counting_apply hi hn,zeros_inter]

theorem Phase.weak (ht : Density F a d T) :
    Tendsto (zeroMeasure F N σ U a d) atTop
      (𝓝 ((h.toRegular.measure ht).map Complex.ofReal)) := by
  refine h.axis.weak ?_ (h.projected ht)
  simpa only [zero_div] using h.small.div_const b

theorem Phase.both (ht : ∀ᵐ x ∂volume, x ∈ Ioc a d →
      Tendsto (fun i => normal (F i) σ (N i) x) atTop (𝓝 (-2*σ*T x))) :
    ∃ ν : FiniteMeasure ℝ, (∀ A, MeasurableSet A →
        (ν A:ℝ) = ∫ x in A ∩ Ioc a d, T x) ∧
      Tendsto (available F N a d) atTop (𝓝 ν) ∧
      Tendsto (zeroMeasure F N σ U a d) atTop (𝓝 (ν.map Complex.ofReal)) := by
  have hd := h.toRegular.density h.sign ht
  exact ⟨h.toRegular.measure hd,fun _ ha => h.toRegular.measure_apply hd ha,
    h.toRegular.weak hd,h.weak hd⟩

#print axioms XXZ.StringsIX.GridIX.Phase.subinterval
#print axioms XXZ.StringsIX.GridIX.Phase.radius
#print axioms XXZ.StringsIX.GridIX.Phase.zeros_finite
#print axioms XXZ.StringsIX.GridIX.Phase.axis
#print axioms XXZ.StringsIX.GridIX.Phase.count_tendsto
#print axioms XXZ.StringsIX.GridIX.zeros_inter
#print axioms XXZ.StringsIX.GridIX.Phase.projected
#print axioms XXZ.StringsIX.GridIX.Phase.weak
#print axioms XXZ.StringsIX.GridIX.Phase.both
end XXZ.StringsIX.GridIX
end
