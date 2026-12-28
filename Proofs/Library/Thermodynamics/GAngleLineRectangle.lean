import XXZ.PhaseFourGAngleLineDifference
import XXZ.PhaseFourGAngleLimit
import XXZ.PhaseFourGAngleInterval

/-! Step 70, step70_assignment.md §5. Squeeze a moving rectangle
between fixed open and closed rectangles. Their widths are taken to
zero only after taking the chain length limit. -/
noncomputable section
open Real Set MeasureTheory Filter Metric
open scoped Topology ENNReal BoundedContinuousFunction
namespace XXZ.Step70.Angles

variable {α l M ε : ℝ} {μ : FiniteMeasure Cylinder} {ν : ℕ → FiniteMeasure Cylinder}

theorem rectangle_closed_bound (h : Tendsto ν atTop (𝓝 μ)) {S : Set Cylinder}
    (hS : IsClosed S) (he : 0 < ε) :
    ∀ᶠ n in atTop, (ν n : Measure Cylinder).real S < (μ : Measure Cylinder).real S + ε := by
  have hb := FiniteMeasure.limsup_measure_closed_le_of_tendsto h hS
  have ht : (μ : Measure Cylinder) S < ENNReal.ofReal ((μ : Measure Cylinder).real S + ε) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (lt_add_of_pos_right _ he)
  filter_upwards [eventually_lt_of_limsup_lt (hb.trans_lt ht)] with n hn
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hn

theorem rectangle_open_bound (h : Tendsto ν atTop (𝓝 μ)) {S : Set Cylinder}
    (hS : IsOpen S) (he : 0 < ε) :
    ∀ᶠ n in atTop, (μ : Measure Cylinder).real S - ε < (ν n : Measure Cylinder).real S := by
  have h1 := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (1 : Cylinder →ᵇ ℝ)
  have hm : Tendsto (fun n => (ν n : Measure Cylinder).real univ) atTop
      (𝓝 ((μ : Measure Cylinder).real univ)) := by
    simpa using h1
  have hε : 0 < ε/2 := by positivity
  filter_upwards [rectangle_closed_bound h hS.isClosed_compl hε,
    hm.eventually_const_lt (sub_lt_self _ hε)] with n h2 h3
  rw [measureReal_compl hS.measurableSet,measureReal_compl hS.measurableSet] at h2
  linarith


theorem candidate_line_Ioo (α l M : ℝ) (θ : CircleAngle) :
    (candidate α).real (lineSubset (Ioo l M) θ) =
      (candidate α).real (lineSubset (Icc l M) θ) := by
  classical
  rw [measureReal_def,measureReal_def,candidate,
    Measure.sum_apply _ (lineSubset_measurable measurableSet_Ioo _),
    Measure.sum_apply _ (lineSubset_measurable measurableSet_Icc _)]
  congr 1
  refine tsum_congr fun j => ?_
  have hc : (state α j).densityMeasure α (Ioo l M) =
      (state α j).densityMeasure α (Icc l M) :=
    by rw [Pair.densityMeasure,withDensity_apply _ measurableSet_Ioo,
      withDensity_apply _ measurableSet_Icc,restrict_Ioo_eq_restrict_Icc]
  rw [Pair.rowMeasure_line _ _ _ measurableSet_Ioo,Pair.rowMeasure_line _ _ _ measurableSet_Icc,hc]

def outerRectangle (l M : ℝ) (θ : CircleAngle) (r : ℝ) : Set Cylinder :=
  Icc (l-r) (M+r) ×ˢ closedBall θ r

def innerRectangle (l M : ℝ) (θ : CircleAngle) (r : ℝ) : Set Cylinder :=
  Ioo l M ×ˢ ball θ (r/4)

theorem outerRectangle_inter (l M : ℝ) (θ : CircleAngle) :
    (⋂ r > (0:ℝ), outerRectangle l M θ r) = lineSubset (Icc l M) θ := by
  ext p
  simp only [mem_iInter,outerRectangle,lineSubset,Set.mem_prod,Set.mem_Icc,mem_closedBall,
    mem_singleton_iff]
  constructor
  · intro h
    have h1 : l ≤ p.1 := by
      by_contra! ha
      linarith [(h ((l-p.1)/2) (by linarith)).1.1]
    have h2 : p.1 ≤ M := by
      by_contra! ha
      linarith [(h ((p.1-M)/2) (by linarith)).1.2]
    refine ⟨⟨h1,h2⟩,?_⟩
    by_contra ha
    have hd := dist_pos.mpr ha
    linarith [(h (dist p.2 θ/2) (by positivity)).2]
  · rintro ⟨⟨h1,h2⟩,h3⟩ r hr
    rw [h3,dist_self]
    exact ⟨⟨by linarith,by linarith⟩,hr.le⟩

theorem outerRectangle_tendsto (μ : FiniteMeasure Cylinder) (l M : ℝ) (θ : CircleAngle) :
    Tendsto (fun r => (μ : Measure Cylinder).real (outerRectangle l M θ r)) (𝓝[>] (0:ℝ))
      (𝓝 ((μ : Measure Cylinder).real (lineSubset (Icc l M) θ))) := by
  have h := tendsto_measure_biInter_gt (μ := (μ : Measure Cylinder))
    (s := outerRectangle l M θ) (a := 0)
    (fun _ _ => (isClosed_Icc.prod isClosed_closedBall).nullMeasurableSet)
    (fun _ _ _ h => Set.prod_mono (Set.Icc_subset_Icc (sub_le_sub_left h _)
      (add_le_add_right h _)) (closedBall_subset_closedBall h))
    ⟨1,one_pos,measure_ne_top _ _⟩
  rw [outerRectangle_inter] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h


theorem rectangle_squeeze (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Tendsto ν atTop (𝓝 (irrationalMeasure hα hi)))
    (l M : ℝ) (θ : CircleAngle) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ q : ℝ,
      (ν n : Measure Cylinder).real (innerRectangle l M θ r) ≤ q →
      q ≤ (ν n : Measure Cylinder).real (outerRectangle l M θ r) →
      |q - (candidate α).real (lineSubset (Icc l M) θ)| < ε := by
  have hε : 0 < ε/2 := by positivity
  have ht := outerRectangle_tendsto (irrationalMeasure hα hi) l M θ
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const (lt_add_of_pos_right _ hε)]
    with r hr ht'
  have hr' : 0 < r := hr
  have h1 : IsOpen (innerRectangle l M θ r) := isOpen_Ioo.prod isOpen_ball
  have h2 : IsClosed (outerRectangle l M θ r) := isClosed_Icc.prod isClosed_closedBall
  have hin : lineSubset (Ioo l M) θ ⊆ innerRectangle l M θ r :=
    Set.prod_mono (Subset.refl _) (singleton_subset_iff.mpr (mem_ball_self (show 0 < r/4 by positivity)))
  let : IsFiniteMeasure (candidate α) := candidate_finite hα hi
  have hm := measureReal_mono (μ := candidate α) hin
  rw [candidate_line_Ioo] at hm
  filter_upwards [rectangle_closed_bound h h2 hε,rectangle_open_bound h h1 he]
    with n hu hd
  intro q hq hq'
  change (candidate α).real (innerRectangle l M θ r) - ε < _ at hd
  change _ < (candidate α).real (outerRectangle l M θ r) + ε/2 at hu
  change (candidate α).real (outerRectangle l M θ r) <
    (candidate α).real (lineSubset (Icc l M) θ) + ε/2 at ht'
  rw [abs_lt]
  constructor <;> linarith

end XXZ.Step70.Angles
