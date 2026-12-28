import XXZ.PhaseFourGAngleAssignmentDiscs

/-! Step 70, step70_assignment.md §3. Integrate the counting bound
outside the enlarged discs against dr/r. Adapt the finite indicator
sum calculation from this project, PhaseFourGAngleWindowLog. -/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
namespace XXZ.Step70.Angles.Assignment

variable {a R d n : ℝ}

private theorem integral_indicator_inv (ha : 0 < a) (hR : 0 < R) (hd : a ≤ d) :
    (∫ r in Ioc a R, (Ioi d).indicator (fun t : ℝ => t⁻¹) r) = logCut R d := by
  have hp := ha.trans_le hd
  rw [logCut,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm,Ioc_inter_Ioi,max_eq_right hd]
  rcases le_total d R with h|h
  · rw [← intervalIntegral.integral_of_le h,integral_inv_of_pos hp hR,
      max_eq_left (log_nonneg ((one_le_div hp).mpr h))]
  · rw [Ioc_eq_empty_of_le h,setIntegral_empty,
      max_eq_right (log_nonpos (div_nonneg hR.le hp.le) ((div_le_one hp).mpr h))]

theorem inverse_log_integral (ha : 0 < a) (h : a ≤ R) (hR : R ≤ exp (-2)) :
    IntegrableOn (fun r : ℝ => n / (log r)^2 * r⁻¹) (Ioc a R) ∧
    (∫ r in Ioc a R, n / (log r)^2 * r⁻¹) = -(n/log R) - (-(n/log a)) := by
  have hdom (r : ℝ) (hr : r ∈ uIcc a R) : 0 < r ∧ log r ≠ 0 := by
    rw [uIcc_of_le h] at hr
    have hp := ha.trans_le hr.1
    have hl := (log_le_iff_le_exp hp).mpr (hr.2.trans hR)
    exact ⟨hp,by linarith⟩
  have hc : ContinuousOn (fun r : ℝ => n / (log r)^2 * r⁻¹) (uIcc a R) := by
    intro r hr
    obtain ⟨hp,hl⟩ := hdom r hr
    exact ((continuousAt_const.div ((continuousAt_log hp.ne').pow 2) (pow_ne_zero _ hl)).mul
      (continuousAt_id.inv₀ hp.ne')).continuousWithinAt
  have hd : ∀ r ∈ uIcc a R, HasDerivAt (fun x : ℝ => -(n/log x)) (n/(log r)^2*r⁻¹) r := by
    intro r hr
    obtain ⟨hp,hl⟩ := hdom r hr
    convert ((hasDerivAt_const r n).div (hasDerivAt_log hp.ne') hl).neg using 1
    ring
  have hi : IntervalIntegrable (fun r : ℝ => n/(log r)^2*r⁻¹) volume a R := hc.intervalIntegrable
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp hi,?_⟩
  rw [← intervalIntegral.integral_of_le h]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

variable {ι X : Type*} [PseudoMetricSpace X] {I : Finset ι} {x : ι → X}

theorem truncation_sum (hn : 0 < n) (ha : 0 < a) (h : a ≤ R) (hR : R ≤ exp (-2)) (z : X)
    (hd : ∀ i ∈ I, a ≤ dist (x i) z)
    (hc : ∀ r ∈ Ioc a R, ((points I x z r).card:ℝ) ≤ n/(log r)^2) :
    (∑ i ∈ I, logCut R (dist (x i) z)) ≤ -(n/log R) := by
  have hb := ha.trans_le h
  have hi : Integrable (fun t : ℝ => t⁻¹) (volume.restrict (Ioc a R)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp
    refine intervalIntegral.intervalIntegrable_inv (f:=fun x => x) ?_ continuousOn_id
    intro t ht
    rw [uIcc_of_le h] at ht
    exact (ha.trans_le ht.1).ne'
  let F (i : ι) := (Ioi (dist (x i) z)).indicator (fun t : ℝ => t⁻¹)
  have hF (i : ι) (_ : i ∈ I) : Integrable (F i) (volume.restrict (Ioc a R)) :=
    hi.indicator measurableSet_Ioi
  have he : (∫ t in Ioc a R, ∑ i ∈ I, F i t) = ∑ i ∈ I, logCut R (dist (x i) z) := by
    rw [integral_finsetSum I hF]
    exact Finset.sum_congr rfl fun i hi => integral_indicator_inv ha hb (hd i hi)
  obtain ⟨hg,hg'⟩ := inverse_log_integral (n:=n) ha h hR
  rw [← he]
  have hm : (∫ t in Ioc a R, ∑ i ∈ I, F i t) ≤ (∫ r in Ioc a R, n / (log r)^2 * r⁻¹) := by
    refine integral_mono_ae (integrable_finsetSum I hF) hg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hq : (∑ i ∈ I, F i r) = ((I.filter fun i => dist (x i) z < r).card:ℝ)*r⁻¹ := by
      simp only [F,indicator,mem_Ioi,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rw [hq]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (ha.trans hr.1).le)
    refine le_trans ?_ (hc r hr)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h₁,h₂.le⟩
  rw [hg'] at hm
  have hl : log a ≤ -2 := (log_le_iff_le_exp ha).mpr (h.trans hR)
  exact hm.trans (sub_le_self _ (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hn.le (by linarith))))

theorem truncation_uncovered {U : Finset (X × ℝ)}
    (hc : ∀ d ∈ exceptionalDiscs I x n R, ∃ b ∈ U,
      closedBall d.1 d.2 ⊆ closedBall b.1 (5*b.2)) (hn : 0 < n)
    (hr : minRadius n ≤ R) (hR : R ≤ exp (-2)) {z : X}
    (hz : ∀ b ∈ U, z ∉ closedBall b.1 (5*b.2))
    (hd : ∀ i ∈ I, minRadius n ≤ dist (x i) z) :
    (∑ i ∈ I, logCut R (dist (x i) z)) / n ≤ -1/log R := by
  rw [div_le_iff₀ hn]
  refine (truncation_sum hn (exp_pos _) hr hR z hd ?_).trans_eq (by ring)
  exact fun _ h => count_at_uncovered hc hz hR h.1.le h.2

end XXZ.Step70.Angles.Assignment

end

/-! Step 70, step70_assignment.md §§3–4. A connected region inside
a finite union of closed discs has diameter at most the sum of
their diameters. This bounds the exceptional projections and the
size of the other components. -/
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal
namespace XXZ.Step70.Angles.Assignment

variable {X ι : Type*} [PseudoMetricSpace X] {I : Finset ι}
  {c : ι → X} {ρ : ι → ℝ} {S : Set X} {x y : X}

theorem connected_diameter (hs : IsPreconnected S)
    (hc : ∀ z ∈ S, ∃ i ∈ I, z ∈ closedBall (c i) (ρ i))
    (hr : ∀ i ∈ I, 0 ≤ ρ i) (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ 2 * ∑ i ∈ I, ρ i := by
  let f : X → ℝ := fun z => dist z y
  have hf : ContinuousOn f S := (continuous_id.dist continuous_const).continuousOn
  have hi : Icc 0 (dist x y) ⊆ f '' S := by
    simpa only [f,dist_self] using hs.intermediate_value hy hx hf
  let J : ι → Set ℝ := fun i => Icc (f (c i)-ρ i) (f (c i)+ρ i)
  have hj : f '' S ⊆ ⋃ i ∈ I, J i := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,hI,hu⟩ := hc z hz
    have h1 : |f z-f (c i)| ≤ ρ i :=
      (abs_dist_sub_le z (c i) y).trans (mem_closedBall.mp hu)
    obtain ⟨h2,h3⟩ := abs_le.mp h1
    exact mem_iUnion₂.mpr ⟨i,hI,by change _ ∈ Icc _ _; constructor <;> linarith⟩
  have hm := (measure_mono (μ:=volume) (hi.trans hj)).trans
    (measure_biUnion_finset_le I J)
  have hJ (i : ι) : volume (J i) = ENNReal.ofReal (2*ρ i) := by
    rw [show J i = Icc _ _ from rfl,Real.volume_Icc]
    congr 1
    ring
  simp only [hJ,Real.volume_Icc,sub_zero] at hm
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i h => mul_nonneg (by norm_num) (hr i h)),
    ← Finset.mul_sum] at hm
  exact (ENNReal.ofReal_le_ofReal_iff (by
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg hr))).mp hm

theorem small_component (hs : IsPreconnected S) {n C : ℝ}
    (hc : ∀ z ∈ S, ∃ i ∈ I, z ∈ closedBall (c i) (minRadius n))
    (hbudget : (I.card:ℝ) ≤ C*n) (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ 2 * (C*n*minRadius n) := by
  have h := connected_diameter (ρ:=fun _ => minRadius n) hs hc
    (fun _ _ => (exp_pos _).le) hx hy
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hbudget (exp_pos _).le) (by norm_num))

theorem separated_in_small_component (hs : IsPreconnected S) {n C K : ℝ}
    (hc : ∀ z ∈ S, ∃ i ∈ I, z ∈ closedBall (c i) (minRadius n))
    (hbudget : (I.card:ℝ) ≤ C*n) (hK : 0 ≤ K)
    (ht : K * (2 * (C*n*minRadius n)) < 1) (hx : x ∈ S) (hy : y ∈ S)
    (hd : x ≠ y → 1 ≤ K*dist x y) : x=y := by
  by_contra hne
  have he := small_component hs hc hbudget hx hy
  exact ht.not_ge ((hd hne).trans (mul_le_mul_of_nonneg_left he hK))

end XXZ.Step70.Angles.Assignment

end
