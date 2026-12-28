import XXZ.PhaseFourGAngleDetTerms

/-! Step 70 determinant §6. If νᵢ ≤ μ and the missing mass tends to zero,
the integrals of every μ-integrable function converge, also for products.
The estimate uses a bounded truncation of the absolute value. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] {l : Filter ι}
    {μ : Measure X} {ν : ι → Measure X}

theorem submeasure_mass [IsFiniteMeasure μ] {ρ : Measure X} (h : ρ ≤ μ) :
    (μ - ρ).real univ = μ.real univ - ρ.real univ := by
  let := isFiniteMeasure_of_le μ h
  rw [eq_sub_iff_add_eq,← measureReal_add_apply,Measure.sub_add_cancel_of_le h]

theorem truncated_norm_tendsto [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n : ℕ => ∫ x, max (|f x| - n) 0 ∂μ) atTop (𝓝 0) := by
  suffices Tendsto (fun n : ℕ => ∫ x, max (|f x| - n) 0 ∂μ) atTop
      (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) by simpa using this
  refine tendsto_integral_of_dominated_convergence (fun x => |f x|) ?_ hf.abs ?_ ?_
  · intro n
    have h : Integrable (fun x => max (|f x| - (n:ℝ)) 0) μ :=
      (hf.abs.sub (integrable_const _)).sup (integrable_const _)
    exact h.aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Nat.cast_nonneg _)) (abs_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f x|)] with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm

theorem integral_submeasure_tendsto [IsFiniteMeasure μ] (h : ∀ i, ν i ≤ μ)
    (hm : Tendsto (fun i => (ν i).real univ) l (𝓝 (μ.real univ)))
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun i => ∫ x, f x ∂ν i) l (𝓝 (∫ x, f x ∂μ)) := by
  have ht : Tendsto (fun i => (μ - ν i).real univ) l (𝓝 0) := by
    have hm' := hm.const_sub (μ.real univ)
    rw [sub_self] at hm'
    exact hm'.congr' (Eventually.of_forall fun i => (submeasure_mass (h i)).symm)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := ((truncated_norm_tendsto hf).eventually
    (gt_mem_nhds (show 0 < ε/2 by positivity))).exists
  have hc : Tendsto (fun i => (μ - ν i).real univ * n) l (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const (n:ℝ)
  filter_upwards [hc.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with i hi
  let := isFiniteMeasure_of_le μ (h i)
  let v := μ - ν i
  let : IsFiniteMeasure v := inferInstanceAs (IsFiniteMeasure (μ - ν i))
  have hv : v ≤ μ := Measure.sub_le
  let g (x : X) := max (|f x| - (n:ℝ)) 0
  have hi' : v.real univ * n < ε/2 := hi
  have hg : Integrable g μ := (hf.abs.sub (integrable_const _)).sup (integrable_const _)
  have hb : (∫ x, g x ∂v) ≤ ∫ x, g x ∂μ :=
    integral_mono_measure hv (Eventually.of_forall fun _ => le_max_right _ _) hg
  have hu : ‖∫ x, f x ∂v‖ ≤ ∫ x, ((n:ℝ)+g x) ∂v := by
    refine norm_integral_le_of_norm_le ((integrable_const _).add (hg.mono_measure hv)) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    have h0 : |f x| - (n:ℝ) ≤ g x := le_max_left _ _
    linarith
  rw [integral_add (integrable_const _) (hg.mono_measure hv),integral_const,smul_eq_mul] at hu
  have he := integral_add_measure (hf.mono_measure hv) (hf.mono_measure (h i))
  rw [show v + ν i = μ from Measure.sub_add_cancel_of_le (h i)] at he
  rw [dist_comm,dist_eq_norm,he,add_sub_cancel_right]
  change (∫ x, g x ∂μ) < ε/2 at hn
  linarith

theorem integral_prod_submeasure_tendsto [IsFiniteMeasure μ]
    {κ : Measure Y} [IsFiniteMeasure κ] {η : ι → Measure Y}
    (h : ∀ i, ν i ≤ μ) (k : ∀ i, η i ≤ κ)
    (hm : Tendsto (fun i => (ν i).real univ) l (𝓝 (μ.real univ)))
    (km : Tendsto (fun i => (η i).real univ) l (𝓝 (κ.real univ)))
    {f : X × Y → ℝ} (hf : Integrable f (μ.prod κ)) :
    Tendsto (fun i => ∫ z, f z ∂((ν i).prod (η i))) l (𝓝 (∫ z, f z ∂(μ.prod κ))) := by
  refine integral_submeasure_tendsto (fun i => Measure.prod_mono (h i) (k i)) ?_ hf
  have hprod (ρ : Measure X) (τ : Measure Y) [IsFiniteMeasure τ] :
      (ρ.prod τ).real univ = ρ.real univ * τ.real univ := by
    simpa using (measureReal_prod_prod (μ:=ρ) (ν:=τ) (univ : Set X) (univ : Set Y))
  let : ∀ i, IsFiniteMeasure (η i) := fun i => isFiniteMeasure_of_le κ (k i)
  simp_rw [hprod]
  exact hm.mul km

end XXZ.Step70.Angles
end

/-! Step 70 determinant (14), (15). Relating logarithmic integrals
to the positive half-axis measures ρⱼ⁺, including their integrability. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace XXZ.Step70.Angles

def DetRow.positive (r : DetRow) : Measure ℝ :=
  positiveAxis.withDensity (fun x => ENNReal.ofReal (r.density x))

def logAt (θ x : ℝ) := log ‖detX x θ‖
def logBetween (θ ψ : ℝ) (z : ℝ × ℝ) := logPair θ ψ z.1 z.2

namespace DetRow.Bounded

variable {r t : DetRow} {C : ℝ} (h : r.Bounded C) (k : t.Bounded C)

include h

theorem positive_univ : r.positive univ = ENNReal.ofReal (∫ x, r.density x ∂positiveAxis) := by
  rw [DetRow.positive,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal h.integrable.restrict (Eventually.of_forall h.nonnegative)]

theorem positive_finite : IsFiniteMeasure r.positive :=
  ⟨by rw [h.positive_univ]; exact ENNReal.ofReal_lt_top⟩

theorem positive_real_le : r.positive.real univ ≤ r.mass := by
  rw [measureReal_def,h.positive_univ,ENNReal.toReal_ofReal (integral_nonneg h.nonnegative)]
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall h.nonnegative) h.integrable

theorem integral_positive (g : ℝ → ℝ) :
    (∫ x, g x ∂r.positive) = ∫ x, r.density x * g x ∂positiveAxis := by
  rw [DetRow.positive,integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (h.nonnegative x)]

theorem logAt_integrable (θ : ℝ) : Integrable (logAt θ) r.positive := by
  rw [DetRow.positive,integrable_withDensity_iff_integrable_smul' h.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (singleIntegrand_integrable h θ).congr (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (h.nonnegative x),logAt]

theorem logAt_norm_le (θ : ℝ) :
    (∫ x, ‖logAt θ x‖ ∂r.positive) ≤ C*r.mass * ∫ x, weightedSingle x ∂positiveAxis := by
  have hi := (singleIntegrand_integrable h θ).norm
  have hb := integral_mono_ae hi (weightedSingle_integrable.restrict.const_mul _)
    (singleIntegrand_bound h θ)
  rw [integral_const_mul] at hb
  rw [h.integral_positive]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
  refine Eventually.of_forall fun x => ?_
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (h.nonnegative x),logAt]

include k

private theorem product_measurable :
    Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (r.density z.1) * ENNReal.ofReal (t.density z.2)) :=
  (h.measurable.ennreal_ofReal.comp measurable_fst).mul
    (k.measurable.ennreal_ofReal.comp measurable_snd)

theorem integral_prod_positive (g : ℝ × ℝ → ℝ) :
    (∫ z, g z ∂(r.positive.prod t.positive)) =
      ∫ z, r.density z.1 * t.density z.2 * g z ∂positivePair := by
  rw [DetRow.positive,DetRow.positive,
    prod_withDensity h.measurable.ennreal_ofReal k.measurable.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul (product_measurable h k)
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (h.nonnegative z.1),
    ENNReal.toReal_ofReal (k.nonnegative z.2),smul_eq_mul]

theorem logBetween_integrable (θ ψ : ℝ) :
    Integrable (logBetween θ ψ) (r.positive.prod t.positive) := by
  rw [DetRow.positive,DetRow.positive,
    prod_withDensity h.measurable.ennreal_ofReal k.measurable.ennreal_ofReal,
    integrable_withDensity_iff_integrable_smul' (product_measurable h k)
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine (pairIntegrand_integrable h k θ ψ).congr (Eventually.of_forall fun z => ?_)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (h.nonnegative z.1),
    ENNReal.toReal_ofReal (k.nonnegative z.2),smul_eq_mul,logBetween]

theorem logBetween_norm_le (θ ψ : ℝ) :
    (∫ z, ‖logBetween θ ψ z‖ ∂(r.positive.prod t.positive)) ≤
      C*r.mass*(C*t.mass) * ∫ z, weightedPair z ∂positivePair := by
  have hi := (pairIntegrand_integrable h k θ ψ).norm
  have hb := integral_mono_ae hi (weightedPair_positive_integrable.const_mul _)
    (pairIntegrand_bound h k θ ψ)
  rw [integral_const_mul] at hb
  rw [h.integral_prod_positive k]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
  refine Eventually.of_forall fun z => ?_
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (h.nonnegative z.1),
    abs_of_nonneg (k.nonnegative z.2),logBetween]

end DetRow.Bounded
end XXZ.Step70.Angles
end
