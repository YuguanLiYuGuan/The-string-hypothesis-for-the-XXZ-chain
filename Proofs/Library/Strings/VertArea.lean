import StringsIX.ProbIXProduct
import StringsIX.PathResult

/-! Convert an integral of the true probability of an error into
a statement on the area of the same error for the sampled branch.
No integrability of log|Q| on the sample space is used. -/
noncomputable section
namespace XXZ.StringsIX
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical ENNReal
set_option maxHeartbeats 700000
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)]
namespace ProbIX

theorem small_integral {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (w : Prob.Weights ι) (F : Sigma ι → X → Prop)
    (hm : ∀ y, MeasurableSet {x | F y x})
    (h : Tendsto (fun L => ∫ x, Prob.event_probability w F L x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun y => μ {x | F y x}) (Prob.large w) (𝓝 0) := by
  refine area_tendsto w _ ?_
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  rw [ENNReal.ofReal_zero] at ht
  refine ht.congr' ?_
  filter_upwards [Prob.event_bound w F] with L hL
  have he : Integrable (Prob.event_probability w F L) μ := by
    refine (integrable_const (1:ℝ)).mono' (Prob.event_measurable w F hm L).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hL x).1]
    exact (hL x).2
  change ENNReal.ofReal (∫ x, Prob.event_probability w F L x ∂μ) = _
  rw [ofReal_integral_eq_lintegral_ofReal he (Eventually.of_forall fun x => (hL x).1),
    average_eq_integral w (μ:=μ) (E:=fun y => {x | F y x}) hm]
  refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
  rw [pointFailure_eq]
  simp [Prob.fail,Prob.event_probability]
  apply congrArg ENNReal.ofReal
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases h : F ⟨L,i⟩ x <;> simp [h]

end ProbIX

namespace Segment.Plane.Family
variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
  {μ : Measure ℝ} [NullSingletonClass μ] [IsProbabilityMeasure μ]
  {η : Measure (AddCircle (2*Real.pi))} [η.IsAddHaarMeasure] [IsProbabilityMeasure η]
  {J : ℕ → T → Point → ℝ}

def errors (f : Family T ι) (J : ℕ → T → Point → ℝ) (r : T)
    (j : ℕ × ℕ) (u : Sigma ι) : Set Point :=
  {p | discrepancy (test f.e.α j.1) j.1 (f.Q r) f.scale (normalized J j.1 r)
    (1/((j.2:ℝ)+1)) u p}

theorem small_area (f : Family T ι)
    (ha : f.e.α ∈ Set.Ioo (0:ℝ) Real.pi)
    (hp : ∀ᵐ p ∂μ.prod η, f.Results J p)
    {r : T} (hm : ∀ D, Measurable (J D r)) :
    ProbIX.Small (Prob.large (f.w r)) (μ.prod η) (f.errors J r) := by
  rintro ⟨D,n⟩
  have hI : Measurable (normalized J D r) := by
    unfold normalized
    split
    · exact measurable_const
    exact hm D
  exact ProbIX.small_integral (f.w r) _
    (discrepancy_measurable (test_measurable f.e.α D) (f.mq r) hI f.scale (1/((n:ℝ)+1)))
    (f.difference ha hp (hm D) (by positivity))

#print axioms XXZ.StringsIX.ProbIX.small_integral
#print axioms small_area
end Segment.Plane.Family
end XXZ.StringsIX
end
