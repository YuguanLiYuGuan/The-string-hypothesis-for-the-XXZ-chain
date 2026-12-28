import StringsIX.OpSegPaths
import StringsIX.OpSegMeasured

/-! The irrational case of the potential difference. At each fixed
length the conditional probability of an error at least ε, integrated
over the observation point, tends to zero. The hypotheses specify the
path of rates, inversion estimates and final translated samples.
The geometry, subdivision, counting and averaging are conclusions. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
set_option maxHeartbeats 1250000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

theorem test_measurable (a : ℝ) (D : ℕ) : MeasurableSet {z | test a D z} := by
  apply strict_measurable (H:=fun z k => H a z k)
  intro k
  unfold H edgeHeight
  exact (((measurable_fst.cosh.sub (measurable_snd.add measurable_const).norm.cos).div
    measurable_const).sqrt).log

variable {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {T : Type} [TopologicalSpace T] [PreconnectedSpace T] {t : T}
  {w : Prob.Weights ι} {a : ℝ} {D : ℕ} {s : Sigma ι → ℝ} {I : Point → ℝ}
  {q h : Sigma ι → Point → ℕ → ℂ}
  {μ : Measure ℝ} {ν : Measure (AddCircle (2*Real.pi))}
  [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]

theorem exceptions (ha : Irrational (a/Real.pi))
    (hs : ∀ᶠ y in Prob.large w, (y.1:ℝ) ≤ s y)
    (hq : ∀ y k, Measurable fun z => q y z k)
    (hh : ∀ y k, Measurable fun z => h y z k)
    (hp : ∀ᵐ z ∂μ.prod ν, Paths a D w q h s I t z) :
    Tendsto (fun L => ∫ z, Prob.event_probability w
      (exceptional (test a D) D q h) L z ∂μ.prod ν) atTop (𝓝 0) := by
  refine enclosed_average (t:=t) (D:=D) (preserves μ ν a)
    (exceptional_measurable (test_measurable a D) hq hh) ?_
  intro N
  filter_upwards [geometry μ ν ha,hp] with z hz hp'
  obtain ⟨b,j,hb,hj,ho⟩ := hz.2 (N+D)
  exact hp'.enclosed hs hz.1 hb hj ho

theorem difference (ha : Irrational (a/Real.pi))
    (hs : ∀ᶠ y in Prob.large w, (y.1:ℝ) ≤ s y)
    (hq : ∀ y k, Measurable fun z => q y z k)
    (hh : ∀ y k, Measurable fun z => h y z k)
    (hI : Measurable I) (hp : ∀ᵐ z ∂μ.prod ν, Paths a D w q h s I t z)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫ z, Prob.event_probability w
      (discrepancy (test a D) D q s I ε) L z ∂μ.prod ν) atTop (𝓝 0) := by
  have ht : Tendsto s (Prob.large w) atTop :=
    tendsto_atTop_mono' _ hs ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (Prob.length w))
  refine difference_average hε ht ?_
    (exceptional_measurable (test_measurable a D) hq hh)
    (discrepancy_measurable (test_measurable a D) hq hI s ε)
    (exceptions ha hs hq hh hp)
  filter_upwards [geometry μ ν ha,hp] with z hz hp'
  obtain ⟨b,j,hb,hj,ho⟩ := hz.2 D
  exact hp'.left_rate hb hj ho

#print axioms XXZ.StringsIX.Segment.Plane.test_measurable
#print axioms XXZ.StringsIX.Segment.Plane.exceptions
#print axioms XXZ.StringsIX.Segment.Plane.difference
end XXZ.StringsIX.Segment.Plane
end
