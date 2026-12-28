import StringsIX.VertArea

/-! A common subsequence for all strict segments. -/
noncomputable section
namespace XXZ.StringsIX
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical ENNReal
set_option maxHeartbeats 700000
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)]
namespace Segment.Plane.Family
variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
  {μ : Measure ℝ} [NullSingletonClass μ] [IsProbabilityMeasure μ]
  {η : Measure (AddCircle (2*Real.pi))} [η.IsAddHaarMeasure] [IsProbabilityMeasure η]
  {J : ℕ → T → Point → ℝ}


def sampled (f : Family T ι) (r : T) (D : ℕ) (p : Point) (u : Sigma ι) :=
  Real.log ‖f.Q r u p D‖ / f.scale u - Real.log ‖f.Q r u p 1‖ / f.scale u

def follows (f : Family T ι) (J : ℕ → T → Point → ℝ) (r : T)
    (p : Point) (u : ℕ → Sigma ι) :=
  ∀ D, test f.e.α D p →
    Tendsto (fun n => f.sampled r D p (u n)) atTop (𝓝 (normalized J D r p))

omit [TopologicalSpace T] [PreconnectedSpace T] [NullSingletonClass μ]
  [IsProbabilityMeasure μ] [η.IsAddHaarMeasure] [IsProbabilityMeasure η] in
theorem along_samples {f : Family T ι} {r : T} {u : ℕ → Sigma ι}
    (h : ProbIX.Passes (μ.prod η) (f.errors J r) u) :
    ∀ᵐ p ∂μ.prod η, f.follows J r p u := by
  filter_upwards [h] with p hp D ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hp (D,k)] with n hn
  rw [Real.dist_eq]
  exact lt_trans (lt_of_not_ge (show ¬ 1 / ((k:ℝ)+1) ≤
      |f.sampled r D p (u n) - normalized J D r p| from fun he => hn ⟨ht,he⟩)) hk

theorem extract {f : Family T ι} (ha : f.e.α ∈ Set.Ioo (0:ℝ) Real.pi)
    (hp : ∀ᵐ p ∂μ.prod η, f.Results J p)
    {r : T} (hm : ∀ D, Measurable (J D r)) {B : Sigma ι → Prop}
    (hb : ∃ᶠ y in Prob.large (f.w r), B y) :
    ∃ u : ℕ → Sigma ι, StrictMono (Sigma.fst ∘ u) ∧ (∀ n, B (u n)) ∧
      ∀ᵐ p ∂μ.prod η, f.follows J r p u := by
  obtain ⟨u,hu,hb',h⟩ := ProbIX.diagonal (Prob.length (f.w r)) hb (f.small_area ha hp hm)
  exact ⟨u,hu,hb',along_samples h⟩

#print axioms along_samples
#print axioms extract
end Segment.Plane.Family
end XXZ.StringsIX
end
