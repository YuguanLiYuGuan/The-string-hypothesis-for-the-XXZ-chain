import StringsIX.SelectIntegral
import StringsIX.SelectSphere
import StringsIX.SelectWeak

/-! Send the measurable chart coordinates to the one-point
compactification of the complex plane before taking weak limits. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000


def chart (z : OnePoint ℂ) : Point := z.elim infinity Sum.inl

theorem measurable_chart : Measurable chart := by
  intro t ht
  have h : MeasurableSet (((↑) : ℂ → OnePoint ℂ) '' (Sum.inl ⁻¹' t)) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image' (measurable_inl ht)
  by_cases hi : infinity ∈ t
  · convert h.insert OnePoint.infty using 1
    ext z
    induction z using OnePoint.rec <;> simp [chart,hi]
  convert h using 1
  ext z
  induction z using OnePoint.rec <;> simp [chart,hi]

def coordinate : Point ≃ᵐ OnePoint ℂ where
  toFun := Sum.elim (fun z => ↑z) (fun _ => OnePoint.infty)
  invFun := chart
  left_inv := by
    rintro (z|⟨⟩) <;> rfl
  right_inv := by
    intro z
    induction z using OnePoint.rec <;> rfl
  measurable_toFun := OnePoint.continuous_coe.measurable.sumElim measurable_const
  measurable_invFun := measurable_chart

def onSphere (μ : Measure Point) (h : IsFiniteMeasure μ) : FiniteMeasure (OnePoint ℂ) :=
  ⟨μ.map coordinate,by
    have : IsFiniteMeasure μ := h
    infer_instance⟩

theorem sphere_mass {μ : Measure Point} (h : IsFiniteMeasure μ) :
    (onSphere μ h : Measure (OnePoint ℂ)).real univ = μ.real univ := by
  change (μ.map coordinate).real univ = _
  rw [map_measureReal_apply coordinate.measurable MeasurableSet.univ,preimage_univ]

theorem sphere_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Point} (h : IsFiniteMeasure μ) (F : Point → E) :
    (∫ y, F (chart y) ∂(onSphere μ h : Measure (OnePoint ℂ))) = ∫ x, F x ∂μ := by
  change (∫ y, F (coordinate.symm y) ∂μ.map coordinate) = _
  rw [integral_map_equiv]
  simp

variable {L M d : ℕ → ℕ} {Q : ℕ → ℂ → ℂ} {G : ℕ → ℂ → Point → ℝ}
  {μ : ℕ → Measure Point}

theorem potential_subsequence
    (h : ∀ n, PotentialIdentity (L n) (M n) (d n) (Q n) (G n) (μ n))
    {c : ℝ} (hc : Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 c)) :
    ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n => onSphere (μ (σ n)) (h (σ n)).1) atTop (𝓝 ν) ∧
      (ν : Measure (OnePoint ℂ)).real univ = c := by
  apply sphere_subsequence (fun n => onSphere (μ n) (h n).1)
  exact hc.congr' <| Eventually.of_forall fun n =>
    ((h n).2.1.symm.trans (sphere_mass (h n).1).symm)

theorem source_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm : ∀ n, IsFiniteMeasure (μ n)) {ν : FiniteMeasure (OnePoint ℂ)}
    (hw : Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν))
    (F : Point → E) (hF : Continuous (fun z => F (chart z))) :
    Tendsto (fun n => ∫ x, F x ∂μ n) atTop
      (𝓝 (∫ z, F (chart z) ∂(ν : Measure (OnePoint ℂ)))) := by
  apply (kernel_limit hw hF).congr'
  exact Eventually.of_forall fun n => sphere_integral (hm n) F

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.measurable_chart
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sphere_mass
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sphere_integral
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.potential_subsequence
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.source_limit
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
