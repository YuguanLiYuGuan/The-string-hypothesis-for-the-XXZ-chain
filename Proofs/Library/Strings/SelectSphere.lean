import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Compactness of measures on the Riemann sphere. Probability
normalization followed by multiplication by mass also covers zero mass. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology NNReal
set_option maxHeartbeats 1650000

theorem extract_measure {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [SeparableSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → FiniteMeasure X) {c : ℝ}
    (hc : Tendsto (fun n => (μ n : Measure X).real univ) atTop (𝓝 c)) :
    ∃ (ν : FiniteMeasure X) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (μ ∘ σ) atTop (𝓝 ν) ∧ (ν : Measure X).real univ = c := by
  have hn : 0 ≤ c := ge_of_tendsto hc (Eventually.of_forall fun _ => measureReal_nonneg)
  let C : ℝ≥0 := ⟨c,hn⟩
  have hm : Tendsto (fun n => (μ n).mass) atTop (𝓝 C) := NNReal.tendsto_coe.mp hc
  obtain ⟨ρ,σ,hσ,hρ⟩ := CompactSpace.tendsto_subseq (fun n => (μ n).normalize)
  have ht : Tendsto (μ ∘ σ) atTop (𝓝 (C • ρ.toFiniteMeasure)) := by
    have hv := (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ρ).comp hρ
    have hw := (hm.comp hσ.tendsto_atTop).smul hv
    apply hw.congr'
    exact Eventually.of_forall fun n => (μ (σ n)).self_eq_mass_smul_normalize.symm
  refine ⟨_,σ,hσ,ht,?_⟩
  exact tendsto_nhds_unique (NNReal.tendsto_coe.mpr ht.mass) (hc.comp hσ.tendsto_atTop)

scoped instance sphereMeasurable : MeasurableSpace (OnePoint ℂ) := borel _
scoped instance sphereBorel : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

theorem sphere_subsequence (μ : ℕ → FiniteMeasure (OnePoint ℂ)) {c : ℝ}
    (hc : Tendsto (fun n => (μ n : Measure (OnePoint ℂ)).real univ) atTop (𝓝 c)) :
    ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (μ ∘ σ) atTop (𝓝 ν) ∧ (ν : Measure (OnePoint ℂ)).real univ = c := by
  let e := onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3)
    (by rw [Complex.finrank_real_complex,Fintype.card_fin])
  let : MetrizableSpace (OnePoint ℂ) := e.isEmbedding.metrizableSpace
  let : SecondCountableTopology (OnePoint ℂ) := e.isEmbedding.secondCountableTopology
  exact extract_measure μ hc

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.extract_measure
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sphere_subsequence
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
