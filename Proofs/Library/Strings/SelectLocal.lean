import StringsIX.SelectFubini
import StringsIX.SelectMoving

/-! Convergence of the pointwise scalar potentials in Lᵖ on any
observation set of finite measure. The kernel is required to be
jointly measurable in source and observation and jointly continuous
in Lᵖ in the parameter and source. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open scoped ENNReal
variable {Y : Type} [MeasurableSpace Y] {m : Measure Y} [IsFiniteMeasure m]
  {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

variable {X A : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace A]
  {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X} {u : ℕ → A} {a : A}

theorem local_kernel_limit (hw : Tendsto μ atTop (𝓝 ν)) (hu : Tendsto u atTop (𝓝 a))
    (G : A → X → Y → ℝ) (hG : ∀ b, Measurable (Function.uncurry (G b)))
    (F : A → X → Lp ℝ p m) (hF : Continuous (Function.uncurry F))
    (he : ∀ b x, ⇑(F b x) =ᵐ[m] G b x) :
    Tendsto (fun n => eLpNorm
      ((fun y => ∫ x, G (u n) x y ∂(μ n : Measure X)) -
       (fun y => ∫ x, G a x y ∂(ν : Measure X))) p m) atTop (𝓝 0) := by
  have h (b : A) (ρ : FiniteMeasure X) :
      ⇑(∫ x, F b x ∂(ρ : Measure X)) =ᵐ[m] fun y => ∫ x, G b x y ∂(ρ : Measure X) := by
    have hc : Continuous (F b) := hF.comp (continuous_const.prodMk continuous_id)
    exact integral_representative
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hG b).aestronglyMeasurable (he b)
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (moving_kernel_limit hw hu F hF)
  exact ht.congr' <| Eventually.of_forall fun n =>
    eLpNorm_congr_ae ((h (u n) (μ n)).sub (h a ν))

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.local_kernel_limit
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
