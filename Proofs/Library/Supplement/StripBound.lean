import AFUEnds
import Bridge.StepsRatePlane
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
open Lim Seg Plane Ang Inv
def BoundAt (L : ℕ) {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) (t φ : ℝ) (H : ℕ → ℕ → ℂ → ℂ)
    (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (D : ℕ) (N : ℕ → ℕ) (d : ℕ → ℂ → ℂ) (K : Set ℂ) (C : ℝ) : Prop :=
  ∀ ζ ∈ K,
    ∫⁻ ω, ‖Inv.wron (fun w => H L 0 w * H L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) / (2 * (N L : ℂ)) -
        Inv.quot (fun w => H L 0 w * H L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) * d L ζ‖ₑ ∂ℙ L ≤
      ENNReal.ofReal (C * ((L:ℝ)^(-(1/4) : ℝ) * Real.sqrt (Real.log L)))
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
end
