import XXZ.PhaseThreeFrozenEqual

/-! Normalization used in comparing two lines with identical limiting signs. -/
noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open Comparison FusionPhysicalFrozenShift

variable {n : ℕ} {p p' : ℕ → Line n} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {δ : ℕ → ℂ} {D : ℕ → ℂ[X]}

structure Endpoints (p p' : ℕ → Line n) (f : Fin (2*n) → ℤ) (b : Fin (2*n) → ℂ) : Prop where
  zero : ∀ᶠ i in atTop, Fused.tip f (p i) 0 = Fused.tip f (p' i) 0
  ends : ∀ j : ℕ, Even j → ∃ c : ℂ,
    Tendsto (fun i => Fused.tip f (p i) j) atTop (𝓝 c) ∧
    Tendsto (fun i => Fused.tip f (p' i) j) atTop (𝓝 c) ∧
    (∀ r : ℕ, j = r+1 → -1 ∈ ShapeData.O f b r → c ≠ 0)

structure Marked (p p' : ℕ → Line n) (f : Fin (2*n) → ℤ) (b : Fin (2*n) → ℂ)
    (δ : ℕ → ℂ) (D : ℕ → ℂ[X]) : Prop extends Pair p p' f b δ D, Endpoints p p' f b where
  allDiff : ∀ e : ℕ, ∀ z : ℂ, Tendsto
    (fun i => (atShift (p i) f e z - atShift (p' i) f e z) / δ i)
      atTop (𝓝 ((D e).eval z))
  tips : ∀ j : ℕ, Even j → ∃ c : ℂ, Tendsto
    (fun i => (Fused.tip f (p i) j - Fused.tip f (p' i) j) / δ i) atTop (𝓝 c)

end XXZ.Step61.Fixed.Anchor.RowDiff

