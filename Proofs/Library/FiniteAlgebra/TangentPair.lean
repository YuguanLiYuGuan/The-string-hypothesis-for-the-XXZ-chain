import XXZ.PhaseThreePrimitiveGerm

noncomputable section
open Filter Polynomial Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open FusionPhysicalFrozenRows Comparison
variable {n : ℕ} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → ℂ[X]}

def atShift (p : Line n) (f : Fin (2*n) → ℤ) (e : ℕ) (z : ℂ) :=
  p.baxter (p.q^(e:ℤ) * z) / p.q^(order f (e:ℤ))

structure Pair (p p' : ℕ → Line n) (f : Fin (2*n) → ℤ) (b : Fin (2*n) → ℂ)
    (δ : ℕ → ℂ) (D : ℕ → ℂ[X]) : Prop where
  same : ∀ i, (p i).q = (p' i).q
  small : Tendsto (fun i => (p i).q) atTop (𝓝 0)
  scale_ne : ∀ᶠ i in atTop, δ i ≠ 0
  scale_zero : Tendsto δ atTop (𝓝 0)
  base : ∀ e : ℕ, ∀ᶠ z in cofinite, Tendsto
    (fun i => atShift (p i) f e z) atTop (𝓝 (layer f b e z))
  diff : ∀ e : ℕ, ∀ᶠ z in cofinite, Tendsto
    (fun i => (atShift (p i) f e z - atShift (p' i) f e z) / δ i)
      atTop (𝓝 ((D e).eval z))

end XXZ.Step61.Fixed.Anchor.RowDiff
