import AFZScale
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric Raw
open scoped Topology Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace EndChart
variable {s c : ℂ → ℂ} {E : Set ℝ} {Y : EndChart s c E}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {N : ℕ → ℕ} {a : ℂ} {g : ∀ n, Ω n → ℂ → ℂ}

def Small (P : ∀ n, Measure (Ω n)) (N : ℕ → ℕ) (S : ∀ n, Ω n → Set ℝ)
    (y : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ p : Sigma Ω in likely P,
    {x ∈ S p.1 p.2 | |y x| ≤ δ}.Finite ∧
    ({x ∈ S p.1 p.2 | |y x| ≤ δ}.ncard : ℝ) / N p.1 ≤ ε

/-- Tests may be taken anywhere on the full real spectral axis,
including outside the physical half for a reflecting chain. -/
structure Window (Y : EndChart s c E) (D : Set ℝ) (test : ℝ → Prop) : Prop where
  inj : Function.Injective Y.y
  safe : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ D, 0 < |Y.y x| → |Y.y x| ≤ δ → x ∉ E
  pick : ∀ δ : ℝ, 0 < δ → ∃ u v, u < v ∧
    ∀ x ∈ Icc u v, test x ∧ Y.valid δ x

def Imag (P : ∀ n, Measure (Ω n)) (test : ℝ → Prop)
    (ψ : ∀ n, Ω n → ℂ → ℂ) :=
  ∀ u v, u < v → (∀ x ∈ Icc u v, test x) →
    ∀ᶠ p : Sigma Ω in likely P, ∃ x ∈ Icc u v, (ψ p.1 p.2 x).re = 0

variable {d : ℕ} {D : Set ℝ} {test : ℝ → Prop} {S : ∀ n, Ω n → Set ℝ}
end EndChart

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
