import XXZ.PhaseFourOrbit
import XXZ.PhaseFourDetReal
import XXZ.PhaseFourDetEndpointJacobian

/-! Step 65, step65_orbit.md §3. Bounds required at a regular
real point. Here x = 2 cosh α and the coordinates are continued
in η at α. -/
noncomputable section
open Polynomial Filter Matrix Complex
open scoped Topology
namespace XXZ.Step65.Orbits
open Step33 Step37 Step37.FcWronskian Step65.Det

def RegularData (n : ℕ) (x K : ℝ) : Prop :=
  ∃ (α : ℂ) (w : Word n → ℂ → Index n → ℂ),
    (x : ℂ) = 2*cosh α ∧
    (∀ i, ContinuousAt (w i) α) ∧
    (∀ᶠ z in 𝓝[≠] α, ∀ i, site n (cosh z) (w i z) = X^(2*n)) ∧
    (∀ᶠ z in 𝓝[≠] α,
      value n z * (∏ i, (B (w i z)).det) = factor n z * (∏ i, (J (cosh z) (w i z)).det)) ∧
    (∀ i j, ‖w i α j‖ ≤ K) ∧
    ∀ i, ∃ D : Isotropic.Square n, J (cosh α) (w i α) * D = 1 ∧ ∀ j k, ‖D j k‖ ≤ K

open Set Step70.Shift

def RegularBounds (n : ℕ) (c : ℝ) (k : ℕ) : Prop :=
  ∀ x ∈ Ioo (-2:ℝ) 2, ∀ δ ∈ Ioc (0:ℝ) 1, Avoids n δ x →
    RegularData n x (Real.exp (c*n*cost x)/δ^k)

end XXZ.Step65.Orbits
