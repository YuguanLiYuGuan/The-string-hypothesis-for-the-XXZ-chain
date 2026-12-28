import XXZ.PhaseFourOrbit
import XXZ.PhaseFourSiteDirections

/-! Step 63 resonance §§2–4 with the exponential scale of
Step 65 orbit §3. The two inputs apply to the same physical frame.
The angular derivative is with respect to η. The norm in the site
variation is the sup norm of the 2n low coefficients. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step65.Orbits
open Step33 Step37 Step37.FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site
  Step61.Auxiliary

structure NodeValues (n m d : ℕ) (K : ℝ) (A B : ℂ → ℂ[X]) : Prop where
  a : ∀ j : Fin n, ‖(A (angle d m)).coeff j.val‖ ≤ K
  b : ∀ j : Fin n, ‖(B (angle d m)).coeff j.val‖ ≤ K
  du : ∀ j : Fin n, ‖deriv (fun z => (A z).coeff j.val) (angle d m)‖ ≤ K
  dv : ∀ j : Fin n, ‖deriv (fun z => (B z).coeff j.val) (angle d m)‖ ≤ K

def NodeVariation (n m d : ℕ) (K : ℝ) (A B : ℂ → ℂ[X]) : Prop :=
  ∀ y : Values n 0, ∃ e : ℂ → Values n 0, DifferentiableAt ℂ e (angle d m) ∧
    (∀ᶠ z in 𝓝[≠] angle d m, Jac.partialMap
      (fun p : ℂ × Values n 0 => original n p.1 p.2)
      (z,unscaled n (δ m z)⁻¹ (data n A B z))
      (unscaled n (δ m z)⁻¹ (e z)) = y) ∧ ‖e (angle d m)‖ ≤ K*‖y‖

def NodeData (n m d : ℕ) (K : ℝ) : Prop :=
  ∃ O H A B τ, Step61.Site.Homogeneous n m d O H A B τ ∧
    ∀ i, NodeValues n m d K (A i) (B i) ∧ NodeVariation n m d K (A i) (B i)

def NodeBounds : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ n in atTop, ∀ m d : ℕ, 2 ≤ m → m ≤ n → d.Coprime m →
    0 < d → d < m → NodeData n m d (Real.exp (c*n*cost (Arithmetic.Near.node m d)))

end XXZ.Step65.Orbits
