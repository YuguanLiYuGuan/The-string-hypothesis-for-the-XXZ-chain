import StringsIX.RatDifferentIrrational
import StringsIX.RatDifferentInput

/-! Lemma 6.4 for the reflected easy-plane convention. The physical range
is 0 < t/π ≤ 1/2. Only the upper bound is used here, and equality
is excluded by irrationality. The density formula is needed
only on the real line where the four endpoint factors are nonzero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Input
variable {t b₀ : ℝ} {T : ℕ → ℝ → ℝ}

theorem irrational {P : Source (Q.hyperbolic t) b₀} (A : Input P)
    (ht : Irrational (t/Real.pi)) (ha : t/Real.pi ≤ 1/2)
    (hrow : ∀ j, (Plane.row (t/Real.pi) (Plane.scale_nonzero ht) j).Equation P (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x := by
  have hlt := ha.lt_of_ne (by simpa using ht.ne_rational 1 2)
  exact Plane.different ht hlt (A.thermal.identities (separated_sinh_zero ht))
    (fun h => ⟨A.thermal.field,A.thermal.constant h⟩)
    (fun j => (hrow j).extend A.thermal.field) hpos hij ho hu k

end Input

#print axioms XXZ.AnnalsGibbs.Distinct.Input.irrational
end XXZ.AnnalsGibbs.Distinct
end
