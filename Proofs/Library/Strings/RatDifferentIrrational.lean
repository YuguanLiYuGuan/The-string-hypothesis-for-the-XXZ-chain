import StringsIX.RatDifferentPlane
import StringsIX.RatDifferentAxis

/-! Irrational t/π in the reduced parameter range. The sign σ
records which remainder is larger at the current subtraction step. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Plane
open XXZ.Step70.Angles
variable {t b₀ : ℝ} {T : ℕ → ℝ → ℝ}

def sign (α : ℝ) (j : ℕ) : ℂ :=
  if (state α j).b α < (state α j).a α then 1 else -1

theorem scale_nonzero (ht : Irrational (t/Real.pi)) (j : ℕ) :
    scale (Q.hyperbolic t) (sign (t/Real.pi) j) ≠ 0 := by
  apply scale_ne (separated_sinh_zero ht)
  unfold sign
  split <;> norm_num

theorem different {P : Source (Q.hyperbolic t) b₀} (ht : Irrational (t/Real.pi))
    (ha : t/Real.pi < 1/2) (h : P.Identities)
    (hχ : b₀ = 0 → ∃ z : ℝ, ∀ d y, P.Z b₀ d y = (trace z d:ℂ))
    (hrow : ∀ j, (row (t/Real.pi) (scale_nonzero ht) j).Equation P (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x := by
  let B : Table P T :=
    ⟨row (t/Real.pi) (scale_nonzero ht),⟨_,scale_nonzero ht 0,initial ha (scale_nonzero ht)⟩,
      increasing ht (scale_nonzero ht),hrow,hpos⟩
  have hp : B.Phases := Table.plane_phases B ht (phase _ (scale_nonzero ht))
  exact B.different_trace h hp hχ hij ho hu k

end Plane

#print axioms XXZ.AnnalsGibbs.Distinct.Plane.scale_nonzero
#print axioms XXZ.AnnalsGibbs.Distinct.Plane.different
end XXZ.AnnalsGibbs.Distinct
end
