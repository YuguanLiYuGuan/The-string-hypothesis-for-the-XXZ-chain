import AnnalsGibbs.QBoundary
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination

/-! §2, the scalar elimination for the two boundary conditions.
The periodic spin reversed eigenvalue has the factor z⁻¹.
For open ends keep the scalar which clears the apparent pole. -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open Complex AnnalsGibbs
variable {P R τ : ℂ → ℂ} {L N M : ℕ} {η z : ℂ} {g h : ℝ}
set_option maxHeartbeats 1600000

def W (P R A B : ℂ → ℂ) (η u : ℂ) :=
  A u * P (2*u+η) * R (2*u-η) - B u * P (2*u-η) * R (2*u+η)

def Shift (w D : ℂ → ℂ) (η : ℂ) : Prop :=
  ∀ u : ℂ, w u * D (u+η) = w (u+η) * D u

theorem eliminate {A B D : ℂ → ℂ}
    (hp : ∀ u, τ u * P (2*u+η) =
      D (u+η) * B u * P (2*u-η) + D u * A (u+η) * P (2*u+3*η))
    (hr : ∀ u, τ u * R (2*u+η) =
      D (u+η) * A u * R (2*u-η) + D u * B (u+η) * R (2*u+3*η)) :
    Shift (W P R A B η) D η := by
  intro u
  rw [W,W,show 2*(u+η)+η = 2*u+3*η by ring,show 2*(u+η)-η = 2*u+η by ring]
  linear_combination R (2*u+η)*(hp u) - P (2*u+η)*(hr u)

theorem periodic_shift (hz : z ≠ 0)
    (hp : (Q.periodic L N sinh cosh (fun u => τ u / z) η z⁻¹).TQ P)
    (hr : (Q.periodic L M sinh cosh τ η z).TQ R) :
    Shift (W P R (fun _ => 1) (fun _ => z) η) (fun u => sinh u ^ L) η := by
  apply eliminate (τ := τ)
  · intro u
    have hu := hp u
    simp only [Q.periodic,div_eq_mul_inv] at hu
    field_simp at hu
    rw [mul_comm η 3] at hu
    linear_combination hu
  · intro u
    have hu := hr u
    simp only [Q.periodic] at hu
    linear_combination hu

def B (η : ℂ) (g h : ℝ) := Q.ends sinh cosh η g h

theorem reverse (η : ℂ) (g h : ℝ) (u : ℂ) : B η (-g) (-h) u = B η g h (-u) := by
  simp only [B,Q.ends,Q.boundary,sinh_neg,cosh_neg,Complex.ofReal_neg]
  ring

theorem open_shift
    (hp : (Q.openEnds L N sinh cosh τ η (-g) (-h)).TQ P)
    (hr : (Q.openEnds L M sinh cosh τ η g h).TQ R) :
    Shift (W P R (B η g h) (fun u => B η g h (-u)) η)
      (fun u => sinh (2*u) * sinh u ^ (2*L)) η := by
  apply eliminate (τ := fun u => sinh (2*u+η)*τ u)
  · intro u
    have hu := hp u
    simp only [Q.openEnds,← B.eq_def,reverse] at hu
    rw [show -u-η= -(u+η) by ring, neg_neg] at hu
    rw [mul_add]
    linear_combination hu
  · intro u
    have hu := hr u
    simp only [Q.openEnds,← B.eq_def] at hu
    rw [show -u-η= -(u+η) by ring] at hu
    rw [mul_add]
    linear_combination hu

#print axioms eliminate
#print axioms periodic_shift
#print axioms open_shift
end XXZ.StringsIX.Wronskian
end
