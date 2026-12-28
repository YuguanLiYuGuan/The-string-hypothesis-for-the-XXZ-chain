import StringsIX.CenterResult

/-! The thermal weights below are defined by the very eigenvectors
used for the transfer matrices. Reordering them by a separate
diagonalization of H would lose the specification at resonance. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1800000


open Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator
variable {c : Model} {b z Δ B C γ δ : ℝ} {r a : Bool}
  {Z : ℝ → ℕ → ℂ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob


open Reorder.Fusion Selection
variable {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}

def basisEnergy (c : Model) (m : ℕ → ℕ) (V : ∀ L, Frame L (m L))
    (L : ℕ) (i : Sector L (m L)) : ℝ :=
  if c.per then Twisted.energy c.t c.b (liftVector (spinBasis (V L) i))
    else ABA.Energy.meanEnergy c.t c.b c.d (liftVector (spinBasis (V L) i))

theorem at_angle (h : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L)) :
    ∀ᶠ L in atTop, ∀ i,
      reduced (Real.cos c.t) (if c.per then 0 else c.b) (if c.per then 0 else c.d)
        (if c.per then c.b else 0) c.per L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (c.basisEnergy m V L i:ℂ) • ofLp (liftVector (spinBasis (V L) i)) := by
  cases hp : c.per
  · have hh : ∀ L, Fixed false L (m L) c.t c.b c.d (V L) (f L) (q L) := by
      rw [←hp]
      exact h
    simp only [basisEnergy,hp,Bool.false_eq_true,ite_false]
    exact (open_levels c.hn hh).2.1
  · have hh : ∀ L, Fixed true L (m L) c.t c.b c.d (V L) (f L) (q L) := by
      rw [←hp]
      exact h
    simp only [basisEnergy,hp,ite_true]
    exact (periodic_levels c.hn hh).2.1

theorem on_selected
    (h : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L)) :
    ∀ᶠ L in atTop, ∀ i,
      reduced (Real.cos c.t) (if c.per then 0 else c.b) (if c.per then 0 else c.d)
        (if c.per then c.b else 0) c.per L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (c.basisEnergy m V L i:ℂ) • ofLp (liftVector (spinBasis (V L) i)) :=
  at_angle (fun L => (h L).fixed c.hn)

#print axioms at_angle
#print axioms on_selected
end XXZ.StringsIX.Resonance.Model
end
