import StringsIX.AssignIXTestLimit

/-! The converging test is the ordinary sum over physical strings with
their actual integer multiplicities, normalized by the number of sites. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set LineMeasures.Cylinder
open scoped Classical Topology BoundedContinuousFunction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ

variable {J : Type} {l : J → ℕ} {m : J → Measure Base}
    [∀ j, IsFiniteMeasure (m j)] {D : Set ℝ} {η ν factor : ℝ}
open XXZ.Annals.Matching XXZ.Annals.Matching.Layout LineMeasures
open XXZ.StringsIX.Resonance.Opp.Absolute
variable {u : J → Angle} {a : Angle} {F : Finset (J × ℤ)}

namespace Plans
variable (p : Plans u a l m D factor ν)

theorem centre_test_eq (n L : ℕ) (j : J) (f : ℝ →ᵇ ℝ) :
    p.centre_test n L j f =
      (∑ g : p.finite n, if g.val.1 = j then
        (((p.layout n).request (p.mesh n) L g):ℝ) * f (middle (p.mesh n) g.val.2)
        else 0) / L := by
  have hh : ∀ g ∉ p.finite n, p.used n L g * p.test n j f g = 0 := by
    intro g hg
    simp [used,centres,hg]
  rw [centre_test,tsum_eq_sum hh,← Finset.sum_attach,Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro g _
  rw [test,used,centres,ite_eq_left g.property]
  split
  · rename_i hj
    have hn : (l j:ℝ) ≠ 0 := (Nat.cast_pos.mpr (p.lengths j)).ne'
    rw [hj,mul_assoc,mul_div_cancel_left₀ _ hn,div_mul_eq_mul_div]
    rfl
  simp

#print axioms centre_test_eq
end Plans
end XXZ.StringsIX.Assign
end
