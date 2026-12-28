import StringsIX.AssignIXPlans

/-! The integer counts per site are dominated by the unrounded
occupations, including the types left out by the finite truncation. -/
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


def centres (n L : ℕ) (g : J × ℤ) : ℝ :=
  if g ∈ p.finite n then
    (⌊(1-p.mesh n) * L * quota m D (p.mesh n) factor g⌋₊ : ℝ) / L
  else 0

def used (n L : ℕ) (g : J × ℤ) :=
  (l g.1:ℝ) * p.centres n L g

theorem centres_bound (n L : ℕ) (g : J × ℤ) :
    0 ≤ p.centres n L g ∧ p.centres n L g ≤ quota m D (p.mesh n) factor g := by
  have hp : 0 ≤ quota m D (p.mesh n) factor g :=
    mul_nonneg p.pos.le measureReal_nonneg
  unfold centres
  split
  · refine ⟨by positivity,?_⟩
    by_cases hL : 0 < L
    · have he := (p.rad n).trans (p.small n)
      have hs : 0 ≤ 1 - p.mesh n := sub_nonneg.mpr (p.upper n)
      apply (div_le_iff₀ (by positivity : 0 < (L:ℝ))).mpr
      apply (Nat.floor_le (by positivity : 0 ≤ (1-p.mesh n) * L * quota m D (p.mesh n) factor g)).trans
      rw [mul_assoc,mul_comm (quota _ _ _ _ _) _]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    have hz : L = 0 := by omega
    simpa [hz] using hp
  exact ⟨le_rfl,hp⟩

theorem used_total (n L : ℕ) :
    HasSum (p.used n L) ((requested p.layout p.mesh n L : ℝ) / L) := by
  have hu : ∀ g ∉ p.finite n, p.used n L g = 0 := by
    intro g hg
    simp [used,centres,hg]
  have hh : HasSum (p.used n L) (∑ g ∈ p.finite n, p.used n L g) :=
    hasSum_sum_of_ne_finset_zero hu
  suffices he : ∑ g ∈ p.finite n, p.used n L g =
      (requested p.layout p.mesh n L:ℝ) / L by rwa [he] at hh
  rw [← Finset.sum_attach,requested,member_card,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro g _
  rw [used,centres,ite_eq_left g.property,←mul_div_assoc,Nat.cast_mul]
  rfl

#print axioms centres_bound
#print axioms used_total
end Plans
end XXZ.StringsIX.Assign
end
