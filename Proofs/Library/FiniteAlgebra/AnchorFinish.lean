import XXZ.PhaseThreeAnchorSign
import XXZ.PhaseThreeOffAxis

/-! Coarse height bound sufficient for the off-axis theorem. No exact
evaluation of the discriminant of an angular grid is required. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open Step33 Step37 Comparison
variable {n : ℕ}
local notation "I" => Word n
local notation "J" => Fin (2*n)

namespace Readings
variable (A : Readings n)

theorem bound_pos (a : I) : 0 < A.bound a := by
  have hu : 0 < A.unsigned a := by
    refine prod_pos (fun j _ => ?_)
    by_cases h : 0 < A.m a j
    · exact pow_pos (A.den_pos a j h) _
    have h0 : (A.slots a j).card = 0 := by have := A.slots_le a j;omega
    simp [h0]
  have hp : 0 < ∏ j ∈ A.ends a, 2*A.den a j :=
    prod_pos fun j hj => Nat.mul_pos (by decide) (A.den_pos a j (A.end_pos hj))
  unfold bound magnitude
  positivity

theorem bound_le (hn : 0 < n) (a : I) :
    A.bound a ≤ (2*(2*n))^(10*(2*n)) := by
  let R := 2*(2*n)
  have hr : 4 ≤ R := by dsimp [R];omega
  have hr1 : 1 ≤ R := by omega
  have hd (j : J) : 2*A.den a j ≤ R^3 := by
    have hb : gridSize (A.m a) j ≤ R := (size_le (A.total a) j).1
    calc
      _ = 4*gridSize (A.m a) j ^ 2 := by unfold den; ring
      _ ≤ R * R^2 := by gcongr
      _ = R^3 := by ring
  have hsum : (∑ j, (A.slots a j).card) ≤ 2*n := by
    have hm := A.total a
    refine le_trans ?_ hm.le
    unfold mass
    refine sum_le_sum fun j _ => (A.slots_le a j).trans ?_
    simpa only [col,le_refl,ite_true] using
      single_le_sum (f := fun i => if j ≤ i then A.m a i else 0) (fun i _ => Nat.zero_le _) (mem_univ j)
  have hu : A.unsigned a ≤ R^(3*(2*n)) := by
    calc
      _ ≤ ∏ j, (R^3)^(A.slots a j).card := prod_le_prod fun j _ =>
        Nat.pow_le_pow_left (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)) (hd j)) _
      _ = (R^3)^(∑ j, (A.slots a j).card) := (Finset.prod_pow_eq_pow_sum ..)
      _ ≤ (R^3)^(2*n) := Nat.pow_le_pow_right (by positivity) hsum
      _ = _ := (pow_mul ..).symm
  have hs : (∏ j ∈ A.ends a, 2*A.den a j) ≤ R^(3*(2*n)) := by
    have hh : (A.ends a).card ≤ 2*n := by simpa using card_le_univ (A.ends a)
    calc
      _ ≤ ∏ _j ∈ A.ends a, R^3 := prod_le_prod (fun j _ => hd j)
      _ = (R^3)^(A.ends a).card := prod_const _
      _ ≤ (R^3)^(2*n) := Nat.pow_le_pow_right (by positivity) hh
      _ = _ := (pow_mul ..).symm
  have hg : 2*4^n ≤ R^(2*n) := by
    calc
      _ ≤ R * R^n := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hr _)
      _ = R^(n+1) := (pow_succ' ..).symm
      _ ≤ R^(2*n) := Nat.pow_le_pow_right hr1 (by omega)
  calc
    A.bound a ≤ R^(2*n) * (R^(3*(2*n)) * R^(3*(2*n))) :=
      Nat.mul_le_mul hg (Nat.mul_le_mul hu hs)
    _ = R^(7*(2*n)) := by rw [← pow_add,← pow_add];congr 1;omega
    _ ≤ R^(10*(2*n)) := Nat.pow_le_pow_right hr1 (by omega)
end Readings

theorem order_leading (h : ∀ᶠ n in atTop, Nonempty (Readings n)) :
    OrderLeadingBound := by
  refine ⟨2*(10:ℕ),?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨A⟩ := hn
  exact log_le A.small A.base A.bound A.bound_pos A.diagonal_test 10 (A.bound_le hn') hn'

end XXZ.Step61.Fixed.Anchor

namespace XXZ.Arithmetic
open Step61.Fixed
open MeasureTheory

theorem jointLaw_away_of_anchor (hr : RadiusBound) (hs : ExteriorSupport)
    (h : ∀ᶠ n in atTop, Nonempty (Anchor.Readings n)) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ k in atTop,
      c ≤ (jointLaw k : Measure ℂ).real {z | ε < |z.im|} :=
  jointLaw_away_global hr hs (Anchor.order_leading h)

end XXZ.Arithmetic

