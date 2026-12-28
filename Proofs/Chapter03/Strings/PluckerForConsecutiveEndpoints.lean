import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Int.Init
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The three-term relation at consecutive endpoints implies all
four-index Plücker relations. Work in a commutative ring, including
the algebra in which the thermal shifts square to zero. Only the
finitely many adjacent entries between j and l need to be units. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000

variable {R : Type} [CommRing R] {F : ℤ → ℤ → R} {i j k l : ℤ}

structure ThreeTerm (F : ℤ → ℤ → R) : Prop where
  diagonal : ∀ i, F i i = 0
  step : ∀ i k, i ≤ k →
    F i (k+1) * F k (k+1+1) =
      F i (k+1+1) * F k (k+1) + F i k * F (k+1) (k+1+1)

def relation (F : ℤ → ℤ → R) (i j k l : ℤ) :=
  F i k * F j l = F i l * F j k + F k l * F i j

namespace ThreeTerm
variable (h : ThreeTerm F)
include h

theorem adjacent (hij : i ≤ j) (hjk : j ≤ k)
    (hu : ∀ p, j ≤ p → p < k → IsUnit (F p (p+1))) :
    relation F i j k (k+1) := by
  induction k,hjk using Int.leInduction with
  | base => rw [relation,h.diagonal];ring
  | succ k hk ih =>
    have hp := ih (fun p hp hpk => hu p hp (by omega))
    unfold relation at hp ⊢
    apply (hu k hk (by omega)).mul_left_cancel
    linear_combination F j (k+1) * h.step i k (by omega) -
      F i (k+1) * h.step j k hk + F (k+1) (k+1+1) * hp

theorem consecutive (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (hu : ∀ p, j ≤ p → p < l → IsUnit (F p (p+1))) :
    relation F i j k l ∧ relation F i j k (l+1) := by
  induction l,hkl using Int.leInduction with
  | base =>
    refine ⟨?_,h.adjacent hij hjk hu⟩
    rw [relation,h.diagonal];ring
  | succ l hl ih =>
    obtain ⟨hp,hq⟩ := ih (fun p hp hpl => hu p hp (by omega))
    refine ⟨hq,?_⟩
    unfold relation at hp hq ⊢
    apply (hu l (by omega) (by omega)).mul_left_cancel
    linear_combination F l (l+1+1) * hq - F (l+1) (l+1+1) * hp -
      F i k * h.step j l (by omega) + F j k * h.step i l (by omega) + F i j * h.step k l hl

theorem plucker (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (hu : ∀ p, j ≤ p → p < l → IsUnit (F p (p+1))) :
    F i k * F j l = F i l * F j k + F k l * F i j :=
  (h.consecutive hij hjk hkl hu).1

end ThreeTerm

#print axioms XXZ.AnnalsGibbs.Distinct.ThreeTerm.adjacent
#print axioms XXZ.AnnalsGibbs.Distinct.ThreeTerm.consecutive
#print axioms XXZ.AnnalsGibbs.Distinct.ThreeTerm.plucker
end XXZ.AnnalsGibbs.Distinct
end
