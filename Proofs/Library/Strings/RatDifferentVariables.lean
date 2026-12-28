import StringsIX.RatDifferentMixed

/-! Existence of the coefficient algebra for any finite family of
variables whose individual squares vanish. Variables are adjoined one
at a time. Coefficients of distinct mixed products are independent. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Taylor.Mixed
attribute [local instance] ring
open TrivSqZeroExt
variable {n : ℕ} {A : Finset (Fin n)} {p : Fin n} (D : Mixed A)

theorem next_unit (x : TrivSqZeroExt D.R D.R) (h : D.nextRead p x ∅ ≠ 0) : IsUnit x := by
  apply isUnit_iff_isUnit_fst.mpr
  apply D.unit
  simpa [nextRead,combine] using h

theorem next_onto (P : Coeff n) :
    ∃ x, ∀ S, S ⊆ insert p A → D.nextRead p x S = P S := by
  obtain ⟨u,hu⟩ := D.onto P
  obtain ⟨v,hv⟩ := D.onto (fun S => P (insert p S))
  refine ⟨(u,v),?_⟩
  intro S hs
  change combine p (D.read u) (D.read v) S = _
  by_cases h : p ∈ S
  · rw [combine,ite_eq_left h,hv _ (subset_insert_iff.mp hs),insert_erase h]
  rw [combine_absent _ _ h,hu _ ((subset_insert_iff_of_notMem h).mp hs)]

theorem next_separate (hp : p ∉ A) (x y : TrivSqZeroExt D.R D.R)
    (h : ∀ S, S ⊆ insert p A → D.nextRead p x S = D.nextRead p y S) : x = y := by
  apply TrivSqZeroExt.ext
  · apply D.separate
    intro S hs
    have hn : p ∉ S := fun he => hp (hs he)
    have hh := h S (hs.trans (subset_insert _ _))
    simpa [nextRead,combine,hn] using hh
  apply D.separate
  intro S hs
  have hn : p ∉ S := fun he => hp (hs he)
  have hh := h (insert p S) (insert_subset_insert p hs)
  simpa [nextRead,combine,erase_insert hn] using hh

def adjoin (hp : p ∉ A) : Mixed (insert p A) where
  R := TrivSqZeroExt D.R D.R
  read := D.nextRead p
  mul := fun x y _ hs => D.next_mul hp x y hs
  unit := D.next_unit
  onto := D.next_onto
  separate := D.next_separate hp

theorem existence (A : Finset (Fin n)) : Nonempty (Mixed A) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨empty n⟩
  | @insert p S hp ih =>
    obtain ⟨E⟩ := ih
    exact ⟨E.adjoin hp⟩

def full (n : ℕ) : Mixed (univ : Finset (Fin n)) := Classical.choice (existence _)

variable (E : Mixed (univ : Finset (Fin n)))

theorem read_bijective : Function.Bijective E.read := by
  constructor
  · intro x y he
    exact E.separate x y (fun S _ => congrFun he S)
  intro P
  obtain ⟨x,hx⟩ := E.onto P
  exact ⟨x,funext fun S => hx S (subset_univ S)⟩

def pack (P : Coeff n) : E.R := (E.read_bijective.surjective P).choose

theorem read_pack (P : Coeff n) : E.read (E.pack P) = P :=
  (E.read_bijective.surjective P).choose_spec

end Taylor.Mixed

#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.Mixed.next_unit
#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.Mixed.adjoin
#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.Mixed.existence
#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.Mixed.read_bijective
#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.Mixed.read_pack
end XXZ.AnnalsGibbs.Distinct
end
