import ProofCut
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
noncomputable section
namespace XXZ.Annals55.Coordinate
open MvPolynomial RegularLimit Complex Filter Set
open scoped Topology
abbrev Space (U V R : Type) := ((U → ℂ) × (V → ℂ)) × (R → ℂ)
abbrev Idx (U V R : Type) := (U ⊕ V) ⊕ (U ⊕ (R ⊕ R))
variable {U V R : Type}
def extP (p : (U → ℂ) × (V → ℂ)) : U ⊕ V → ℂ :=
  Sum.elim (fun i => exp (p.1 i)) p.2
def coords (x : Space U V R) : Idx U V R → ℂ :=
  Sum.elim (extP x.1)
    (Sum.elim (fun i => exp (-x.1.1 i)) (Sum.elim (fun i => exp (x.2 i)) (fun i => exp (-x.2 i))))
def source (j : U ⊕ R) : Idx U V R :=
  Sum.elim (fun i => .inl (.inl i)) (fun i => .inr (.inr (.inl i))) j
def inverse (j : U ⊕ R) : Idx U V R :=
  Sum.elim (fun i => .inr (.inl i)) (fun i => .inr (.inr (.inr i))) j

theorem image_coords (y : Idx U V R → ℂ) :
    (∃ x, coords x = y) ↔ ∀ j : U ⊕ R, y (source j) * y (inverse j) = 1 := by
  constructor
  · rintro ⟨x,rfl⟩ (i|i) <;> simp [coords,source,inverse,extP,← Complex.exp_add]
  · intro h
    have h1 (j : U ⊕ R) := Complex.exp_log (left_ne_zero_of_mul ((h j).trans_ne one_ne_zero))
    have h2 (j : U ⊕ R) : exp (-log (y (source j))) = y (inverse j) := by
      rw [exp_neg,h1]
      exact inv_eq_of_mul_eq_one_right (h j)
    refine ⟨((fun i => log (y (.inl (.inl i))),fun i => y (.inl (.inr i))),
      fun i => log (y (.inr (.inr (.inl i))))),?_⟩
    funext j
    rcases j with ((i|i)|i|(i|i))
    · exact h1 (.inl i)
    · rfl
    · exact h2 (.inl i)
    · exact h1 (.inr i)
    · exact h2 (.inr i)

variable [Fintype U] [Fintype V] [Fintype R]
def InImage (P : Space U V R → Prop) (y : U ⊕ V → ℂ) :=
  ∃ x : Space U V R, extP x.1 = y ∧ P x

theorem Cut.projection {P : Space U V R → Prop} (h : Cut coords P) :
    ∃ A D : Finset (MvPolynomial (Idx U V R) ℂ), ∀ y, HasSolutions A D y ↔ InImage P y := by
  classical
  obtain ⟨A,D,he⟩ := h
  let eqs : U ⊕ R → MvPolynomial (Idx U V R) ℂ :=
    fun j => X (source j) * X (inverse j) - 1
  refine ⟨A ∪ Finset.univ.image eqs,D,fun y => ?_⟩
  constructor
  · rintro ⟨w,hw,ha,hd⟩
    have hi (j : U ⊕ R) : w (source j) * w (inverse j) = 1 := by
      have h0 := ha (eqs j) (Finset.mem_union_right _ (Finset.mem_image_of_mem eqs (Finset.mem_univ j)))
      simpa [eqs, sub_eq_zero] using h0
    obtain ⟨x,rfl⟩ := (image_coords w).mpr hi
    exact ⟨x,funext hw,(he x).mpr ⟨fun a ha' => ha a (Finset.mem_union_left _ ha'),hd⟩⟩
  · rintro ⟨x,rfl,hx⟩
    obtain ⟨ha,hd⟩ := (he x).mp hx
    refine ⟨coords x,fun _ => rfl,fun p hp => ?_,hd⟩
    rcases Finset.mem_union.mp hp with hp|hp
    · exact ha p hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    simpa [eqs,sub_eq_zero] using (image_coords (coords x)).mp ⟨x,rfl⟩ j

#print axioms image_coords
#print axioms Cut.projection
end XXZ.Annals55.Coordinate
end
