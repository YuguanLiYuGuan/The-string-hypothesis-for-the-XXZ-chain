import ProofCoordinate
import ProofPhysicalChart

/-! A finite simultaneous list of polynomial equalities and inequations,
with the projective coordinates of the roots still retained. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open MvPolynomial RegularLimit
variable {X σ ι : Type} {Z : X → σ → ℂ}

def Cut (Z : X → σ → ℂ) (P : X → Prop) : Prop :=
  ∃ F G : Finset (MvPolynomial σ ℂ), ∀ x,
    P x ↔ (∀ a ∈ F, eval (Z x) a = 0) ∧ (∀ b ∈ G, eval (Z x) b ≠ 0)

theorem Poly.zero {f : X → ℂ} (h : Poly Z f) : Cut Z (fun x => f x = 0) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨{p},∅,fun x => by simp [hp]⟩

theorem Poly.ne {f : X → ℂ} (h : Poly Z f) : Cut Z (fun x => f x ≠ 0) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨∅,{p},fun x => by simp [hp]⟩

theorem Poly.not_equal {f g : X → ℂ} (h : Poly Z f) (k : Poly Z g) :
    Cut Z (fun x => f x ≠ g x) := by
  simpa only [sub_ne_zero] using (h.sub k).ne

theorem Cut.iff {P Q : X → Prop} (h : Cut Z P) (he : ∀ x, P x ↔ Q x) : Cut Z Q :=
  (funext (fun x => propext (he x)) : P = Q) ▸ h

theorem Cut.and {P Q : X → Prop} (h : Cut Z P) (k : Cut Z Q) :
    Cut Z (fun x => P x ∧ Q x) := by
  classical
  obtain ⟨A,B,ha⟩ := h
  obtain ⟨C,D,hc⟩ := k
  refine ⟨A ∪ C,B ∪ D,fun x => ?_⟩
  simp only [ha,hc,Finset.mem_union,or_imp,forall_and]
  tauto

theorem Cut.all [Fintype ι] {P : X → ι → Prop} (h : ∀ i, Cut Z (fun x => P x i)) :
    Cut Z (fun x => ∀ i, P x i) := by
  classical
  choose F G e using h
  refine ⟨Finset.univ.biUnion F,Finset.univ.biUnion G,fun x => ?_⟩
  simp only [e, Finset.mem_biUnion, Finset.mem_univ, true_and, forall_and]
  constructor
  · exact fun ⟨a,b⟩ => ⟨fun p ⟨i,hi⟩ => a i p hi,fun p ⟨i,hi⟩ => b i p hi⟩
  · exact fun ⟨a,b⟩ => ⟨fun i p hi => a p ⟨i,hi⟩,fun i p hi => b p ⟨i,hi⟩⟩

theorem Cut.only_if {P : X → Prop} (C : Prop) (h : C → Cut Z P) :
    Cut Z (fun x => C → P x) := by
  by_cases hc : C
  · simpa only [hc,true_implies] using h hc
  · exact ⟨∅,∅,fun x => by simp [hc]⟩

#print axioms Cut.and
#print axioms Cut.all
#print axioms Cut.only_if
end XXZ.Annals55.Coordinate
end
