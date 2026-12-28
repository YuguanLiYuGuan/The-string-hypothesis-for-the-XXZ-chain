import XXZ.PhaseFourSiteJacOrdering

/-! Canonical placement of neighbouring rows and the two endpoints
in a selected window. A gap is numbered by its later member. The
case d i=1 has no gap, and its two endpoints give the two rows. -/
noncomputable section
open Complex Polynomial Matrix
namespace XXZ.Step70.Volume.Window
variable {I : Type} {d : I → ℕ} {q p a n b : ℕ}

def later (hd : ∀ i, 0<d i) : (Edge d ⊕ I) ≃ Mark d where
  toFun := Sum.elim Subtype.val (front hd)
  invFun := fun x => if hx : 0<x.2.val then .inl ⟨x,hx⟩ else .inr x.1
  left_inv := by
    rintro (g|i)
    · simp [g.property]
    simp [front]
  right_inv := by
    intro x
    dsimp only
    split
    · rfl
    next h => exact mark_ext rfl (Nat.eq_zero_of_not_pos h).symm

def earlier [Fintype I] (hd : ∀ i, 0<d i) : (Edge d ⊕ I) ≃ Mark d :=
  Equiv.ofBijective (Sum.elim prev (back hd)) (by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨?_,Fintype.card_congr (later hd)⟩
    rintro ⟨i,j⟩
    by_cases h : j.val+1<d i
    · exact ⟨.inl ⟨⟨i,⟨j.val+1,h⟩⟩,Nat.zero_lt_succ _⟩,rfl⟩
    exact ⟨.inr i,mark_ext rfl (show d i-1=j.val by omega)⟩)

def pairPlacement (hd : ∀ i, 0<d i) (edge : Edge d ≃ Fin p) (ends : I ⊕ I ≃ Fin a) :
    ((Fin p ⊕ Fin p) ⊕ Fin a) ≃ Label d :=
  ((Equiv.sumCongr (Equiv.sumCongr edge.symm edge.symm) ends.symm).trans
    (Equiv.sumSumSumComm _ _ _ _)).trans (Equiv.sumCongr (Equiv.refl _) (later hd))

theorem place_left (hd : ∀ i, 0<d i) (edge : Edge d ≃ Fin p) (ends : I ⊕ I ≃ Fin a)
    (g : Edge d) : pairPlacement hd edge ends (.inl (.inl (edge g)))=.inl (.inl g) := by
  change Sum.inl (Sum.inl (edge.symm (edge g))) = _
  rw [Equiv.symm_apply_apply]

theorem place_right (hd : ∀ i, 0<d i) (edge : Edge d ≃ Fin p) (ends : I ⊕ I ≃ Fin a)
    (g : Edge d) : pairPlacement hd edge ends (.inl (.inr (edge g)))=.inr g.val := by
  change Sum.inr (edge.symm (edge g)).val = _
  rw [Equiv.symm_apply_apply]

theorem place_back (hd : ∀ i, 0<d i) (edge : Edge d ≃ Fin p) (ends : I ⊕ I ≃ Fin a)
    (i : I) : pairPlacement hd edge ends (.inr (ends (.inl i)))=.inl (.inr i) := by
  unfold pairPlacement
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.sumCongr_apply _ ends.symm,Sum.map_inr,Equiv.symm_apply_apply]
  rfl

theorem place_front (hd : ∀ i, 0<d i) (edge : Edge d ≃ Fin p) (ends : I ⊕ I ≃ Fin a)
    (i : I) : pairPlacement hd edge ends (.inr (ends (.inr i)))=.inr (front hd i) := by
  unfold pairPlacement
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.sumCongr_apply _ ends.symm,Sum.map_inr,Equiv.symm_apply_apply]
  rfl

def both (q : ℕ) : (Fin q ⊕ Fin q) ≃ Fin q × Bool where
  toFun := Sum.elim (fun i => (i,true)) (fun i => (i,false))
  invFun := fun z => if z.2 then .inl z.1 else .inr z.1
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨i,e⟩; cases e <;> rfl

variable [Fintype I]

def rowOrder (hd : ∀ i, 0<d i) (member : Mark d ≃ Fin q) (e : Fin (2*q) ≃ Fin q × Bool) :=
  ((Equiv.sumCongr ((earlier hd).trans member) member).trans (both q)).trans e.symm

theorem assemble_enum
    (hd : ∀ i, 0<d i) (member : Mark d ≃ Fin q) (edge : Edge d ≃ Fin p)
    (v : Fin q → ℂ) (count : n=q+b) (η : ℂ) (r : Fin b → ℂ) (T : ℂ[X])
    (enum : Fin (2*q) ≃ Fin q × Bool) (ends : I ⊕ I ≃ Fin a) :
    ∃ (w : Window n q b p a) (A : w.Arrangement d),
      w.v=v ∧ w.η=η ∧ w.r=r ∧ w.T=T ∧ A.member=member ∧ A.edge=edge ∧ w.enum=enum := by
  let R := rowOrder hd member enum
  let P := (pairPlacement hd edge ends).trans R
  let G := fun g : Edge d => 2*(v (member (prev g))+η-v (member g.val))
  let w : Window n q b p a := ⟨count,η,v,r,T,G ∘ edge.symm,P,enum⟩
  have he (x : Label d) :
      enum (R x) = (both q) (Equiv.sumCongr ((earlier hd).trans member) member x) :=
    enum.apply_symm_apply _
  have hl (g : Edge d) : R (.inl (.inl g))=P (.inl (.inl (edge g))) :=
    congrArg R (place_left hd edge ends g).symm
  have hr (g : Edge d) : R (.inr g.val)=P (.inl (.inr (edge g))) :=
    congrArg R (place_right hd edge ends g).symm
  refine ⟨w,⟨hd,member,edge,R,hl,hr,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro i
    have hx : R (.inr (front hd i))=P (.inr (ends (.inr i))) :=
      congrArg R (place_front hd edge ends i).symm
    exact ⟨ends (.inr i),hx,(congrArg enum hx.symm).trans (he _)⟩
  · intro i
    have hx : R (.inl (.inr i))=P (.inr (ends (.inl i))) :=
      congrArg R (place_back hd edge ends i).symm
    exact ⟨ends (.inl i),hx,(congrArg enum hx.symm).trans (he _)⟩
  · intro g
    exact (congrArg enum (hl g).symm).trans (he _)
  · intro g
    exact (congrArg enum (hr g).symm).trans (he _)
  intro g
  exact congrArg G (edge.symm_apply_apply g)

theorem assemble (hd : ∀ i, 0<d i) (member : Mark d ≃ Fin q) (edge : Edge d ≃ Fin p)
    (v : Fin q → ℂ) (count : n=q+b) (η : ℂ) (r : Fin b → ℂ) (T : ℂ[X]) :
    ∃ (a : ℕ) (w : Window n q b p a) (A : w.Arrangement d),
      w.v=v ∧ w.η=η ∧ w.r=r ∧ w.T=T ∧ A.member=member ∧ A.edge=edge := by
  obtain ⟨w,A,hv,hη,hr,hT,hm,he,_⟩ := assemble_enum hd member edge v count η r T
    ((uj q).trans (both q)) (Fintype.equivFin (I ⊕ I))
  exact ⟨_,w,A,hv,hη,hr,hT,hm,he⟩

end XXZ.Step70.Volume.Window
end

/-! The ideal string centres in (7) of step 68. The phase φ is
already multiplied by the imaginary unit. The empty sum is allowed. -/
noncomputable section
open Complex Finset
namespace XXZ.Step70.Volume.Window
open Step68.Shift

def ideal (η t φ : ℂ) (d : ℕ) (x : Fin d) :=
  (t+φ+(2*(x.val:ℂ)+1-d)*η)/2

def double (η t u φ ψ : ℂ) (d e : ℕ) :=
  ∑ x : Fin d, ∑ y : Fin e,
    ((sinh (2*ideal η u ψ e y)/2)/(z η (ideal η t φ d x) true - base (ideal η u ψ e y))-
      (sinh (2*ideal η u ψ e y)/2)/(z η (ideal η t φ d x) false - base (ideal η u ψ e y)))

theorem ideal_succ (η t φ : ℂ) {d : ℕ} (x y : Fin d) (h : x.val+1=y.val) :
    ideal η t φ d x+η=ideal η t φ d y := by
  unfold ideal
  rw [←h,Nat.cast_add,Nat.cast_one]
  ring

theorem ideal_re {η t φ : ℂ} (hη : η.re=0) (hφ : φ.re=0) {d : ℕ} (x : Fin d) :
    (ideal η t φ d x).re=t.re/2 := by
  simp [ideal,hη,hφ]

end XXZ.Step70.Volume.Window
end

/-! Diagonal phase derivative. Motion of both members in the
same string cancels their difference factor before estimation. -/
noncomputable section
open Complex Finset
namespace XXZ.Step70.Volume.Window
open Step68.Shift
variable {n q b p a : ℕ} {w : Window n q b p a}

def halfCoth (u : ℂ) := cosh u/(2*sinh u)

def leftArg (w : Window n q b p a) (i : Fin q) (e : Bool) :=
  w.v i + if e then w.η/2 else -(w.η/2)
def fullArg (w : Window n q b p a) (i : Fin q) (e : Bool) :=
  w.v i + if e then w.η else -w.η
def ySpeed (w : Window n q b p a) (i : Fin q) (e : Bool) := sinh (2*w.leftArg i e)/2
def zSpeed (w : Window n q b p a) (i : Fin q) (e : Bool) := sinh (2*w.fullArg i e)/2

def pairLog (w : Window n q b p a) (α : Fin q → ℂ) (i : Fin q) (e : Bool) (j : Fin q) :=
  (w.zSpeed i e*α i-w.speed j*α j)/(z w.η (w.v i) e-w.root j)

def fixedLog (w : Window n q b p a) (N : ℕ) (α : Fin q → ℂ) (i : Fin q) (e : Bool) :=
  (2*N : ℂ) * (w.ySpeed i e*α i/y w.η (w.v i) e)
    - w.ySpeed i e*α i/(1+y w.η (w.v i) e)
    - ∑ j, w.zSpeed i e*α i/(z w.η (w.v i) e-w.r j)

def rowLog (w : Window n q b p a) (N : ℕ) (α : Fin q → ℂ) (i : Fin q) (e : Bool) :=
  w.fixedLog N α i e - ∑ j ∈ univ.erase i, w.pairLog α i e j


namespace Arrangement
variable {I : Type} [DecidableEq I] {d : I → ℕ} (A : w.Arrangement d)

def slopeRow (N : ℕ) (x : Mark d) (e : Bool) :=
  let k := A.member x
  w.fixedLog N (fun _ => 1) k e - ∑ j ∈ univ.erase k,
    if (A.member.symm j).1=x.1 then 2*halfCoth (w.fullArg k e+w.v j)
    else w.zSpeed k e/(z w.η (w.v k) e-w.root j)

def slope (N : ℕ) (i : I) :=
  ∑ x : Fin (d i), (A.slopeRow N ⟨i,x⟩ true-A.slopeRow N ⟨i,x⟩ false)

end Arrangement
end XXZ.Step70.Volume.Window
end

