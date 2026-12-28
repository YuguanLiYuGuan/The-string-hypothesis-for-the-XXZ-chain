import XXZ.PhaseFourGAngleWeakCross
import XXZ.PhaseFourSiteJacLayout
import XXZ.PhaseFourFluxLayout

/-! Step 70, step70_det.md §§4,5. With the same numbering used for
the Jacobian, the right-shifted site of the preceding member (true)
is paired with the left-shifted site of the current member (false).
Enumeration only changes the order of the finite sums. -/
noncomputable section
open Real Polynomial Set
open scoped Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray Assignment
open Volume Volume.Window Step68.Shift

variable {α a l : ℝ} {n q b p t k : ℕ} {w : Window n q b p t}
  {R : ℕ → DetRow} {Z : ℕ → Finset ℝ} {I : Type} {d : I → ℕ}

def arrangedChain (A : w.Arrangement d) : w.Chain where
  rank i := (A.member.symm i).2.val
  head i := A.member (front A.positive (A.member.symm i).1)
  zero i hi := by
    have he : A.member (front A.positive (A.member.symm i).1) = i :=
      (congrArg A.member (mark_ext (x:=front A.positive (A.member.symm i).1) (y:=A.member.symm i) rfl hi.symm)).trans (A.member.apply_symm_apply i)
    obtain ⟨j,_,hj⟩ := A.first (A.member.symm i).1
    rw [he] at hj
    exact ⟨he,j,hj⟩
  link i hi := by
    let g : Edge d := ⟨A.member.symm i,hi⟩
    refine ⟨A.member (prev g),A.edge g,?_,?_,A.left g,?_⟩
    · rw [Equiv.symm_apply_apply]
      change (A.member.symm i).2.val-1+1 = _
      exact Nat.sub_add_cancel hi
    · rw [Equiv.symm_apply_apply]
      rfl
    have he := A.right g
    rw [show A.member g.val = i from A.member.apply_symm_apply i] at he
    exact he

abbrev Arranged (w : Window n q b p t) (R : ℕ → DetRow) (k : ℕ) (Z : ℕ → Finset ℝ) :=
  w.Arrangement (stringSize R (k:=k) (Z:=Z))

def arrangedLayout (A : Arranged w R k Z) : Slice.Layout (arrangedChain A) k R Z where
  row i := (A.member.symm i).1.1.val
  x i := (A.member.symm i).1.2.val
  headRow i := by
    dsimp only [arrangedChain]
    rw [Equiv.symm_apply_apply]
    rfl
  headReal i := by
    dsimp only [arrangedChain]
    rw [Equiv.symm_apply_apply]
    rfl
  sum f := (Equiv.sum_comp A.member.symm
    (fun i : Member R k Z => f i.1.1 i.2.val i.1.2.val)).trans (members_sum R k Z f)

structure Actual (s : Step65.Physical.Data n a) (u : Word n)
    (A : Arranged w R k Z) (z : Member R k Z → ℂ) : Prop where
  coordinate : ∀ i, w.v (A.member i) = z i / 2
  angle : w.η = atAngle a
  transfer : w.T = Step37.FcWronskian.T n (s.w u)
  factor : Q n (s.w u) = w.Q₀ * block w.v
  roots : (Q n (s.w u)).roots = markedRoots w.v + Finset.univ.val.map w.r
  injective : Function.Injective w.root
  positive : ∀ i, 0 < (w.v i).re
  equations : w.Equations

theorem arrange (s : Step65.Physical.Data n a) (u : Word n)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hd : ∀ i : StringIndex k Z, 0 < stringSize R i)
    (z : Member R k Z → ℂ)
    (h : Lifted n R k Z a (Q n (s.w u)) z) (hs : Separated n R k Z a l) :
    ∃ (q b p t : ℕ) (w : Window n q b p t) (A : Arranged w R k Z), Actual s u A z := by
  let m := Fintype.equivFin (Member R k Z)
  let e := Fintype.equivFin (Edge (stringSize R (k:=k) (Z:=Z)))
  let v := fun i => z (m.symm i) / 2
  have hm : Function.Injective (Step68.Shift.base ∘ v) :=
    (h.injective hs).comp m.symm.injective
  obtain ⟨hm',hd'⟩ := Q_leading n (s.w u)
  obtain ⟨b,r,hb,hq,hr⟩ := split_roots (v:=v) hm' hd' (fun i => (h (m.symm i)).1) hm
  obtain ⟨t,w,A,hv,hη,hr',hT,hm'',_⟩ :=
    assemble hd m e v hb (atAngle a) r (Step37.FcWronskian.T n (s.w u))
  have hp : ∀ i, 0 < (w.v i).re := by
    intro i
    rw [hv]
    simp only [v,Complex.div_ofNat_re]
    exact half_pos (h.pos hs _)
  have hQ : Q n (s.w u) = w.Q₀ * block w.v := by rw [Window.Q₀,hr',hv]; exact hq
  refine ⟨_,b,_,t,w,A,?_,hη,hT,hQ,?_,?_,hp,?_⟩
  · intro i
    rw [hm'',hv]
    simp [v]
  · rw [hv,hr']
    exact hr
  · rw [Window.root,hv]
    exact hm
  refine Window.equations_of_site (by rw [hη]; exact Step65.Ray.pure a)
    (by rw [hη]; exact (pivots n ha hi).sinh_ne) hp hQ hT.symm ?_
  rw [hη]
  exact Step65.Det.EvalAt.homogeneous (s.coordinates u)
    ((Step65.Det.real_frame s.frame (parameter a).symm).2 u).ne

variable {s : Step65.Physical.Data n a} {u : Word n}
  {A : Arranged w R k Z} {z : Member R k Z → ℂ}

theorem Actual.member (h : Actual s u A z) (i : Fin q) :
    2*w.v i = z (A.member.symm i) := by
  have he := h.coordinate (A.member.symm i)
  rw [Equiv.apply_symm_apply] at he
  rw [he,mul_div_cancel₀ _ two_ne_zero]

theorem Actual.approx (h : Actual s u A z) (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (i : Fin q) :
    dist (2*w.v i) (((arrangedLayout A).x i:ℂ) +
      ((R ((arrangedLayout A).row i)).member a ((arrangedChain A).rank i):ℂ)*Complex.I) ≤
        assignmentError n := by
  rw [h.member]
  exact (hz (A.member.symm i)).2

theorem ideal_next (a : ℝ) (g : Edge (stringSize R (k:=k) (Z:=Z))) :
    ideal a (prev g) + 2*atAngle a = ideal a g.val := by
  have he : ((prev g).2.val:ℂ)+1 = g.val.2.val := by
    exact_mod_cast (Nat.sub_add_cancel g.property : g.val.2.val-1+1 = g.val.2.val)
  unfold ideal DetRow.member atAngle
  push_cast
  rw [←he]
  change (g.val.1.2.val:ℂ)+
    (((R g.val.1.1).phase:ℂ) +
      (2*((prev g).2.val:ℂ)+1-(R g.val.1.1).len)*(π*a))*Complex.I +
      2*((π*a)*Complex.I) = _
  ring

theorem Actual.gap (h : Actual s u A z) (hz : Lifted n R k Z a (Q n (s.w u)) z) (i : Fin p) :
    ‖w.γ i‖ ≤ 2 * assignmentError n := by
  obtain ⟨g,rfl⟩ := A.edge.surjective i
  have he : w.γ (A.edge g) =
      (z (prev g)-ideal a (prev g)) - (z g.val - ideal a g.val) := by
    rw [A.gap,h.coordinate,h.coordinate,h.angle,←ideal_next a g]
    ring
  rw [he,two_mul]
  have hm := (hz (prev g)).2
  have hn := (hz g.val).2
  rw [dist_eq_norm] at hm hn
  exact (norm_sub_le _ _).trans (add_le_add hm hn)

end XXZ.Step70.Angles.Potential
end

/-! The unselected roots of the finite window agree, including
multiplicity, with the roots left after subtracting the selected
members. This transfers the isolation estimate to every tail root. -/
noncomputable section
open Real Set Metric Polynomial
open scoped Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray Assignment Harmonic
open Volume Volume.Window

variable {a l M : ℝ} {n q b p t k : ℕ} {w : Window n q b p t}
  {R : ℕ → DetRow} {Z : ℕ → Finset ℝ}
  {s : Step65.Physical.Data n a} {u : Word n}
  {A : Arranged w R k Z} {z : Member R k Z → ℂ}

theorem Actual.marked (h : Actual s u A z) : markedRoots w.v = listed z := by
  rw [markedRoots,←Multiset.map_univ_val_equiv A.member,Multiset.map_map]
  have he : Step68.Shift.base ∘ w.v ∘ A.member = Phase.X ∘ z := by
    funext i
    simp only [Function.comp_apply,h.coordinate]
    rfl
  exact congrArg (fun f : Member R k Z → ℂ => Finset.univ.val.map f) he

theorem Actual.tail (h : Actual s u A z) :
    residual (Q n (s.w u)) z = Finset.univ.val.map w.r := by
  rw [residual,h.roots,h.marked,add_comm,Multiset.add_sub_cancel_right]

theorem Actual.away (h : Actual s u A z) (hi : Isolated n R k Z (Q n (s.w u)) z)
    (i : StringIndex k Z) (j : Fin b) : 1/(n:ℝ)^2 < |i.2.val-abscissa (w.r j)| := by
  refine hi i _ ?_
  rw [h.tail]
  exact Multiset.mem_map.mpr ⟨j,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩

theorem Actual.endpoint (h : Actual s u A z) (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (i : Fin q) :
    0 < (arrangedLayout A).x i ∧ (arrangedLayout A).x i/4 ≤ (w.v i).re ∧
      (w.v i).re ≤ (arrangedLayout A).x i := by
  let j := A.member.symm i
  have he : w.v i = z j / 2 := by
    have h₁ := h.coordinate (A.member.symm i)
    rwa [Equiv.apply_symm_apply] at h₁
  change 0 < j.1.2.val ∧ j.1.2.val/4 ≤ (w.v i).re ∧ (w.v i).re ≤ j.1.2.val
  rw [he,Complex.div_ofNat_re]
  have hv := hz.re j
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  have hp : 0 < assignmentError n := exp_pos _
  constructor
  · linarith [hs.small,hs.lower j.1]
  constructor <;> linarith [hs.small,hs.lower j.1]

theorem Actual.pairs (_h : Actual s u A z) (g : Fin p) :
    ∃ i j, i ≠ j ∧ w.γ g = 2*(w.v i+w.η-w.v j) := by
  obtain ⟨r,rfl⟩ := A.edge.surjective g
  exact ⟨_,_,fun he => prev_ne r (A.member.injective he),A.gap r⟩

theorem Actual.pair_real (_h : Actual s u A z) (g : Fin p) :
    (arrangedLayout A).x (w.enum (w.pairs (.inl (.inl g)))).1 =
    (arrangedLayout A).x (w.enum (w.pairs (.inl (.inr g)))).1 := by
  obtain ⟨r,rfl⟩ := A.edge.surjective g
  rw [A.left,A.right]
  dsimp only [arrangedLayout]
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem ideal_coordinate (a : ℝ) (i : Member R k Z) :
    ideal a i/2 = Window.ideal (atAngle a) i.1.2.val
      ((R i.1.1).phase*Complex.I) (stringSize R i.1) i.2 := by
  unfold ideal Window.ideal atAngle DetRow.member stringSize
  push_cast
  ring

end XXZ.Step70.Angles.Potential
end
