import XXZ.PhaseFourSpecialTransport

/-! Homogeneous transfer classes, including their sizes.  The
projection from the ordinary auxiliary labels forgets only (P,S). -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}
open Step33 Step34 UnitCount Step64.Angles Finset
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}


variable {y : Limit.Point n}

abbrev ClassIndex (m d : ℕ) (y : Limit.Point n) :=
  Σ k : Fin (n/m+1), Limit.Solutions (Glue.system n m d k.val) y

def project (a : Glue.Label m d 0 y) : ClassIndex m d y := ⟨a.1,a.2.1⟩

theorem project_iff (a b : Glue.Label m d 0 y) :
    project a = project b ↔ index a = index b := by
  rcases a with ⟨k,x,v⟩
  rcases b with ⟨l,z,w⟩
  constructor
  · intro h
    exact congrArg (fun c : ClassIndex m d y => (c.1.val,c.2.val)) h
  intro h
  have he : k=l := Fin.ext (Prod.mk.inj h).1
  subst l
  have hz : x=z := Subtype.ext (Prod.mk.inj h).2
  subst z
  rfl

abbrev Piece (a : ClassIndex m d y) :=
  localFibre a.1.val 0 (Limit.segment n a.1.val 0 a.2.val)

def pieceEquiv (a : ClassIndex m d y) :
    {b : Glue.Label m d 0 y // project b = a} ≃ Piece a := by
  let e : Glue.Label m d 0 y ≃ Σ a : ClassIndex m d y, Piece a :=
    { toFun := fun j => ⟨project j,j.2.2⟩
      invFun := fun i => ⟨i.1.1,i.1.2,i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : {b : (Σ a : ClassIndex m d y, Piece a) // b.1=a} ≃ Piece a :=
    { toFun := fun b => b.property ▸ b.val.2
      invFun := fun i => ⟨⟨a,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨b,i⟩,hb⟩; change b=a at hb; subst b; rfl
      right_inv := fun _ => rfl }
  exact (e.subtypeEquiv (p:=fun b => project b = a) (q:=fun b => b.1 = a)
    (fun _ => Iff.rfl)).trans h

theorem sizes (hy : Counts m d y) (a : ClassIndex m d y) :
    Nat.card {b : Glue.Label m d 0 y // project b = a} = (2*a.1.val).choose a.1.val := by
  have h := (((hy.regular a.1.val (Nat.le_of_lt_succ a.1.isLt)).2 a.2).2 0)
  let _ := localFintype h
  rw [Nat.card_congr (pieceEquiv a),Nat.card_eq_fintype_card]
  exact local_card h

theorem classes (hy : Counts m d y) :
    Nat.card (ClassIndex m d y) = ∑ k ∈ range (n/m+1), t m d y k := by
  classical
  let _ : ∀ k : Fin (n/m+1), Fintype (Limit.Solutions (Glue.system n m d k.val) y) :=
    fun k => by
      have := (hy.regular k.val (Nat.le_of_lt_succ k.isLt)).1
      exact Fintype.ofFinite _
  unfold ClassIndex
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => Nat.card_eq_fintype_card.symm

theorem projects (hy : Counts m d y) : Function.Surjective (project (y:=y) (m:=m) (d:=d)) := by
  intro a
  have h : 0 < Nat.card {b : Glue.Label m d 0 y // project b = a} := by
    rw [sizes hy]; exact Nat.choose_pos (by omega)
  obtain ⟨j,hj⟩ := Classical.choice (Nat.card_pos_iff.mp h).1
  exact ⟨j,hj⟩

end XXZ.Step61.Specialize

