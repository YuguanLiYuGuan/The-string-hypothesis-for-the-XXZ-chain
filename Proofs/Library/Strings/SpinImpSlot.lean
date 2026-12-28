import StringsIX.SpinImpWeight
import StringsIX.SpinImpSlice

/-! Restrict the action of a pair of L-operators to the corresponding
two spins. The other spins stay fixed, so it suffices to expand the
intermediate index of the distinguished spin in Fin (m+1). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights} {m : ℕ}
open Singlet

def atPair (x : Singlet.State n) (i : Fin n) : Pair := fun b => x (i,b)

theorem at_update (x : Singlet.State n) (i : Fin n) (b c : Bool) :
    atPair (Function.update x (i,b) c) i = Function.update (atPair x i) b c := by
  funext j
  by_cases h : j=b
  · subst j;simp [atPair]
  simp [atPair,Function.update_of_ne,h]

theorem at_other (x : Singlet.State n) (i j : Fin n) (h : j≠i) (b c : Bool) :
    atPair (Function.update x (i,b) c) j = atPair x j := by
  funext a
  simp [atPair,Function.update_of_ne,h]

def insertPair (i : Fin n) (v : List Bool) : List (Sites n) :=
  v.map fun b => (i,b)

/-- A fixed column in auxiliary space, with all pairs other than i fixed. -/
theorem localized (W : Q.Weights) (m : ℕ) (r : Sites n → ℂ)
    (w : Aux (Sites n)) (i : Fin n) (x : Singlet.State n) (u : Pair)
    (A : Fin (m+1) → ℂ)
    (h : ∀ (l : ℕ) (hl : l < m+1) (t : Singlet.State n),
      (∀ j, j≠i → atPair t j = atPair x j) →
      w l t = if atPair t i=u then A ⟨l,hl⟩ else 0)
    (v : List Bool) (j : ℕ) (hj : j < m+1) :
    ordered W.s m W.η r (insertPair i v) w j x =
      ∑ k : Fin (m+1), ordered W.s m W.η (fun b => r (i,b)) v
        (slot k.val (Pi.single u 1)) j (atPair x i) * A k := by
  induction v generalizing x j with
  | nil =>
    rw [Finset.sum_eq_single_of_mem (⟨j,hj⟩:Fin (m+1)) (mem_univ _)]
    · change w j x = _
      rw [h j hj x (fun _ _ => rfl)]
      simp [ordered,slot,Pi.single_apply,ite_mul]
    intro k _ hk
    have e : j ≠ k.val := fun he => hk (Fin.ext he.symm)
    simp [ordered,slot,e]
  | cons b v ih =>
    have he (c : Bool) (l : ℕ) (hl : l < m+1) :=
      ih (Function.update x (i,b) c) (fun p hp t ht =>
        h p hp t (fun k hk => (ht k hk).trans (at_other x i k hk b c))) l hl
    simp only [at_update] at he
    change localAction W.s m W.η (r (i,b)) (i,b)
      (ordered W.s m W.η r (insertPair i v) w) j x =
      ∑ k : Fin (m+1), localAction W.s m W.η (r (i,b)) b
        (ordered W.s m W.η (fun c => r (i,c)) v (slot k.val (Pi.single u 1)))
        j (atPair x i) * A k
    have ht : atPair x i b = x (i,b) := rfl
    simp only [localAction,ht]
    by_cases hb : x (i,b) = true
    · simp only [ite_eq_left hb,ih x h j hj]
      by_cases hlt : j < m
      · simp only [ite_eq_left hlt,he false (j+1) (by omega),add_mul,Finset.sum_add_distrib,
          Finset.mul_sum,mul_assoc]
      simp only [ite_eq_right hlt,add_zero,Finset.mul_sum,mul_assoc]
    simp only [ite_eq_right hb,ih x h j hj]
    by_cases hlt : 0<j
    · simp only [ite_eq_left hlt,he true (j-1) (by omega),add_mul,Finset.sum_add_distrib,
        Finset.mul_sum,mul_assoc]
    simp only [ite_eq_right hlt,add_zero,Finset.mul_sum,mul_assoc]

def outsideList (l : List (Fin n)) (x u : Singlet.State n) :=
  ∀ i, i ∉ l → atPair x i=atPair u i

theorem outside_nil (x u : Singlet.State n) : outsideList [] x u ↔ x=u := by
  constructor
  · intro h
    funext p
    exact congrFun (h p.1 (by simp)) p.2
  rintro rfl
  exact fun _ _ => rfl

theorem outside_cons (l : List (Fin n)) {i : Fin n} (hi : i ∉ l)
    (x u t : Singlet.State n) (ht : ∀ j, j≠i → atPair t j = atPair x j) :
    outsideList l t u ↔ atPair t i=atPair u i ∧ outsideList (i::l) x u := by
  constructor
  · intro h
    refine ⟨h i hi,fun j hj => ?_⟩
    rw [List.mem_cons,not_or] at hj
    exact (ht j hj.1).symm.trans (h j hj.2)
  rintro ⟨he,h⟩ j hj
  by_cases e : j=i
  · subst j;exact he
  exact (ht j e).trans (h j (by simp [e,hj]))

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.at_update
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.at_other
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.localized
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.outside_nil
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.outside_cons
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end

/-! Transfer matrix in the other direction. Factor a whole column into
successive matrix elements of the two-spin action. The auxiliary
index at each cut is summed over all m+1 possible values. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights} {m : ℕ}
open scoped Classical

def bare (W : Q.Weights) (m : ℕ) (r : Sites n → ℂ)
    (x u : Singlet.State n) (i : Fin n) : Square (Fin (m+1)) ℂ :=
  Matrix.of fun j k => ordered W.s m W.η (fun b => r (i,b)) [false,true]
    (slot k.val (Pi.single (atPair u i) 1)) j.val (atPair x i)

def parts (W : Q.Weights) (m : ℕ) (r : Sites n → ℂ)
    (x u : Singlet.State n) (l : List (Fin n)) := (l.map (bare W m r x u)).prod

theorem parts_other (W : Q.Weights) (m : ℕ) (r : Sites n → ℂ)
    (x u t : Singlet.State n) (l : List (Fin n))
    {i : Fin n} (hi : i ∉ l) (ht : ∀ j, j≠i → atPair t j=atPair x j) :
    parts W m r t u l = parts W m r x u l := by
  unfold parts
  congr 1
  refine List.map_congr_left fun j hj => ?_
  unfold bare
  rw [ht j (by rintro rfl; contradiction)]

theorem ordered_factor (W : Q.Weights) (m : ℕ) (r : Sites n → ℂ)
    (x u : Singlet.State n) (l : List (Fin n)) (hn : l.Nodup)
    (j k : Fin (m+1)) :
    ordered W.s m W.η r (l.product [false,true])
      (slot k.val (Pi.single u 1)) j.val x =
      if outsideList l x u then parts W m r x u l j k else 0 := by
  induction l generalizing x j with
  | nil =>
    by_cases hj : j=k <;> simp [ordered,List.product,parts,outside_nil,slot,
      Pi.single_apply,Fin.val_inj,hj]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    let w := ordered W.s m W.η r (l.product [false,true]) (slot k.val (Pi.single u 1))
    let A := fun p => if outsideList (i::l) x u then parts W m r x u l p k else 0
    have h (p : ℕ) (hp : p < m+1) (t : Singlet.State n)
        (ht : ∀ j, j≠i → atPair t j = atPair x j) :
        w p t = if atPair t i=atPair u i then A ⟨p,hp⟩ else 0 := by
      unfold w A
      rw [ih t hl ⟨p,hp⟩,parts_other W m r x u t l hi ht,outside_cons l hi x u t ht]
      by_cases e : atPair t i=atPair u i <;> simp [e]
    have e := localized W m r w i x (atPair u i) A h [false,true] j.val j.isLt
    change ordered W.s m W.η r (insertPair i [false,true]) w j.val x =
      if outsideList (i::l) x u then (bare W m r x u i * parts W m r x u l) j k else 0
    rw [e,Matrix.mul_apply]
    by_cases hc : outsideList (i::l) x u
    · simp only [A,ite_eq_left hc]
      rfl
    simp [A,hc]

def columnWeight (z : ℝ) (m : ℕ) (k : Fin (m+1)) := twist z m * exp z ^ k.val

theorem column_factor (W : Q.Weights) (z : ℝ) (m : ℕ) (r : Sites n → ℂ)
    (x u : Singlet.State n) :
    twist z m * action W.s m W.η (exp z) r (pairs n) (Pi.single u 1) x =
    weighted (columnWeight z m) (bare W m r x u) := by
  have h : outsideList (List.finRange n) x u := fun i hi => False.elim (hi (by simp))
  rw [action,←Fin.sum_univ_eq_sum_range,Finset.mul_sum,weighted,Matrix.trace]
  refine sum_congr rfl fun j _ => ?_
  rw [pairs,ordered_factor W m r x u _ (List.nodup_finRange n) j j,ite_eq_left h,
    Matrix.diag_apply,Matrix.diagonal_mul,columnWeight,mul_assoc]
  rfl

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.parts_other
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.ordered_factor
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.column_factor
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
