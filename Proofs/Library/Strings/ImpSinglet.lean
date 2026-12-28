import StringsIX.ImpThermal

/-! At zero shift a thermal pair has arguments 0 and −η.
The first gate flips the two spins and the second projects
onto the antisymmetric line. We keep the factor −s(η)^2.
This calculation is entrywise and also covers n = 0. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
namespace Singlet
variable {n : ℕ}
abbrev State (n : ℕ) := Sites n → Bool

def canonical (n : ℕ) : State n := fun i => i.2
def sign (b c : Bool) : ℂ := if b=c then 0 else if b then -1 else 1
def entry (i : Fin n) (x : State n) := sign (x (i,false)) (x (i,true))
def amplitude (x : State n) := ∏ i, entry i x
def modify (x : State n) (i : Fin n) (b c : Bool) :=
  Function.update (Function.update x (i,false) b) (i,true) c

def coordinates (W : Q.Weights) (n : ℕ) := shifted W (shift W (0:Variables n)) 1 0
def through (W : Q.Weights) (l : List (Fin n)) :=
  ordered W.s 1 W.η (coordinates W n) (l.product [false,true])

theorem plus (W : Q.Weights) (i : Fin n) : coordinates W n (i,false) = 0 := by
  simp [coordinates,shifted,shift]

theorem minus (W : Q.Weights) (i : Fin n) : coordinates W n (i,true) = -W.η := by
  simp [coordinates,shifted,shift]
  ring

theorem fixed_update {x : State n} {i : Sites n} {b : Bool} (h : x i = b) :
    Function.update x i b = x := by
  rw [←h]
  exact Function.update_eq_self _ _

theorem flip (W : Q.Weights) (i : Fin n) (f : Aux (Sites n)) (a : Bool) (x : State n) :
    localAction W.s 1 W.η 0 (i,false) f a.toNat x =
    W.s W.η * f (x (i,false)).toNat (Function.update x (i,false) a) := by
  cases a <;> cases hx : x (i,false) <;>
    simp [localAction,W.zero,hx,fixed_update hx]

theorem project (W : Q.Weights) (i : Fin n) (f : Aux (Sites n)) (b : Bool) (x : State n) :
    localAction W.s 1 W.η (-W.η) (i,true) f b.toNat x =
    W.s W.η * sign b (x (i,true)) *
      (f 1 (Function.update x (i,true) false) - f 0 (Function.update x (i,true) true)) := by
  cases b <;> cases hx : x (i,true) <;>
    simp [localAction,W.zero,sign,W.symm.odd_s,hx,fixed_update hx] <;> ring

theorem step (W : Q.Weights) (i : Fin n) (l : List (Fin n)) (f : Aux (Sites n))
    (a : Bool) (x : State n) :
    through W (i::l) f a.toNat x = W.s W.η ^ 2 * entry i x *
      (through W l f true.toNat (modify x i a false) - through W l f false.toNat (modify x i a true)) := by
  change localAction W.s 1 W.η (coordinates W n (i,false)) (i,false)
    (localAction W.s 1 W.η (coordinates W n (i,true)) (i,true) (through W l f)) a.toNat x = _
  rw [plus,minus,flip,project,Function.update_of_ne (show (i,true) ≠ (i,false) by simp)]
  simp only [show true.toNat = 1 by rfl,show false.toNat = 0 by rfl,modify,entry]
  ring

def anchor (l : List (Fin n)) (x : State n) : State n :=
  fun j => if j.1 ∈ l then j.2 else x j

def product (l : List (Fin n)) (x : State n) := (l.map fun i => entry i x).prod

theorem untouched {i j : Fin n} (h : j ≠ i) (x : State n) (a b : Bool) :
    entry j (modify x i a b) = entry j x := by
  simp [entry,modify,Function.update_of_ne,h]

theorem product_modify {i : Fin n} {l : List (Fin n)} (hi : i ∉ l)
    (x : State n) (a b : Bool) : product l (modify x i a b) = product l x := by
  unfold product
  congr 1
  exact List.map_congr_left fun j hj => untouched (i:=i) (j:=j) (fun h => hi (h ▸ hj)) x a b

theorem anchor_modify {i : Fin n} {l : List (Fin n)} (hi : i ∉ l)
    (x : State n) (a b : Bool) :
    anchor l (modify x i a b) = modify (anchor (i::l) x) i a b := by
  funext j
  obtain ⟨j,c⟩ := j
  by_cases h : j = i
  · subst j;cases c <;> simp [anchor,modify,hi]
  simp [anchor,modify,Function.update_of_ne,h]

theorem range_product (W : Q.Weights) (l : List (Fin n)) (hl : l.Nodup)
    (f : Aux (Sites n)) (a : Bool) (x : State n) :
    through W l f a.toNat x = product l x * through W l f a.toNat (anchor l x) := by
  induction l generalizing a x with
  | nil =>
    have e : anchor [] x = x := by funext j;simp [anchor]
    rw [e];simp [product]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hp : entry i (anchor (i::l) x) = 1 := by simp [entry,anchor,sign]
    have he : product (i::l) x = entry i x * product l x := by simp [product]
    rw [step,step,hp,he,ih hl true (modify x i a false),ih hl false (modify x i a true),
      product_modify hi,product_modify hi,anchor_modify hi,anchor_modify hi]
    ring

theorem range_all (W : Q.Weights) (f : Aux (Sites n)) (a : Bool) (x : State n) :
    through W (List.finRange n) f a.toNat x =
      amplitude x * through W (List.finRange n) f a.toNat (canonical n) := by
  have he : product (List.finRange n) x = amplitude x := by
    rw [product,amplitude,←List.prod_toFinset _ (List.nodup_finRange n)]
    congr 1
    ext i
    simp
  have ha : anchor (List.finRange n) x = canonical n := by funext j;simp [anchor,canonical]
  rw [range_product W _ (List.nodup_finRange n),he,ha]

theorem exchange (x : State n) (i : Fin n) (a b : Bool) :
    entry i x * amplitude (modify x i a b) = sign a b * amplitude x := by
  rw [amplitude,amplitude,←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ _ (mem_univ i)]
  have hp : (∏ j ∈ univ.erase i, entry j (modify x i a b)) =
      ∏ j ∈ univ.erase i, entry j x :=
    prod_congr rfl fun _ hj => untouched (mem_erase.mp hj).1 x a b
  rw [hp,show entry i (modify x i a b) = sign a b by simp [entry,modify],mul_left_comm]

theorem through_amplitude (W : Q.Weights) (l : List (Fin n)) (a b : Bool) (x : State n) :
    through W l (slot b.toNat amplitude) a.toNat x =
      (-(W.s W.η ^ 2))^l.length * (if a=b then amplitude x else 0) := by
  induction l generalizing a x with
  | nil =>
    change slot b.toNat amplitude a.toNat x = _
    cases a <;> cases b <;> simp [slot]
  | cons i l ih =>
    rw [step,ih true,ih false,List.length_cons,pow_succ]
    have hf := exchange x i a false
    have ht := exchange x i a true
    cases b
    · cases a <;> simp only [sign, show (true = false) = False by simp, show (false = true) = False by simp, ↓reduceIte] at ht ⊢ <;>
        linear_combination -(-(W.s W.η)^2)^l.length * (W.s W.η)^2 * ht
    · cases a <;> simp only [sign, show (true = false) = False by simp, show (false = true) = False by simp, ↓reduceIte] at hf ⊢ <;>
        linear_combination (-(W.s W.η)^2)^l.length * (W.s W.η)^2 * hf
end Singlet

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Singlet.flip
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Singlet.project
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Singlet.step
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Singlet.range_product
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Singlet.range_all
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Singlet.through_amplitude
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
