import StringsIX.SpinImpSlice

/-! At zero displacement, every block acts on the same auxiliary
singlet. For the ordinary site the whole range lies on this line.
These statements concern each fixed pair of physical indices. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe
variable {R d : ℕ} {W : Q.Weights} {y : ℂ}
open Matrix Singlet
open Step61.Site.Fusion Step61.Site.Fusion.Spin

def sing (x : Pair) := Singlet.sign (x false) (x true)

def gatePair (W : Q.Weights) (m : ℕ) (v : ℂ) (p : Aux Bool) : Aux Bool :=
  localAction W.s m W.η (v+W.η) false (localAction W.s m W.η v true p)

theorem B_zero (W : Q.Weights) (m : ℕ) (y : ℂ) (j k : ℕ) (x u : Pair) :
    B W m y j k x u 0 =
    gatePair W m (center W m y) (slot k (Pi.single u 1)) j x / gFactor W (m+1) y := by
  simp only [B,zero_div,add_zero,sub_zero]
  rfl

theorem expand (W : Q.Weights) (m : ℕ) (v : ℂ) (p : Pair → ℂ) (j k : ℕ) (x : Pair) :
    gatePair W m v (slot k p) j x =
      ∑ u, gatePair W m v (slot k (Pi.single u 1)) j x * p u := by
  suffices ∀ (a : List Bool) j x, ordered W.s m W.η (fun b => if b then v else v+W.η) a
      (slot k p) j x = ∑ u, ordered W.s m W.η (fun b => if b then v else v+W.η) a
        (slot k (Pi.single u 1)) j x * p u from this [false,true] j x
  intro a
  induction a with
  | nil =>
    intro r z
    by_cases h : r=k <;> simp [ordered,slot,h,Pi.single_apply,ite_mul]
  | cons i a ih =>
    intro r z
    simp only [ordered,List.foldr_cons,localAction] at ih ⊢
    split_ifs <;> simp only [ih,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,
      add_zero]

abbrev Single := Singlet.State 1
def readPair (x : Single) : Pair := fun b => x (0,b)
def writePair (x : Pair) : Single := fun i => x i.2

theorem sign_one (x : Single) : Singlet.amplitude x = sing (readPair x) := by
  simp [Singlet.amplitude,Singlet.entry,sing,readPair]

theorem read_update (x : Single) (i b : Bool) :
    readPair (Function.update x (0,i) b) = Function.update (readPair x) i b := by
  funext j
  by_cases h : j=i
  · subst j; simp [readPair]
  simp [readPair,Function.update_of_ne,h]

def embed (p : Aux Bool) : Aux (Sites 1) := fun k x => p k (readPair x)

theorem nat_gate (W : Q.Weights) (m : ℕ) (v : ℂ) (p : Aux Bool) (i : Bool) :
    localAction W.s m W.η v ((0:Fin 1),i) (embed p) =
    embed (localAction W.s m W.η v i p) := by
  funext k x
  simp only [localAction,embed,show x (0,i) = readPair x i by rfl,read_update]

theorem gate_identity (hW : Physical W) {m j : ℕ} (hj : j ≤ m) (k : ℕ) (v : ℂ) (x : Pair) :
    gatePair W m v (slot k sing) j x =
      W.s (v+(m+1:ℕ)*W.η)*W.s v * ((if j=k then 1 else 0) * sing x) := by
  have hp (l : ℕ) (_ : l ≤ m) (u : Single) :
      embed (slot k sing) l u = (if l=k then 1 else 0) * Singlet.amplitude u := by
    simp [embed,slot,sign_one,ite_mul]
  have h := preserves_pair hW hj v (0:Fin 1) (embed (slot k sing))
    (fun l => if l=k then 1 else 0) hp (writePair x)
  rw [nat_gate,nat_gate,sign_one] at h
  exact h

theorem B_sing (hW : Physical W) {m j : ℕ} (hj : j ≤ m) (k : ℕ)
    (hy : Good W (m+1) y) (x : Pair) :
    (∑ u, B W m y j k x u 0 * sing u) = (if j=k then 1 else 0) * sing x := by
  have hg : gFactor W (m+1) y ≠ 0 := mul_ne_zero hy.1 hy.2
  simp only [B_zero,div_mul_eq_mul_div,←Finset.sum_div,←expand,gate_identity hW hj,factor_pair]
  exact mul_div_cancel_left₀ _ hg

theorem extra_sing (hW : Physical W) (hy : Good W d y) (j k : Fin d) :
    sectionB W y 0 j k *ᵥ sing = (if j=k then (1:ℂ) else 0) • sing := by
  have hd : d-1+1 = d := by have := j.isLt;omega
  have h : Good W (d-1+1) y := by rwa [hd]
  funext x
  have he := B_sing hW (j:=j.val) (by omega : j.val ≤ d-1) k.val h x
  simp only [show j.val = k.val ↔ j=k from Fin.ext_iff.symm] at he
  exact he

theorem good_ordinary (hw : W.s W.η ≠ 0) : Good W 2 0 := by
  simpa [Good,phi,show ∀ x : ℂ, 2*x/2 = x by intro x;ring,
    show ∀ x : ℂ, -(2*x)/2 = -x by intro x;ring,W.symm.odd_s] using hw

theorem ordinary_sing (hW : Physical W) (hw : W.s W.η ≠ 0) (j k : Bool) :
    sectionK W 0 j k *ᵥ sing = (if j=k then (1:ℂ) else 0) • sing := by
  funext x
  have h := B_sing hW (j:=j.toNat) (by cases j <;> decide : j.toNat ≤ 1)
    k.toNat (good_ordinary hw) x
  have e : j.toNat = k.toNat ↔ j=k := by cases j <;> cases k <;> simp
  simp only [e] at h
  exact h

theorem through_one (W : Q.Weights) (p : Aux Bool) :
    through W (List.finRange 1) (embed p) = embed (gatePair W 1 (-W.η) p) := by
  rw [show List.finRange 1 = [0] by decide,gatePair,neg_add_cancel]
  change localAction W.s 1 W.η (coordinates W 1 (0,false)) (0,false)
    (localAction W.s 1 W.η (coordinates W 1 (0,true)) (0,true) (embed p)) = _
  rw [Singlet.plus,Singlet.minus,nat_gate,nat_gate]

theorem ordinary_rank (W : Q.Weights) (j k : Bool) :
    sectionK W 0 j k = vecMulVec sing (sectionK W 0 j k id) := by
  have h : center W 1 0 = -W.η := by simp [center];ring
  ext x u
  have h' := Singlet.range_all W (embed (slot k.toNat (Pi.single u 1))) j (writePair x)
  rw [through_one,sign_one] at h'
  simp only [sectionK,Matrix.of_apply,vecMulVec_apply,B_zero,h]
  rw [←mul_div_assoc]
  exact congrArg (fun t => t / gFactor W 2 0) h'

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.expand
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.gate_identity
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.B_sing
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.extra_sing
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.good_ordinary
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.ordinary_sing
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.ordinary_rank
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
end
