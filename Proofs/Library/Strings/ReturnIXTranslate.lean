import StringsIX.ReturnIXOperator

/-! Embed a segment of length l by identity matrices on either side.
The index i counts sites after the segment in the order of the pass.
For fixed l the number of translates is exactly n-l+1. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns
variable {n i l : ℕ}

def segment (π : Equiv.Perm (Fin n)) (x : Bits n) (i l : ℕ) (h : i+l ≤ n) : Bits l :=
  fun j => x (π ⟨n-(i+l)+j.val,by omega⟩)

theorem letters_segment (π : Equiv.Perm (Fin n)) (x y : Bits n)
    (i l : ℕ) (h : i+l ≤ n) :
    ((letters π x y).drop i).take l =
      letters 1 (segment π x i l h) (segment π y i l h) := by
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,letters_length,letters_length,min_eq_left (by omega)]
  intro k _ hk
  have hk' : k < l := by simpa only [letters_length] using hk
  simp only [List.getElem_take,List.getElem_drop,letters,List.getElem_reverse,
    List.length_ofFn,List.getElem_ofFn,Equiv.Perm.one_apply,segment]
  apply congrArg (fun j : Fin n => (x (π j),y (π j)))
  apply Fin.ext
  dsimp
  omega

theorem identity_word (x y : Bits n) :
    Returns.scalar delta (letters 1 x y) = (1 : Product.Physical n) x y := by
  rw [scalar_letters,Matrix.one_apply]
  by_cases he : x = y
  · simp [delta,he]
  rw [ite_eq_right he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [delta,hj])

def atSites (π : Equiv.Perm (Fin n)) (i : ℕ) (A : Product.Physical l) : Product.Physical n :=
  if h : i+l ≤ n then Matrix.of fun x y =>
    (1 : Product.Physical i) (segment π x 0 i (by omega)) (segment π y 0 i (by omega)) *
    A (segment π x i l h) (segment π y i l h) *
    (1 : Product.Physical (n-(i+l)))
      (segment π x (i+l) (n-(i+l)) (by omega)) (segment π y (i+l) (n-(i+l)) (by omega))
  else 0

theorem atSites_entry (a : Bool) (π : Equiv.Perm (Fin n)) (x y : Bits n)
    (i l : ℕ) (h : i+l ≤ n) :
    atSites π i (c.O a l) x y =
      Returns.scalar delta ((letters π x y).take i) *
      c.Oword a (((letters π x y).drop i).take l) *
      Returns.scalar delta (((letters π x y).drop i).drop l) := by
  have hp := letters_segment π x y 0 i (by omega)
  rw [List.drop_zero] at hp
  have hs := letters_segment π x y (i+l) (n-(i+l)) (by omega)
  rw [List.take_of_length_le (by rw [List.length_drop,letters_length])] at hs
  rw [atSites,dite_eq_left h,Matrix.of_apply,hp,identity_word,letters_segment π x y i l h,
    List.drop_drop,hs,identity_word]
  rfl

theorem returnOp_sites (a : Bool) (π : Equiv.Perm (Fin n)) :
    c.returnOp a π =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n-i), atSites π i (c.O a (k+1)) := by
  ext x y
  simp only [returnOp,Matrix.of_apply,returnSum,letters_length,List.length_drop,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
  exact (c.atSites_entry a π x y i (k+1) (by rw [Finset.mem_range] at hk; omega)).symm

theorem returnOp_lengths (a : Bool) (π : Equiv.Perm (Fin n)) :
    c.returnOp a π =
      ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (n-k), atSites π i (c.O a (k+1)) := by
  rw [returnOp_sites]
  trans ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, atSites π i (c.O a (k+1))
  · refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_subset (Finset.range_mono (Nat.sub_le n i)) ?_
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [atSites,dite_eq_right (show ¬ i+(k+1) ≤ n by omega)]
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun k _ =>
    Finset.sum_subset (Finset.range_mono (Nat.sub_le n k)) ?_
  intro i _ hi
  rw [Finset.mem_range] at hi
  rw [atSites,dite_eq_right (show ¬ i+(k+1) ≤ n by omega)]

def reflectBits (x : Bits n) : Bits n := fun j => x (Fin.revPerm j)

theorem reverse_returns (a : Bool) (x y : Bits n) :
    c.returnOp a Fin.revPerm x y = c.returnOp a 1 (reflectBits x) (reflectBits y) := rfl

#print axioms XXZ.StringsIX.Resonance.Model.letters_segment
#print axioms XXZ.StringsIX.Resonance.Model.atSites_entry
#print axioms XXZ.StringsIX.Resonance.Model.returnOp_lengths
#print axioms XXZ.StringsIX.Resonance.Model.reverse_returns
end XXZ.StringsIX.Resonance.Model
end
