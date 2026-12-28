import InsWalk

/-! A walk through an insertion with r interior records. After the r+1
sites of the insertion, the following site has the two balanced records
A and C. This is the initial triple of the remaining walk. -/
noncomputable section
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass
namespace Walk

variable {r n : ℕ} {s : Triple} {y : Bits r} {B : Fin r → UnrestrictedRecord}
  {a : Bool} {A : Record} {i : Bool} {C : Record} {x : Bits n}
  {D : Fin n → UnrestrictedRecord} {Y : Stream}
  (h : Walk s (Fin.append y (Fin.cons a (Fin.cons i x)))
    (Fin.append B (Fin.cons (UnrestrictedRecord.ofBalanced A)
      (Fin.cons (UnrestrictedRecord.ofBalanced C) D))) Y)

include h

private theorem block_final_site :
    Y (r+1) = ((Y r).2.1, UnrestrictedRecord.ofBalanced A, a) := by
  simpa only [Fin.val_natAdd,Fin.val_zero,Nat.add_zero,Fin.append_right,Fin.cons_zero]
    using h.site (Fin.natAdd r (0 : Fin (n+2)))

private theorem block_exterior : Y (r+2) = UnrestrictedRecord.lift (A,C,i) := by
  have he := h.site (Fin.natAdd r (0 : Fin (n+1)).succ)
  simp only [Fin.val_natAdd,Fin.val_succ,Fin.val_zero,Fin.append_right,Fin.cons_succ,
    Fin.cons_zero] at he
  rw [block_final_site h] at he
  exact he

theorem block_tail : Walk (A,C,i) x D (shift Y (r+2)) := by
  refine ⟨block_exterior h, fun j => ?_⟩
  have he := h.site (Fin.natAdd r j.succ.succ)
  simp only [Fin.val_natAdd,Fin.val_succ,Fin.append_right,Fin.cons_succ] at he
  rw [show r+(j.val+1+1) = r+2+j.val by omega] at he
  exact he

private theorem block_bond (j : ℕ) (hj : j ≤ r) :
    bond (d := r+1) ((s,A,C,i),B) j = (Y j).2.1 := by
  cases j with
  | zero =>
    rw [h.start]
    rfl
  | succ j =>
    have hj' : j < r := hj
    have he := h.site (Fin.castAdd (n+2) ⟨j,hj'⟩)
    simp only [Fin.val_castAdd,Fin.append_left] at he
    rw [he]
    simp [bond,hj']

private theorem block_site (j : Fin (r+1)) :
    Insertion.site (Fin.snoc y a) ((s,A,C,i),B) j = Y (j.val+1) := by
  refine Fin.lastCases ?_ (fun u => ?_) j
  · rw [Insertion.site,Fin.val_last,Fin.snoc_last,block_bond h r le_rfl,block_final_site h]
    simp [bond]
  · have he := h.site (Fin.castAdd (n+2) u)
    simp only [Fin.val_castAdd,Fin.append_left] at he
    rw [Insertion.site,Fin.val_castSucc,Fin.snoc_castSucc,block_bond h _ u.isLt.le,he]
    simp [bond,u.isLt]

theorem block_node (k : ℕ) (hk : k ≤ r+2) :
    node (Fin.snoc y a) ((s,A,C,i),B) k = Y k := by
  cases k with
  | zero => exact h.start.symm
  | succ j =>
    by_cases hj : j < r+1
    · exact (node_site _ _ ⟨j,hj⟩).trans (block_site h ⟨j,hj⟩)
    · have he : j = r+1 := by omega
      subst j
      exact (node_last _ _).trans (block_exterior h).symm

#print axioms block_tail
#print axioms block_node

end Walk
end XXZ.AnnalsGibbs.Original.Insertion
