import XXZ.Paper93BMSign

/-! EncodeInput uses the order f,R,H. To read the paper in the order
R,f,H, move the first 2k entries past the next a. This is even. -/
noncomputable section
open Equiv
namespace XXZ.Paper93B.String
variable {k N a : ℕ}

def firstBlock (h : 2*k+a ≤ N) (i : Fin N) : Fin N :=
  ⟨if i.val < 2*k then a+i.val else if i.val < 2*k+a then i.val-2*k else i.val,by
    split_ifs <;> omega⟩

def front (h : 2*k+a ≤ N) : Perm (Fin N) :=
  Equiv.ofBijective (firstBlock h) (Finite.injective_iff_bijective.mp (by
    intro i j he
    have he' := congrArg Fin.val he
    simp only [firstBlock] at he'
    apply Fin.ext
    split_ifs at he' <;> omega))

theorem sign_front (h : 2*k+a ≤ N) : (front h).sign = 1 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 2*k ≤ N by omega)
  subst N
  have h₁ (i : Fin (2*k)) : (front h (Fin.castAdd r i)).val = a+(0+1)*i.val := by
    change (firstBlock h _).val = _
    simp [firstBlock]
  have h₂ : StrictMono fun j : Fin r => front h (Fin.natAdd (2*k) j) := by
    intro i j hij
    change (firstBlock h (Fin.natAdd (2*k) i)).val < (firstBlock h (Fin.natAdd (2*k) j)).val
    simp only [firstBlock,Fin.val_natAdd]
    split_ifs <;> omega
  simpa using sign_blocks (front h) h₁ h₂

end XXZ.Paper93B.String
