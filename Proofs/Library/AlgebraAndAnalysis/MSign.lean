import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Order.Interval.Finset.Fin

/-! Sign of the ordering of the leading powers in §3.
Uses Equiv.Perm.sign_eq_prod_prod_Ioi (Eric Wieser,
leanprover-community/mathlib4, GroupTheory/Perm/Fin.lean, Apache-2.0). -/
noncomputable section
open Finset Equiv
namespace XXZ.Paper93B.String

theorem row_sign {N : ℕ} (σ : Perm (Fin N)) (i : Fin N)
    (h : ∀ j < i, σ j < σ i) (r : ℕ) (hr : (σ i).val = r + i.val) :
    (∏ j ∈ Ioi i, if σ i < σ j then (1 : ℤˣ) else -1) = (-1 : ℤˣ)^r := by
  let f : Fin N → ℤˣ := fun j => if σ j < σ i then -1 else 1
  have he : (∏ j ∈ Ioi i, if σ i < σ j then (1 : ℤˣ) else -1) = ∏ j ∈ Ioi i, f j := by
    refine prod_congr rfl (fun j hj => ?_)
    rcases lt_or_gt_of_ne (σ.injective.ne (mem_Ioi.mp hj).ne) with ht | ht
    · simp [f,ht,ht.not_gt]
    · simp [f,ht,ht.not_gt]
  have ha : (∏ j, f j) = (-1 : ℤˣ)^(σ i).val := by
    have e := Equiv.prod_comp σ (fun j => if j < σ i then (-1 : ℤˣ) else 1)
    refine e.trans ?_
    simp only [← Finset.mem_Iio]
    rw [prod_ite_mem_eq,prod_const,Fin.card_Iio]
  have hb : (∏ j ∈ (Ioi i)ᶜ, f j) = (-1 : ℤˣ)^i.val := by
    rw [show (Ioi i)ᶜ = Iic i by ext j; simp, ← prod_Iio_mul_eq_prod_Iic]
    have hc : (∏ j ∈ Iio i, f j) = ∏ _j ∈ Iio i, (-1 : ℤˣ) := by
      exact prod_congr rfl fun j hj => ite_eq_left (h j (mem_Iio.mp hj))
    simp [hc,prod_const,Fin.card_Iio,show f i = 1 by simp [f]]
  rw [he]
  apply mul_right_cancel (b := (-1 : ℤˣ)^i.val)
  rw [← pow_add,← hr,← ha,← hb,prod_mul_prod_compl]

theorem sign_progression (a b k : ℕ) :
    (∏ j ∈ range (2*k), (-1 : ℤˣ)^(a+b*j)) = (-1 : ℤˣ)^(b*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,ih,← pow_add,← pow_add,
      show b*k+(a+b*(2*k))+(a+b*(2*k+1)) = b*(k+1)+2*(a+b*(2*k)) by ring,
      pow_add, pow_mul]
    simp

theorem sign_blocks {k b a r : ℕ} (σ : Perm (Fin (2*k+r)))
    (h₁ : ∀ i : Fin (2*k), (σ (Fin.castAdd r i)).val = a+(b+1)*i.val)
    (h₂ : StrictMono fun j : Fin r => σ (Fin.natAdd (2*k) j)) :
    σ.sign = (-1 : ℤˣ)^(b*k) := by
  rw [Perm.sign_eq_prod_prod_Ioi,Fin.prod_univ_add]
  have hh : ∀ i : Fin r, ∀ j ∈ Ioi (Fin.natAdd (2*k) i), σ (Fin.natAdd (2*k) i) < σ j := by
    intro i j hj
    have hi := mem_Ioi.mp hj
    change (Fin.natAdd (2*k) i).val < j.val at hi
    simp only [Fin.val_natAdd] at hi
    let t : Fin r := ⟨j.val-2*k,by omega⟩
    have ht : i < t := by change i.val < j.val-2*k; omega
    have he : Fin.natAdd (2*k) t = j := Fin.ext (by simp only [t,Fin.val_natAdd]; omega)
    exact (h₂ ht).trans_eq (congrArg σ he)
  rw [prod_eq_one (f:=fun i : Fin r => ∏ j ∈ Ioi (Fin.natAdd (2*k) i),
    if σ (Fin.natAdd (2*k) i) < σ j then (1 : ℤˣ) else -1)
    (fun i _ => prod_eq_one fun j hj => ite_eq_left (hh i j hj)),mul_one,
    ← sign_progression a b k,← Fin.prod_univ_eq_prod_range (fun j => (-1 : ℤˣ)^(a+b*j))]
  refine prod_congr rfl (fun i _ => row_sign σ _ ?_ _ ?_)
  · intro j hj
    have hl : j.val < i.val := hj
    let t : Fin (2*k) := ⟨j.val,hl.trans i.isLt⟩
    change (σ (Fin.castAdd r t)).val < (σ (Fin.castAdd r i)).val
    rw [h₁,h₁]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hl (by omega)) _
  · rw [h₁,Fin.val_castAdd]
    ring

end XXZ.Paper93B.String
