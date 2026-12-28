import XXZ.PhaseThreeShiftDefs
import XXZ.Step37Transfer

/-! Section 1 of step61_rank.md. On the auxiliary site and the physical
sites, an exchange increases the sum of occupied indices by at most one.
It contributes one power of the spectral parameter t. Keep the weight c
as an independent variable until after taking the auxiliary trace. -/

noncomputable section
open Finset Polynomial
namespace XXZ.Step61.Fixed
open Step33 Step37

variable {L n : ℕ}

private def occupiedSum (S : Conf L) : ℕ := ∑ i ∈ S, i.val

private theorem occupiedSum_flip (S : Conf L) (j : Fin L) :
    occupiedSum (bondFlip j S) ≤ occupiedSum S + 1 := by
  unfold occupiedSum bondFlip
  rw [sum_map]
  calc
    _ ≤ ∑ i ∈ S, (i.val + if i = j.castSucc then 1 else 0) := by
      apply sum_le_sum
      intro i _
      change (Equiv.swap j.castSucc j.succ i).val ≤ _
      by_cases h : i = j.castSucc
      · simp [h]
      by_cases h' : i = j.succ
      · rw [h', Equiv.swap_apply_right, Fin.val_castSucc, Fin.val_succ]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne h h']
        exact Nat.le_add_right _ _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq']
      split <;> omega

private theorem occupiedSum_lift (s : Word n) :
    occupiedSum (lift s) = location s + n := by
  rw [occupiedSum, lift, sum_map]
  change (∑ i ∈ s.val, (i.val + 1)) = (∑ i ∈ s.val, i.val) + n
  rw [sum_add_distrib, sum_const, s.property, smul_eq_mul, mul_one]

private theorem occupiedSum_insert (s : Word n) :
    occupiedSum (insert 0 (lift s)) = location s + n := by
  rw [occupiedSum, sum_insert (tr_zero_notMem_lift s), Fin.val_zero, zero_add]
  exact occupiedSum_lift s

private def shiftBound (A : Matrix (Conf L) (Conf L) ℚ[X][X][X]) : Prop :=
  ∀ S T k j, occupiedSum T + j < occupiedSum S → ((A S T).coeff k).coeff j = 0

private theorem shiftBound.one :
    shiftBound (1 : Matrix (Conf L) (Conf L) ℚ[X][X][X]) := by
  intro S T k j h
  have he : S ≠ T := by rintro rfl; omega
  simp [he]

private theorem shiftBound.gate (i : Fin L) :
    shiftBound (Step37.gate 1 (C X) X i) := by
  intro S T k j h
  have he : S ≠ T := by rintro rfl; omega
  rw [tr_gate_apply, ite_eq_right he]
  by_cases hf : S = bondFlip i T
  · have h₁ := occupiedSum_flip T i
    rw [← hf] at h₁
    have hj : j ≠ 1 := by omega
    rw [ite_eq_left hf, coeff_C]
    split
    · exact coeff_X_of_ne_one hj
    · simp
  · simp [hf]

private theorem shiftBound.mul {A B : Matrix (Conf L) (Conf L) ℚ[X][X][X]}
    (ha : shiftBound A) (hb : shiftBound B) : shiftBound (A * B) := by
  intro S T k j h
  rw [Matrix.mul_apply, finsetSum_coeff, finsetSum_coeff]
  apply sum_eq_zero
  intro U _
  rw [coeff_mul, finsetSum_coeff]
  apply sum_eq_zero
  intro kl _
  rw [coeff_mul]
  apply sum_eq_zero
  intro ij hij
  have e := mem_antidiagonal.mp hij
  by_cases h₁ : occupiedSum U + ij.1 < occupiedSum S
  · rw [ha _ _ _ _ h₁, zero_mul]
  · have h₂ : occupiedSum T + ij.2 < occupiedSum U := by omega
    rw [hb _ _ _ _ h₂, mul_zero]

private theorem shiftBound.rows (l : List (Matrix (Conf L) (Conf L) ℚ[X][X][X]))
    (h : ∀ A ∈ l, shiftBound A ∧ shiftBound A.transpose) :
    shiftBound l.prod ∧ shiftBound l.prod.transpose := by
  induction l with
  | nil => simp only [List.prod_nil, Matrix.transpose_one]; exact ⟨one,one⟩
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := h a List.mem_cons_self
    obtain ⟨hp,hq⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.prod_cons]
    exact ⟨ha.mul hp, Eq.mp (congrArg shiftBound (Matrix.transpose_mul a l.prod).symm) (hq.mul hb)⟩

private theorem shiftBound.double :
    shiftBound (doubleRow (L:=L) 1 (C X) X) := by
  have h := shiftBound.rows (List.ofFn fun i : Fin L => Step37.gate 1 (C X) X i) (by
    intro A h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rw [gate_transpose]
    exact ⟨gate i,gate i⟩)
  exact h.1.mul h.2

theorem transferUniv_support (s t : Word n) (k j : ℕ) (h : location t + j < location s) :
    ((transferUniv n s t).coeff k).coeff j = 0 := by
  rw [transferUniv, tr_transfer_apply, coeff_add, coeff_add]
  have ha : occupiedSum (lift t) + j < occupiedSum (lift s) := by
    rw [occupiedSum_lift, occupiedSum_lift]
    omega
  have hb : occupiedSum (insert 0 (lift t)) + j < occupiedSum (insert 0 (lift s)) := by
    rw [occupiedSum_insert, occupiedSum_insert]
    omega
  rw [shiftBound.double _ _ _ _ ha, shiftBound.double _ _ _ _ hb, zero_add]

end XXZ.Step61.Fixed
