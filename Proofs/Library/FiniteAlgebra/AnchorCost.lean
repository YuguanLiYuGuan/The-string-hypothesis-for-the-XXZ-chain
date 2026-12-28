import XXZ.PhaseThreeAnchorShape

/-! The strict weight inequality for distinct shapes in step 26 §3. -/
noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Anchor
variable {L : ℕ}

theorem col_inj : Function.Injective (col (L := L)) := by
  intro a b h
  have he (m : Shape L) (i : Fin L) :
      col m i = m i + ∑ j : Fin L, if i < j then m j else 0 := by
    rw [col,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => if i < j then m j else 0)
      (mem_univ i)]
    simp only [le_refl,ite_true,lt_self_iff_false,ite_false, zero_add]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp [le_iff_lt_or_eq,Ne.symm (mem_erase.mp hj).1]
  funext i
  have eq := congrFun h i
  rw [he,he] at eq
  have es : (∑ j : Fin L, if i < j then a j else 0) =
      ∑ j : Fin L, if i < j then b j else 0 := by
    by_cases hi : i.val+1 < L
    · have hp (m : Shape L) : (∑ j : Fin L, if i < j then m j else 0) =
          col m ⟨i.val+1,hi⟩ := by
        unfold col
        exact sum_congr rfl fun j _ => if_congr (show i < j ↔ (⟨i.val+1,hi⟩ : Fin L) ≤ j from Iff.rfl) rfl rfl
      rw [hp,hp,h]
    exact sum_congr rfl fun j _ => by rw [if_neg (by omega),if_neg (by omega)]
  rw [es] at eq
  exact Nat.add_right_cancel eq

theorem column_prefix (a : Shape L) (i : Fin L) :
    (∑ j : Fin L, if j < i then (a j:ℤ) else 0) =
      (∑ j, (a j:ℤ)) - col a i := by
  rw [eq_sub_iff_add_eq, col,Nat.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_ge j i with he|he
  · simp [he,he.not_ge]
  simp [he,he.not_gt]

theorem distribute (b : Shape L) (f : Fin L → ℤ) :
    (∑ j : Fin L, f j * H b j) =
      ∑ i : Fin L, (∑ j : Fin L, if j < i then f j else 0) * col b i := by
  simp only [H,Nat.cast_sum,mul_sum,sum_mul,Nat.cast_ite,Nat.cast_zero]
  rw [sum_comm]
  simp [mul_ite,ite_mul]

def cost (a b : Shape L) (S : Finset (Fin L)) : ℤ :=
  (∑ j, (pad a S j:ℤ) * H b j) + ∑ j ∈ S, ((H b j / 2 : ℕ):ℤ)

theorem cost_eq {a b : Shape L} {S : Finset (Fin L)}
    (ha : ∀ j ∈ S, 0 < a j) (hb : ∀ j ∈ S, 2 ∣ H b j) :
    2 * cost a b S =
      ∑ i, (4 * ((∑ j, (a j:ℤ)) - col a i) + ((before S i).card%2:ℕ)) * col b i := by
  have h1 : 2 * cost a b S = ∑ j, (4*(a j:ℤ)+drift S j)*H b j := by
    have hf : (∑ j, if j ∈ S then ((H b j/2:ℕ):ℤ) else 0) =
        ∑ j ∈ S, ((H b j/2:ℕ):ℤ) := by rw [← sum_filter]; simp
    rw [cost,hf.symm,mul_add,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · have hz := ha j hj
      have hg : 2*((H b j/2:ℕ):ℤ) = H b j := by
        exact_mod_cast Nat.mul_div_cancel' (hb j hj)
      have hd : (pad a S j:ℤ) = 2*(a j:ℤ) - ((before S j).card%2:ℕ) := by
        unfold pad
        rw [if_pos hj,Nat.cast_sub (by omega)]
        norm_num
      rw [if_pos hj,hg,hd,drift,if_pos hj]
      ring
    simp [pad,hj,drift]
    <;> ring
  rw [h1,distribute]
  refine sum_congr rfl fun i _ => ?_
  rw [← drift_prefix,← column_prefix, mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

end XXZ.Step61.Fixed.Anchor

