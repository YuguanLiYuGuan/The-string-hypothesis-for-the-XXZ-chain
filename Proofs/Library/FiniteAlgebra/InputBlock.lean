import XXZ.PhaseThreeInputDegree
import XXZ.PhaseThreeInputSector
import XXZ.PhaseThreeSignDefs

/-! Step 61 rank, §§3–4. Combine the actual exponents of the odd
and even columns with the occupied sites of the input word, and sum
the resulting degrees over all columns at a given b. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Input
open Step33 Step37 RankSum

variable {n a b : ℕ}

/-- The full column set at fixed b. -/
abbrev Block (n b : ℕ) := Sign.Index n (n-2*b) × Fin b.centralBinom

abbrev Column (n : ℕ) := Σ b : Fin (n/2+1), Block n b.val

theorem card_index (n a : ℕ) : Fintype.card (Sign.Index n a) = 2^a * n.choose a := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,sector_card]
  trans ∑ j : Fin (a+1), n.choose a * a.choose j.val
  · refine sum_congr rfl fun j _ => ?_
    exact (Nat.choose_mul (Nat.le_of_lt_succ j.isLt)).symm
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun j => a.choose j),
    Nat.sum_range_choose,mul_comm]

theorem card_block (n b : ℕ) :
    Fintype.card (Block n b) = multiplicity n b * b.centralBinom := by
  rw [Fintype.card_prod,card_index,Fintype.card_fin]
  rfl

theorem card_column (n : ℕ) : Fintype.card (Column n) = (2*n).choose n := by
  rw [Fintype.card_sigma,← sum_columns,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun b _ => (card_block n b).trans (sum_columns_group n b).symm

def blockDegree (hb : 2*b ≤ n) (z : Block n b) : ℕ :=
  posSum (W n b hb z.2) + ∑ k, Sign.degree z.1 k

theorem block_le (i : Fin (n/2+1)) : 2*i.val ≤ n := by omega

def colDegree (c : Column n) : ℕ := blockDegree (block_le c.1) c.2

private theorem sum_slots (q : Sign.Index n a) :
    ((∑ k, Sign.degree q k : ℕ) : ℝ) =
      (∑ i, 2 * ((cmp_ord q.2.1 i).val : ℝ)) + q.1.val +
        ∑ i, 2 * ((cmp_ord q.2.2 i).val : ℝ) := by
  rw [← Equiv.sum_comp (Sign.slots q.1) (Sign.degree q),Fintype.sum_sum_type]
  simp only [Sign.degree_odd, Sign.degree_even, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ofNat,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  push_cast
  rfl

private theorem sum_at_j (j : Fin (a+1)) (ha : a ≤ n) :
    ∑ z : Sector n j.val × Sector (n-j.val) (a-j.val),
      ((∑ k, Sign.degree (n := n) (a := a) ⟨j,z⟩ k : ℕ) : ℝ) =
      (n.choose a * a.choose j.val : ℕ) *
        ((j.val:ℝ)*n + ((a:ℝ)-j.val)*((n:ℝ)-j.val-1)) := by
  have hj : j.val ≤ a := Nat.le_of_lt_succ j.isLt
  rw [Fintype.sum_prod_type,Nat.choose_mul hj]
  simp only [sum_slots,sum_add_distrib,sum_const,card_univ,sector_card,nsmul_eq_mul,
    sum_sector]
  rw [sum_comm]
  simp only [sum_sector,sum_const,card_univ,sector_card,nsmul_eq_mul]
  push_cast [Nat.cast_sub hj, Nat.cast_sub (hj.trans ha)]
  ring

theorem sum_blockDegree (hb : 2*b ≤ n) :
    ∑ z : Block n b, (blockDegree hb z : ℝ) =
      ∑ j ∈ range (n-2*b+1), (RankSum.columns n b j : ℝ) * (shift n b j + offset n) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hj : j.val ≤ n-2*b := Nat.le_of_lt_succ j.isLt
  simp only [blockDegree,Nat.cast_add,sum_add_distrib,sum_posSum,sum_const,card_univ,
    Fintype.card_fin,Fintype.card_prod,sector_card,nsmul_eq_mul,← mul_sum,
    sum_at_j j (Nat.sub_le n (2*b)),RankSum.columns,shift,Nat.choose_mul hj]
  push_cast
  ring

theorem sum_block_fourMean (hb : 2*b ≤ n) :
    4 * ∑ z : Block n b, (blockDegree hb z : ℝ) =
      (multiplicity n b * b.centralBinom : ℕ) * fourMean n b := by
  rw [sum_blockDegree hb, sum_shift_group hb]

end XXZ.Step61.Fixed.Input
