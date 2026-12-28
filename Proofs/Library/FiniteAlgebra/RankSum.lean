import XXZ.PhaseThreeLinkDegree
import Mathlib.Data.Nat.Choose.Sum

/-! Step 61 rank, §§3–4. The displacement is averaged over the shapes
in each (b,j) block. Summing these block means over j with the binomial
multiplicities gives the group degree required in PhaseThreeLinkDegree.
The offset n(n−1)/2 converts displacement into the position sum. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed.RankSum
open Step33 Step34 Step37

def columns (n b j : ℕ) : ℕ :=
  let a := n - 2*b
  n.choose a * a.choose j * b.centralBinom

def shift (n b j : ℕ) : ℝ :=
  let a : ℝ := ((n - 2*b : ℕ) : ℝ)
  (j:ℝ)*n + (a-j)*((n:ℝ)-j-1) + (b:ℝ)^2

def offset (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)-1)/2

theorem sum_columns_group (n b : ℕ) :
    ∑ j ∈ range (n - 2*b + 1), columns n b j = multiplicity n b * b.centralBinom := by
  simp only [columns,multiplicity,← sum_mul,← mul_sum,Nat.sum_range_choose]
  ring

private theorem range_doubles {n : ℕ} (p : Pairing n) :
    ∀ w ∈ (univ : Finset (Word n)), (doubles p w).card ∈ range (n/2+1) := by
  intro w _
  have h := card_decomp p w
  rw [mem_range]
  omega

theorem sum_columns (n : ℕ) :
    ∑ b ∈ range (n/2 + 1), ∑ j ∈ range (n - 2*b + 1), columns n b j =
      (2*n).choose n := by
  let p : Pairing n := Fintype.equivOfCardEq (by simp [mul_comm])
  have e : (univ.filter fun w => (doubles p w).card ∈ range (n/2+1)) = univ :=
    filter_true_of_mem (range_doubles p)
  have h := congrArg Finset.card e
  rw [← sum_card_fiberwise_eq_card_filter,card_univ,sector_card] at h
  refine Eq.trans (sum_congr rfl fun b hb => ?_) h
  rw [sum_columns_group, count_doubles p (show 2*b ≤ n by rw [mem_range] at hb; omega)]

/-- Subtract the mean of the j-dependent part of the shift. -/
private def diff (a j : ℕ) : ℝ :=
  (j:ℝ)^2 + (1-(a:ℝ))*j - (a:ℝ)*(3-a)/4

private theorem sum_diff (a : ℕ) :
    ∑ j ∈ range (a+1), (a.choose j : ℝ) * diff a j = 0 := by
  induction a with
  | zero => simp [diff]
  | succ a ih =>
    have h := sum_choose_succ_mul (fun j _ => diff (a+1) j) a
    rw [h, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl (g := fun j => 2 * ((a.choose j : ℝ) * diff a j)) ?_) ?_
    · intro j _
      unfold diff
      push_cast
      ring
    rw [← mul_sum, ih, mul_zero]

theorem sum_shift_group {n b : ℕ} (hb : 2*b ≤ n) :
    4 * ∑ j ∈ range (n - 2*b + 1), (columns n b j : ℝ) * (shift n b j + offset n) =
      (multiplicity n b * b.centralBinom : ℕ) * fourMean n b := by
  let a := n - 2*b
  have e (j : ℕ) : 4 * ((columns n b j : ℝ) * (shift n b j + offset n)) =
      (columns n b j : ℝ) * fourMean n b +
      (4 * (n.choose a : ℝ) * b.centralBinom) * ((a.choose j : ℝ) * diff a j) := by
    unfold columns shift offset fourMean diff a
    push_cast [Nat.cast_sub hb]
    ring
  rw [mul_sum]
  simp only [e, sum_add_distrib, ← sum_mul, ← mul_sum, ← Nat.cast_sum, sum_columns_group,
    a, sum_diff, mul_zero, add_zero]

variable {n : ℕ}

theorem groupDegrees {p : Pairing n} {d : Word n → ℕ}
    (h : ∀ b : ℕ, 2*b ≤ n →
      ∑ q ∈ univ.filter (fun q => (doubles p q).card = b), (d q : ℝ) =
        ∑ j ∈ range (n - 2*b + 1), (columns n b j : ℝ) * (shift n b j + offset n)) :
    GroupDegrees p d := by
  intro b hb
  rw [h b hb, sum_shift_group hb]

theorem sum_shift_position (hn : 2 ≤ n) :
    ∑ b ∈ range (n/2+1), ∑ j ∈ range (n-2*b+1),
      (columns n b j : ℝ) * (shift n b j + offset n) =
      ∑ s : Word n, (posSum s : ℝ) := by
  let p : Pairing n := Fintype.equivOfCardEq (by simp [mul_comm])
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  rw [← mean_balance p hn, ← sum_fiberwise_of_maps_to' (range_doubles p) (fourMean n), mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' : 2*b ≤ n := by rw [mem_range] at hb; omega
  rw [sum_shift_group hb',sum_const,nsmul_eq_mul,count_doubles p hb']

theorem sum_shift (n : ℕ) :
    ∑ b ∈ range (n/2+1), ∑ j ∈ range (n-2*b+1),
      (columns n b j : ℝ) * shift n b j = dimR n * (n:ℝ)^2 / 2 := by
  by_cases hn : 2 ≤ n
  · have h := sum_shift_position hn
    have hc : (∑ b ∈ range (n/2+1), ∑ j ∈ range (n-2*b+1), (columns n b j : ℝ)) =
        dimR n := by
      unfold dimR
      exact_mod_cast sum_columns n
    simp only [mul_add, sum_add_distrib, ← sum_mul] at h
    rw [hc, offset] at h
    linear_combination h + sum_position hn / 2
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl|rfl <;>
    norm_num [columns, shift, dimR, Nat.centralBinom, Nat.choose, sum_range_succ]

/-- The two weighted sums giving the cancellation in §4. -/
theorem sum_cancel (n : ℕ) :
    ∑ b ∈ range (n/2+1), (multiplicity n b * b.centralBinom : ℕ) *
      (((n:ℝ) - 2*b) * ((n:ℝ) - 2*b - 1) / 4) =
    ∑ b ∈ range (n/2+1), (multiplicity n b * b.centralBinom : ℕ) * (b:ℝ)^2 := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  trans ∑ b ∈ range (n/2+1), ∑ j ∈ range (n-2*b+1),
    (columns n b j : ℝ) * (shift n b j - (n:ℝ)^2/2)
  · refine sum_congr rfl fun b hb => ?_
    have h := sum_shift_group (n := n) (b := b) (by rw [mem_range] at hb; omega)
    simp only [mul_add, sum_add_distrib, ← sum_mul, ← Nat.cast_sum,
      sum_columns_group] at h
    unfold fourMean offset at h
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, sum_columns_group]
    linear_combination -h / 4
  have hc : (∑ b ∈ range (n/2+1), ∑ j ∈ range (n-2*b+1), (columns n b j : ℝ)) =
      dimR n := by
    unfold dimR
    exact_mod_cast sum_columns n
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [sum_shift n, hc]
  ring

end XXZ.Step61.Fixed.RankSum
