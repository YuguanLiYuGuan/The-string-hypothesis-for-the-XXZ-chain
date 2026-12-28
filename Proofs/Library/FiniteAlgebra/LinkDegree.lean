import XXZ.PhaseThreeLink

/-! Step 61 rank, §4. Use the position sum, which adds the same
n(n−1)/2 to all row and column displacements. The mean degree within
each b is the input from §3. The sum over all b equals the sum of the
row degrees by the actual double-occupation count. In the Leibniz
expansion only equal-degree entries can then contribute. -/

noncomputable section
open Finset Matrix
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

variable {n : ℕ}

theorem sum_position (hn : 2 ≤ n) :
    2 * (∑ s : Word n, (posSum s : ℝ)) = n * (2*(n:ℝ)-1) * dimR n := by
  have hc (s : Word n) : posSum s + posSum (flipWord s) = n * (2*n-1) := by
    unfold posSum
    rw [flp_flipWord_val, sum_add_sum_compl]
    have h : ∑ i : Fin (2*n), (i : ℕ) = ∑ i ∈ range (2*n), i :=
      Fin.sum_univ_eq_sum_range (fun i => i) (2*n)
    rw [h]
    have g := sum_range_id_mul_two (2*n)
    rw [mul_assoc] at g
    omega
  let e : Equiv.Perm (Word n) := ⟨flipWord, flipWord, flipWord_flipWord, flipWord_flipWord⟩
  have he : ∑ s : Word n, posSum (flipWord s) = ∑ s : Word n, posSum s :=
    Equiv.sum_comp e (fun s => posSum s)
  have h := sum_congr (s₁ := univ) rfl (fun s _ => hc s)
  rw [sum_add_distrib, he, ← two_mul, sum_const, card_univ, smul_eq_mul, sector_card] at h
  have hr := congrArg (fun x : ℕ => (x:ℝ)) h
  push_cast [Nat.cast_sub (show 1 ≤ 2*n by omega)] at hr
  unfold dimR
  rw [hr, mul_comm]

private lemma count_first (p : Pairing n) (hn : 2 ≤ n) :
    2 * (2 * (n:ℝ) - 1) * ∑ w, ((doubles p w).card : ℝ) =
      (n:ℝ) * (n - 1 : ℝ) * dimR n := by
  have h : n * (2*n-2).choose n = (n-1) * (n-1).centralBinom := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    rw [show 2*(m+1)-2 = 2*m by omega, Nat.add_sub_cancel,
      Nat.centralBinom_eq_two_mul_choose, mul_comm (m+1), Nat.choose_succ_right_eq,
      show 2*m-m = m by omega, mul_comm]
  rw [← Nat.cast_sum, pm_sum_doubles, h, dimR, ← Nat.centralBinom_eq_two_mul_choose]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hr : ((m:ℝ)+1) * (Nat.centralBinom (m+1) : ℝ) =
      2 * (2*(m:ℝ)+1) * (Nat.centralBinom m : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  rw [Nat.add_sub_cancel]
  push_cast
  linear_combination -(m:ℝ) * hr

/-- Four times the per-group mean in §4, including the position offset.
Here a = n − 2b is the number of singly occupied pairs. -/
def fourMean (n b : ℕ) : ℝ :=
  let a := (n:ℝ) - 2*b
  2*n*(2*(n:ℝ)-1) + a*(a-1) - 4*(b:ℝ)^2

theorem mean_balance (p : Pairing n) (hn : 2 ≤ n) :
    ∑ q, fourMean n (doubles p q).card = 4 * ∑ s : Word n, (posSum s : ℝ) := by
  have e (b : ℕ) : fourMean n b =
       (2*(n:ℝ)*(2*(n:ℝ)-1) + (n:ℝ)*(n-1:ℝ)) - (2*(2*(n:ℝ)-1))*b := by
    unfold fourMean
    ring
  simp only [e, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [count_first p hn, show (Fintype.card (Word n) : ℝ) = dimR n by rw [sector_card]; rfl]
  linear_combination -2 * sum_position hn

/-- The per-b mean is the only degree sum needed from the family of
homogeneous polynomials. The complete family here has D columns. -/
def GroupDegrees (p : Pairing n) (d : Word n → ℕ) : Prop :=
  ∀ b : ℕ, 2*b ≤ n →
    4 * ∑ q ∈ univ.filter (fun q => (doubles p q).card = b), (d q : ℝ) =
      (multiplicity n b * b.centralBinom : ℕ) * fourMean n b

theorem GroupDegrees.total {p : Pairing n} {d : Word n → ℕ}
    (h : GroupDegrees p d) (hn : 2 ≤ n) : ∑ q, d q = ∑ s : Word n, posSum s := by
  let g (q : Word n) := (doubles p q).card
  have hg : ∀ q ∈ (univ : Finset (Word n)), g q ∈ range (n/2 + 1) := by
    intro q _
    have hq := card_decomp p q
    unfold g
    rw [mem_range]
    omega
  have e : 4 * ∑ q, (d q : ℝ) = ∑ q, fourMean n (g q) := by
    rw [← sum_fiberwise_of_maps_to hg, mul_sum,
      ← sum_fiberwise_of_maps_to' hg (fourMean n)]
    refine sum_congr rfl fun b hb => ?_
    have hb' : 2*b ≤ n := by rw [mem_range] at hb; omega
    unfold g
    rw [sum_const, nsmul_eq_mul, count_doubles p hb']
    exact h b hb'
  unfold g at e
  rw [mean_balance p hn] at e
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) e)

end XXZ.Step61.Fixed
