import Mathlib
import XXZ.Step37Defs

/-! Step 37. Moments of the number of doubles of a mode word, and the arithmetic of the final
count.

* `card_words_superset`: the number of words containing a given set of labels.
* `sum_doubles_sq`: the second moment of the number of doubles over all words.
* `final_count`, `dim_relation`, `thirty_two`: identities and an inequality between central
  binomial coefficients used in the final count. -/
noncomputable section
open Finset
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### Words containing given labels -/

/-- The number of words containing the labels of `A`. -/
theorem card_words_superset (A : Finset (Fin (2*n))) (hA : A.card ≤ n) :
    (univ.filter fun s : Word n => A ⊆ s.val).card = (2*n - A.card).choose (n - A.card) := by
  have h := Finset.card_filter_powersetCard_subset A (univ : Finset (Fin (2*n))) n
    (Finset.subset_univ _) hA
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, s.property⟩, hs.2⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
    exact ⟨⟨t, ht.1.2⟩, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, ht.2⟩, rfl⟩

/-- The same count without a hypothesis on the size of `A`: it is `0` when `A` has more than
`n` labels, and `(2n - |A|).choose (n - |A|) = (2n - |A|).choose n` otherwise. -/
theorem pm_card_words_superset (A : Finset (Fin (2*n))) :
    (univ.filter fun s : Word n => A ⊆ s.val).card = (2*n - A.card).choose n := by
  by_cases hA : A.card ≤ n
  · rw [card_words_superset A hA,
      ← Nat.choose_symm (show n - A.card ≤ 2*n - A.card by omega)]
    congr 1
    omega
  · have hA2 : A.card ≤ 2*n := by
      have h := Finset.card_le_univ A
      rwa [Fintype.card_fin] at h
    rw [Nat.choose_eq_zero_of_lt (show 2*n - A.card < n by omega), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro s _ hs
    have hle := Finset.card_le_card hs
    rw [s.property] at hle
    exact hA hle

/-- The words containing both labels of the pair `i`. -/
theorem pm_card_pair (p : Pairing n) (i : Fin n) :
    (univ.filter fun w : Word n => p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val).card
      = (2*n - 2).choose n := by
  have hc : ({p (i, true), p (i, false)} : Finset (Fin (2*n))).card = 2 :=
    Finset.card_pair (by simp)
  have h := pm_card_words_superset ({p (i, true), p (i, false)} : Finset (Fin (2*n)))
  rw [hc] at h
  rw [← h]
  congr 1
  refine Finset.filter_congr fun w _ => ?_
  simp [Finset.insert_subset_iff]

/-- The words containing the four labels of two distinct pairs `i`, `j`. -/
theorem pm_card_two_pairs (p : Pairing n) (i j : Fin n) (hij : i ≠ j) :
    (univ.filter fun w : Word n => (p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val) ∧
        (p (j, true) ∈ w.val ∧ p (j, false) ∈ w.val)).card = (2*n - 4).choose n := by
  have hc : ({p (i, true), p (i, false), p (j, true), p (j, false)} :
      Finset (Fin (2*n))).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
      simp [hij]
  have h := pm_card_words_superset
    ({p (i, true), p (i, false), p (j, true), p (j, false)} : Finset (Fin (2*n)))
  rw [hc] at h
  rw [← h]
  congr 1
  refine Finset.filter_congr fun w _ => ?_
  simp [Finset.insert_subset_iff, and_assoc]

/-! ### Moments of the number of doubles -/

/-- The number of doubles as a sum of indicators. -/
theorem pm_card_doubles (p : Pairing n) (w : Word n) :
    (doubles p w).card =
      ∑ i : Fin n, if (p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val) then 1 else 0 := by
  unfold doubles
  rw [Finset.card_filter]

/-- The first moment of the number of doubles, for every `n`
(`(2n-2).choose n = (2n-2).choose (n-2)` when `2 ≤ n`). -/
theorem pm_sum_doubles (p : Pairing n) :
    ∑ w : Word n, (doubles p w).card = n * (2*n - 2).choose n := by
  calc ∑ w : Word n, (doubles p w).card
      = ∑ w : Word n, ∑ i : Fin n,
          if (p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val) then 1 else 0 :=
        Finset.sum_congr rfl fun w _ => pm_card_doubles p w
    _ = ∑ i : Fin n, ∑ w : Word n,
          if (p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val) then 1 else 0 := Finset.sum_comm
    _ = ∑ _i : Fin n, (2*n - 2).choose n := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.card_filter, pm_card_pair]
    _ = n * (2*n - 2).choose n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The second moment of the number of doubles, for every `n`, before the binomial
recurrences. -/
theorem pm_sum_doubles_sq (p : Pairing n) :
    ∑ w : Word n, (doubles p w).card ^ 2
      = n * ((2*n - 2).choose n + (n - 1) * (2*n - 4).choose n) := by
  have h1 : ∀ w : Word n, (doubles p w).card ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        if ((p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val) ∧
            (p (j, true) ∈ w.val ∧ p (j, false) ∈ w.val)) then 1 else 0 := by
    intro w
    rw [pm_card_doubles, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  have h2 : ∀ i j : Fin n,
      (univ.filter fun w : Word n => (p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val) ∧
        (p (j, true) ∈ w.val ∧ p (j, false) ∈ w.val)).card
        = if i = j then (2*n - 2).choose n else (2*n - 4).choose n := by
    intro i j
    split_ifs with hij
    · subst hij
      rw [← pm_card_pair p i]
      congr 1
      refine Finset.filter_congr fun w _ => ?_
      rw [and_self]
    · exact pm_card_two_pairs p i j hij
  calc ∑ w : Word n, (doubles p w).card ^ 2
      = ∑ w : Word n, ∑ i : Fin n, ∑ j : Fin n,
          if ((p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val) ∧
              (p (j, true) ∈ w.val ∧ p (j, false) ∈ w.val)) then 1 else 0 :=
        Finset.sum_congr rfl fun w _ => h1 w
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ w : Word n,
          if ((p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val) ∧
              (p (j, true) ∈ w.val ∧ p (j, false) ∈ w.val)) then 1 else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n,
          if i = j then (2*n - 2).choose n else (2*n - 4).choose n := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.card_filter, h2]
    _ = ∑ _i : Fin n, ((2*n - 2).choose n + (n - 1) * (2*n - 4).choose n) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i), ite_eq_left rfl]
        congr 1
        rw [Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj).symm),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
    _ = n * ((2*n - 2).choose n + (n - 1) * (2*n - 4).choose n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The binomial identity behind the closed form of the second moment. -/
private lemma pm_choose_identity (m : ℕ) :
    (2*m+2).choose (m+2) + (m+1) * (2*m).choose (m+2) = (m+1) * (2*m).choose m := by
  have hP : (2*m+2).choose (m+2)
      = (2*m).choose m + 2 * (2*m).choose (m+1) + (2*m).choose (m+2) := by
    rw [show 2*m+2 = (2*m+1)+1 from rfl, Nat.choose_succ_succ' (2*m+1) (m+1),
      Nat.choose_succ_succ' (2*m) m, Nat.choose_succ_succ' (2*m) (m+1)]
    ring
  have hF1 : (2*m).choose (m+1) * (m+1) = (2*m).choose m * m := by
    have h := Nat.choose_succ_right_eq (2*m) m
    rwa [show 2*m - m = m by omega] at h
  have hF2 : (2*m).choose (m+2) * (m+2) + (2*m).choose (m+1) = (2*m).choose (m+1) * m := by
    rcases m with _ | k
    · decide
    · have h := Nat.choose_succ_right_eq (2*(k+1)) (k+1+1)
      rw [show 2*(k+1) - (k+1+1) = k by omega] at h
      rw [show k+1+2 = k+1+1+1 from rfl, h]
      ring
  rw [hP]
  linarith [hF1, hF2]

/-- The second moment of the number of doubles over all words. -/
theorem sum_doubles_sq (p : Pairing n) (hn : 2 ≤ n) :
    ∑ w : Word n, (doubles p w).card ^ 2 = n * (n - 1) * Nat.centralBinom (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [pm_sum_doubles_sq]
  have e1 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
  have e2 : 2 * (m + 2) - 4 = 2 * m := by omega
  have e3 : m + 2 - 1 = m + 1 := by omega
  have e4 : m + 2 - 2 = m := by omega
  rw [e1, e2, e3, e4, pm_choose_identity, Nat.centralBinom_eq_two_mul_choose, mul_assoc]

/-! ### Arithmetic of the final count -/

theorem dim_relation (hn : 2 ≤ n) :
    (2*n).choose n * (n * (n - 1)) = 4 * (2*n - 1) * (2*n - 3) * Nat.centralBinom (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  have e3 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  have e4 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  rw [e1, e2, e3, e4, ← Nat.centralBinom_eq_two_mul_choose]
  have h1 := Nat.succ_mul_centralBinom_succ (m + 1)
  have h2 := Nat.succ_mul_centralBinom_succ m
  calc Nat.centralBinom (m + 2) * ((m + 2) * (m + 1))
      = ((m + 1 + 1) * Nat.centralBinom (m + 1 + 1)) * (m + 1) := by ring
    _ = 2 * (2 * (m + 1) + 1) * ((m + 1) * Nat.centralBinom (m + 1)) := by rw [h1]; ring
    _ = 4 * (2 * m + 3) * (2 * m + 1) * Nat.centralBinom m := by rw [h2]; ring

theorem final_count (hn : 2 ≤ n) :
    (((n + 4) * (n - 1) * Nat.centralBinom (n - 1) : ℕ) : ℤ)
        - 2 * ((n * (n - 1) * Nat.centralBinom (n - 2) : ℕ) : ℤ)
      = ((2 * Nat.centralBinom (n - 2) * (n ^ 2 + 6 * n - 12) : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  have e3 : (m + 2) ^ 2 + 6 * (m + 2) - 12 = m ^ 2 + 10 * m + 4 :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [e1, e2, e3]
  have h2 : ((m : ℤ) + 1) * (Nat.centralBinom (m + 1) : ℤ)
      = 2 * (2 * (m : ℤ) + 1) * (Nat.centralBinom m : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  push_cast
  linear_combination ((m : ℤ) + 6) * h2

theorem thirty_two (hn : 2 ≤ n) :
    (2*n).choose n * (2*n) ^ 2 ≤ 32 * (2 * Nat.centralBinom (n - 2) * (n ^ 2 + 6 * n - 12)) := by
  have hd := dim_relation hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  have e3 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  have e4 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  have e5 : (m + 2) ^ 2 + 6 * (m + 2) - 12 = m ^ 2 + 10 * m + 4 :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [e1, e2, e3, e4] at hd
  rw [e2, e5]
  have key : (m + 2) * (2 * m + 3) * (2 * m + 1) ≤ 4 * (m + 1) * (m ^ 2 + 10 * m + 4) := by
    nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2)]
  refine Nat.le_of_mul_le_mul_left (c := m + 1) ?_ (Nat.succ_pos m)
  calc (m + 1) * ((2 * (m + 2)).choose (m + 2) * (2 * (m + 2)) ^ 2)
      = 4 * (m + 2) * ((2 * (m + 2)).choose (m + 2) * ((m + 2) * (m + 1))) := by ring
    _ = 4 * (m + 2) * (4 * (2 * m + 3) * (2 * m + 1) * Nat.centralBinom m) := by rw [hd]
    _ = 16 * Nat.centralBinom m * ((m + 2) * (2 * m + 3) * (2 * m + 1)) := by ring
    _ ≤ 16 * Nat.centralBinom m * (4 * (m + 1) * (m ^ 2 + 10 * m + 4)) :=
        Nat.mul_le_mul_left _ key
    _ = (m + 1) * (32 * (2 * Nat.centralBinom m * (m ^ 2 + 10 * m + 4))) := by ring

end XXZ.Step37
