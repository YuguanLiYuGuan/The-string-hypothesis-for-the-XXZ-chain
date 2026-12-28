import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Pairs
import XXZ.Step37Frame

/-! Step 37. The total degree summed over all words.

The conjugate of a word `w` relative to a pairing consists of the labels whose partner is not in
`w`. It has the singles and the free pairs of `w`; its doubles are the free pairs of `w` that are
not doubles of `w`. Conjugation is an involution of the words, and
`degSum p w + degSum p (conj w) = n (n - 1) + 2 b²`, where `b` is the number of doubles of `w`.

* `sum_degSum`: `∑ w, degSum p w = ∑ w, (b_w² + n (n - 1) / 2)`.

Auxiliary declarations carry the prefix `dgs_`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### The conjugate word -/

/-- The conjugate word: the labels whose partner is not in `w`. -/
def dgs_conj (p : Pairing n) (w : Word n) : Word n :=
  ⟨(w.valᶜ).map ⟨partner p, pair_partner_injective p⟩, by
    rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, w.property]
    omega⟩

theorem dgs_mem_conj (p : Pairing n) (w : Word n) (a : Fin (2*n)) :
    a ∈ (dgs_conj p w).val ↔ partner p a ∉ w.val := by
  show a ∈ (w.valᶜ).map ⟨partner p, pair_partner_injective p⟩ ↔ partner p a ∉ w.val
  rw [Finset.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    show partner p (partner p b) ∉ w.val
    rw [partner_partner]
    exact Finset.mem_compl.mp hb
  · intro h
    exact ⟨partner p a, Finset.mem_compl.mpr h, partner_partner p a⟩

/-- Conjugation is an involution. -/
theorem dgs_conj_conj (p : Pairing n) (w : Word n) : dgs_conj p (dgs_conj p w) = w := by
  apply Subtype.ext
  ext a
  rw [dgs_mem_conj, dgs_mem_conj, partner_partner, not_not]

/-- The conjugate word has the same singles. -/
theorem dgs_singles_conj (p : Pairing n) (w : Word n) :
    singles p (dgs_conj p w) = singles p w := by
  ext a
  rw [mem_singles, mem_singles, dgs_mem_conj, dgs_mem_conj, partner_partner, not_not]
  exact and_comm

/-- The conjugate word has the same free pairs. -/
theorem dgs_freePairs_conj (p : Pairing n) (w : Word n) :
    freePairs p (dgs_conj p w) = freePairs p w :=
  (group_data p (dgs_singles_conj p w)).1

/-- The conjugate word has the same number of doubles. -/
theorem dgs_card_doubles_conj (p : Pairing n) (w : Word n) :
    (doubles p (dgs_conj p w)).card = (doubles p w).card :=
  (group_data p (dgs_singles_conj p w)).2

/-- The doubles of the conjugate word are the free pairs that are not doubles. -/
theorem dgs_doubles_conj (p : Pairing n) (w : Word n) :
    doubles p (dgs_conj p w) = freePairs p w \ doubles p w := by
  ext i
  rw [Finset.mem_sdiff, mem_doubles, mem_doubles, mem_freePairs, dgs_mem_conj, dgs_mem_conj,
    partner_true, partner_false]
  tauto

/-- The ranks of the doubles of a word and of its conjugate exhaust the ranks of the free
pairs. -/
theorem dgs_sum_freeRank (p : Pairing n) (w : Word n) :
    ∑ i ∈ doubles p w, freeRank p w i +
        ∑ i ∈ doubles p (dgs_conj p w), freeRank p (dgs_conj p w) i =
      ∑ i ∈ freePairs p w, freeRank p w i := by
  rw [frm_freeRank_congr p (dgs_singles_conj p w), dgs_doubles_conj, add_comm]
  exact Finset.sum_sdiff (doubles_subset_freePairs p w)

/-! ### The total degree of a word and of its conjugate -/

/-- `x (x - 1) + x = x²` for natural numbers. -/
theorem dgs_mul_pred (x : ℕ) : x * (x - 1) + x = x * x := by
  rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self x)]

/-- The arithmetic behind `dgs_degSum_add_conj`. -/
theorem dgs_arith (n k b dw dc S1 S2 S : ℕ) (hn : k + 2 * b = n)
    (h1 : 2 * dw = k * (k - 1) + 4 * (k * b) + 2 * b ^ 2 + 4 * S1)
    (h2 : 2 * dc = k * (k - 1) + 4 * (k * b) + 2 * b ^ 2 + 4 * S2)
    (h3 : S1 + S2 = S) (h4 : 2 * S = 2 * b * (2 * b - 1)) :
    dw + dc = n * (n - 1) + 2 * b ^ 2 := by
  subst hn
  have e1 := dgs_mul_pred k
  have e2 := dgs_mul_pred (2 * b)
  have e3 := dgs_mul_pred (k + 2 * b)
  nlinarith [h1, h2, h3, h4, e1, e2, e3]

/-- A word and its conjugate: the total degrees add up to `n (n - 1) + 2 b²`. -/
theorem dgs_degSum_add_conj (p : Pairing n) (w : Word n) :
    degSum p w + degSum p (dgs_conj p w) = n * (n - 1) + 2 * (doubles p w).card ^ 2 := by
  have h1 := frm_two_mul_degSum p w
  have h2 := frm_two_mul_degSum p (dgs_conj p w)
  rw [dgs_singles_conj, dgs_card_doubles_conj] at h2
  have h4 := frm_sum_freeRank p w
  rw [card_freePairs] at h4
  exact dgs_arith n _ _ _ _ _ _ _ (card_decomp p w) h1 h2 (dgs_sum_freeRank p w) h4

/-! ### The sum over all words -/

theorem sum_degSum (p : Pairing n) :
    ∑ w : Word n, degSum p w = ∑ w : Word n, ((doubles p w).card ^ 2 + n * (n - 1) / 2) := by
  have hinv : Function.Involutive (dgs_conj p) := dgs_conj_conj p
  have h1 : ∑ w : Word n, degSum p (dgs_conj p w) = ∑ w : Word n, degSum p w :=
    Equiv.sum_comp hinv.toPerm (degSum p)
  have h2 : ∑ w : Word n, (degSum p w + degSum p (dgs_conj p w)) =
      ∑ w : Word n, 2 * ((doubles p w).card ^ 2 + n * (n - 1) / 2) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dgs_degSum_add_conj]
    obtain ⟨m, hm⟩ := Nat.even_mul_pred_self n
    omega
  rw [Finset.sum_add_distrib, h1, ← Finset.mul_sum] at h2
  omega

end XXZ.Step37
