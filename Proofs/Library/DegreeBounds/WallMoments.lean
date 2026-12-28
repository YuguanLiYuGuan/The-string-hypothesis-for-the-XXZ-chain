import Mathlib
import XXZ.Step37Defs

/-! Step 37. Counting words by local patterns, and the sum of `ascBound` over all words.

* `card_words_pattern`: the number of words that contain a set `A` of sites and avoid a set `B`
  is `C(2n - |A| - |B|, n - |A|)`.
* `sum_ascBound`: `2 ∑ ascBound = (n+4)(n-1) C(2n-2, n-1)` for `n ≥ 2`.

With `q` the number of ascents of a word, `σ`, `τ` the indicators of an occupied first and last
site, `2 ascBound = q² - q + 2n (1 - σ(1-τ) - (1-σ)τ) + 2 q σ(1-τ)` (`wm_two_ascBound`). The
number of ascents is a sum of indicators over the bonds (`wm_asc`, `wm_card_ascents`), and every
sum over the words is a count of words with at most two prescribed occupied sites and at most two
prescribed empty sites (`wm_pat1`, `wm_pat2`). -/
set_option autoImplicit false
noncomputable section
open Finset
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### Words with prescribed occupied and empty sites -/

/-- The number of words that contain `A` and avoid `B`. -/
theorem card_words_pattern (A B : Finset (Fin (2*n))) (h : Disjoint A B) (hA : A.card ≤ n) :
    (univ.filter fun s : Word n => A ⊆ s.val ∧ Disjoint B s.val).card
      = (2*n - A.card - B.card).choose (n - A.card) := by
  have hAB : A ⊆ Bᶜ := by
    intro x hx
    rw [Finset.mem_compl]
    exact fun hxB => Finset.disjoint_left.mp h hx hxB
  have key := Finset.card_filter_powersetCard_subset A Bᶜ n hAB hA
  rw [Finset.card_compl, Fintype.card_fin] at key
  rw [Nat.sub_right_comm, ← key]
  refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, s.property⟩, hs.2.1⟩
    intro x hx
    rw [Finset.mem_compl]
    exact fun hxB => Finset.disjoint_left.mp hs.2.2 hxB hx
  · intro s _ t _ hst
    exact Subtype.ext hst
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
    refine ⟨⟨t, ht.1.2⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ht.2, ?_⟩
    rw [Finset.disjoint_left]
    intro x hxB hxt
    exact Finset.mem_compl.mp (ht.1.1 hxt) hxB

/-- The same count as a sum of indicators. -/
lemma wm_sum_pattern (A B : Finset (Fin (2*n))) (h : Disjoint A B) (hA : A.card ≤ n) :
    ∑ s : Word n, (if A ⊆ s.val ∧ Disjoint B s.val then (1:ℤ) else 0)
      = (((2*n - A.card - B.card).choose (n - A.card) : ℕ) : ℤ) := by
  rw [Finset.sum_boole, card_words_pattern A B h hA]

/-- One prescribed occupied site and one prescribed empty site. -/
lemma wm_pat1 (hn : 1 ≤ n) (x y : Fin (2*n)) (hxy : x ≠ y) :
    ∑ s : Word n, (if x ∈ s.val ∧ y ∉ s.val then (1:ℤ) else 0)
      = ((Nat.centralBinom (n-1) : ℕ) : ℤ) := by
  have h := wm_sum_pattern (n := n) {x} {y} (Finset.disjoint_singleton.mpr hxy)
    (by rw [Finset.card_singleton]; exact hn)
  simp only [Finset.singleton_subset_iff, Finset.disjoint_singleton_left,
    Finset.card_singleton] at h
  have e : 2*n-1-1 = 2*(n-1) := by omega
  rw [h, e, ← Nat.centralBinom_eq_two_mul_choose]

/-- Two prescribed occupied sites and two prescribed empty sites. -/
lemma wm_pat2 (hn : 2 ≤ n) (x₁ x₂ y₁ y₂ : Fin (2*n)) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (h11 : x₁ ≠ y₁) (h12 : x₁ ≠ y₂) (h21 : x₂ ≠ y₁) (h22 : x₂ ≠ y₂) :
    ∑ s : Word n, (if (x₁ ∈ s.val ∧ x₂ ∈ s.val) ∧ (y₁ ∉ s.val ∧ y₂ ∉ s.val) then (1:ℤ) else 0)
      = ((Nat.centralBinom (n-2) : ℕ) : ℤ) := by
  have hd : Disjoint ({x₁, x₂} : Finset (Fin (2*n))) {y₁, y₂} := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
    exact ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩
  have h := wm_sum_pattern (n := n) {x₁, x₂} {y₁, y₂} hd (by rw [Finset.card_pair hx]; exact hn)
  rw [Finset.card_pair hx, Finset.card_pair hy] at h
  have e : 2*n-2-2 = 2*(n-2) := by omega
  rw [e, ← Nat.centralBinom_eq_two_mul_choose] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.disjoint_insert_left,
    Finset.disjoint_singleton_left]

/-! ### The indicator of an ascent -/

/-- The indicator of an ascent at the bond `j`. -/
def wm_asc (s : Word n) (j : Fin (2*n-1)) : ℤ :=
  if left j ∉ s.val ∧ right j ∈ s.val then 1 else 0

lemma wm_card_ascents (s : Word n) :
    ((ascents s).card : ℤ) = ∑ j : Fin (2*n-1), wm_asc s j := by
  unfold wm_asc ascents
  rw [Finset.sum_boole]

lemma wm_left_val (j : Fin (2*n-1)) : (left j).val = j.val := rfl

lemma wm_right_val (j : Fin (2*n-1)) : (right j).val = j.val + 1 := rfl

lemma wm_sum_asc (hn : 1 ≤ n) (j : Fin (2*n-1)) :
    ∑ s : Word n, wm_asc s j = ((Nat.centralBinom (n-1) : ℕ) : ℤ) := by
  rw [← wm_pat1 hn (right j) (left j) (left_ne_right j).symm]
  exact Finset.sum_congr rfl fun s _ => if_congr and_comm rfl rfl

lemma wm_asc_mul_self (s : Word n) (j : Fin (2*n-1)) : wm_asc s j * wm_asc s j = wm_asc s j := by
  unfold wm_asc
  rw [ite_zero_mul_ite_zero, mul_one]
  exact if_congr and_self_iff rfl rfl

lemma wm_asc_mul_adjacent (s : Word n) (j k : Fin (2*n-1)) (h : j.val + 1 = k.val) :
    wm_asc s j * wm_asc s k = 0 := by
  have e : right j = left k := Fin.ext (by rw [wm_right_val, wm_left_val]; exact h)
  unfold wm_asc
  rw [e, ite_zero_mul_ite_zero]
  exact ite_eq_right fun hh => hh.2.1 hh.1.2

lemma wm_sum_asc_asc_far (hn : 2 ≤ n) (j k : Fin (2*n-1)) (h : j.val + 2 ≤ k.val) :
    ∑ s : Word n, wm_asc s j * wm_asc s k = ((Nat.centralBinom (n-2) : ℕ) : ℤ) := by
  rw [← wm_pat2 hn (right j) (right k) (left j) (left k)
    (Fin.ne_of_val_ne (by rw [wm_right_val, wm_right_val]; omega))
    (Fin.ne_of_val_ne (by rw [wm_left_val, wm_left_val]; omega))
    (Fin.ne_of_val_ne (by rw [wm_right_val, wm_left_val]; omega))
    (Fin.ne_of_val_ne (by rw [wm_right_val, wm_left_val]; omega))
    (Fin.ne_of_val_ne (by rw [wm_right_val, wm_left_val]; omega))
    (Fin.ne_of_val_ne (by rw [wm_right_val, wm_left_val]; omega))]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold wm_asc
  rw [ite_zero_mul_ite_zero, mul_one]
  exact if_congr (by tauto) rfl rfl

/-- The number of words with ascents at the bonds `j` and `k`. -/
lemma wm_sum_asc_asc (hn : 2 ≤ n) (j k : Fin (2*n-1)) :
    ∑ s : Word n, wm_asc s j * wm_asc s k =
      (if j = k then ((Nat.centralBinom (n-1) : ℕ) : ℤ) else 0)
        + (if j.val + 2 ≤ k.val then ((Nat.centralBinom (n-2) : ℕ) : ℤ) else 0)
        + (if k.val + 2 ≤ j.val then ((Nat.centralBinom (n-2) : ℕ) : ℤ) else 0) := by
  by_cases h0 : j = k
  · subst h0
    rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero, add_zero,
      Finset.sum_congr rfl (fun s _ => wm_asc_mul_self s j), wm_sum_asc (by omega) j]
  have h0' : j.val ≠ k.val := fun e => h0 (Fin.ext e)
  rw [ite_eq_right h0, zero_add]
  by_cases h1 : j.val + 2 ≤ k.val
  · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero, wm_sum_asc_asc_far hn j k h1]
  by_cases h2 : k.val + 2 ≤ j.val
  · rw [ite_eq_right h1, ite_eq_left h2, zero_add, Finset.sum_congr rfl (fun s _ => mul_comm _ _),
      wm_sum_asc_asc_far hn k j h2]
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h3 : j.val + 1 = k.val
  · exact wm_asc_mul_adjacent s j k h3
  · rw [mul_comm]
    exact wm_asc_mul_adjacent s k j (by omega)

/-- The number of words with an ascent at the bond `j`, the first site occupied and the last
site empty. -/
lemma wm_sum_asc_ends (hn : 2 ≤ n) (z l : Fin (2*n)) (hz : z.val = 0) (hl : l.val + 1 = 2*n)
    (j : Fin (2*n-1)) :
    ∑ s : Word n, wm_asc s j * (if z ∈ s.val ∧ l ∉ s.val then (1:ℤ) else 0) =
      if 0 < j.val ∧ j.val + 2 < 2*n then ((Nat.centralBinom (n-2) : ℕ) : ℤ) else 0 := by
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · rw [ite_eq_right (by omega)]
    have e : left j = z := Fin.ext (by rw [wm_left_val, h0, hz])
    refine Finset.sum_eq_zero fun s _ => ?_
    unfold wm_asc
    rw [e, ite_zero_mul_ite_zero]
    exact ite_eq_right fun hh => hh.1.1 hh.2.1
  by_cases h1 : j.val + 2 = 2*n
  · rw [ite_eq_right (by omega)]
    have e : right j = l := Fin.ext (by rw [wm_right_val]; omega)
    refine Finset.sum_eq_zero fun s _ => ?_
    unfold wm_asc
    rw [e, ite_zero_mul_ite_zero]
    exact ite_eq_right fun hh => hh.2.2 hh.1.2
  rw [ite_eq_left (by omega)]
  rw [← wm_pat2 hn (right j) z (left j) l
    (Fin.ne_of_val_ne (by rw [wm_right_val]; omega))
    (Fin.ne_of_val_ne (by rw [wm_left_val]; omega))
    (Fin.ne_of_val_ne (by rw [wm_right_val, wm_left_val]; omega))
    (Fin.ne_of_val_ne (by rw [wm_right_val]; omega))
    (Fin.ne_of_val_ne (by rw [wm_left_val]; omega))
    (Fin.ne_of_val_ne (by omega))]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold wm_asc
  rw [ite_zero_mul_ite_zero, mul_one]
  exact if_congr (by tauto) rfl rfl

/-! ### Sums over the bonds -/

lemma wm_sum_pred (N : ℕ) : 2 * ∑ k ∈ range N, (k - 1) = (N - 1) * (N - 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases N with _ | _ | N
    · simp
    · simp
    · have e1 : N + 1 + 1 - 1 = N + 1 := by omega
      have e2 : N + 1 + 1 - 2 = N := by omega
      have e3 : N + 1 + 1 + 1 - 1 = N + 2 := by omega
      have e4 : N + 1 + 1 + 1 - 2 = N + 1 := by omega
      rw [e1, e2, e3, e4]
      ring

/-- Ordered pairs of bonds at distance at least two, the first on the left. -/
lemma wm_far_pairs (N : ℕ) (c : ℤ) :
    2 * ∑ j : Fin N, ∑ k : Fin N, (if j.val + 2 ≤ k.val then c else 0)
      = (((N - 1) * (N - 2) : ℕ) : ℤ) * c := by
  have h1 : ∀ j : Fin N, ∑ k : Fin N, (if j.val + 2 ≤ k.val then c else 0)
      = ∑ k ∈ range N, (if j.val + 2 ≤ k then c else 0) :=
    fun j => Fin.sum_univ_eq_sum_range (fun k => if j.val + 2 ≤ k then c else 0) N
  rw [Finset.sum_congr rfl (fun j _ => h1 j),
    Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ range N, (if j + 2 ≤ k then c else 0)) N,
    Finset.sum_comm]
  have h2 : ∀ k ∈ range N, ∑ j ∈ range N, (if j + 2 ≤ k then c else 0)
      = ((k - 1 : ℕ) : ℤ) * c := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have e : (range N).filter (fun j => j + 2 ≤ k) = range (k - 1) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, ← mul_assoc, ← Nat.cast_sum]
  have h3 := wm_sum_pred N
  congr 1
  exact_mod_cast h3

/-- Ordered pairs of bonds at distance at least two. -/
lemma wm_far_pairs_both (N : ℕ) (c : ℤ) :
    ∑ j : Fin N, ∑ k : Fin N, (if j.val + 2 ≤ k.val then c else 0)
      + ∑ j : Fin N, ∑ k : Fin N, (if k.val + 2 ≤ j.val then c else 0)
      = (((N - 1) * (N - 2) : ℕ) : ℤ) * c := by
  have e : ∑ j : Fin N, ∑ k : Fin N, (if k.val + 2 ≤ j.val then c else 0)
      = ∑ j : Fin N, ∑ k : Fin N, (if j.val + 2 ≤ k.val then c else 0) := Finset.sum_comm
  rw [e, ← two_mul]
  exact wm_far_pairs N c

/-- The bonds that touch neither end of the chain. -/
lemma wm_interior (n : ℕ) (c : ℤ) :
    ∑ j : Fin (2*n-1), (if 0 < j.val ∧ j.val + 2 < 2*n then c else 0)
      = ((2*n-3 : ℕ) : ℤ) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if 0 < j ∧ j + 2 < 2*n then c else 0) (2*n-1),
    ← Finset.sum_filter]
  have e : (range (2*n-1)).filter (fun j => 0 < j ∧ j + 2 < 2*n) = Ico 1 (2*n-2) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have e2 : 2*n-2-1 = 2*n-3 := by omega
  rw [e, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, e2]

/-! ### Moments of the number of ascents -/

/-- The sum of the number of ascents. -/
lemma wm_sum_card (hn : 1 ≤ n) :
    ∑ s : Word n, ((ascents s).card : ℤ)
      = ((2*n-1 : ℕ) : ℤ) * ((Nat.centralBinom (n-1) : ℕ) : ℤ) := by
  calc ∑ s : Word n, ((ascents s).card : ℤ)
      = ∑ s : Word n, ∑ j : Fin (2*n-1), wm_asc s j :=
        Finset.sum_congr rfl fun s _ => wm_card_ascents s
    _ = ∑ j : Fin (2*n-1), ∑ s : Word n, wm_asc s j := Finset.sum_comm
    _ = ∑ _j : Fin (2*n-1), ((Nat.centralBinom (n-1) : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun j _ => wm_sum_asc hn j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The sum of the squares of the number of ascents. -/
lemma wm_sum_card_sq (hn : 2 ≤ n) :
    ∑ s : Word n, ((ascents s).card : ℤ)^2
      = ((2*n-1 : ℕ) : ℤ) * ((Nat.centralBinom (n-1) : ℕ) : ℤ)
        + (((2*n-1-1) * (2*n-1-2) : ℕ) : ℤ) * ((Nat.centralBinom (n-2) : ℕ) : ℤ) := by
  calc ∑ s : Word n, ((ascents s).card : ℤ)^2
      = ∑ s : Word n, ∑ j : Fin (2*n-1), ∑ k : Fin (2*n-1), wm_asc s j * wm_asc s k := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [wm_card_ascents, sq, Finset.sum_mul_sum]
    _ = ∑ j : Fin (2*n-1), ∑ s : Word n, ∑ k : Fin (2*n-1), wm_asc s j * wm_asc s k :=
        Finset.sum_comm
    _ = ∑ j : Fin (2*n-1), ∑ k : Fin (2*n-1), ∑ s : Word n, wm_asc s j * wm_asc s k :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j : Fin (2*n-1), ∑ k : Fin (2*n-1),
          ((if j = k then ((Nat.centralBinom (n-1) : ℕ) : ℤ) else 0)
            + (if j.val + 2 ≤ k.val then ((Nat.centralBinom (n-2) : ℕ) : ℤ) else 0)
            + (if k.val + 2 ≤ j.val then ((Nat.centralBinom (n-2) : ℕ) : ℤ) else 0)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => wm_sum_asc_asc hn j k
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [add_assoc, wm_far_pairs_both]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The sum of the number of ascents over the words with the first site occupied and the last
site empty. -/
lemma wm_sum_card_ends (hn : 2 ≤ n) (z l : Fin (2*n)) (hz : z.val = 0) (hl : l.val + 1 = 2*n) :
    ∑ s : Word n, ((ascents s).card : ℤ) * (if z ∈ s.val ∧ l ∉ s.val then (1:ℤ) else 0)
      = ((2*n-3 : ℕ) : ℤ) * ((Nat.centralBinom (n-2) : ℕ) : ℤ) := by
  calc ∑ s : Word n, ((ascents s).card : ℤ) * (if z ∈ s.val ∧ l ∉ s.val then (1:ℤ) else 0)
      = ∑ s : Word n, ∑ j : Fin (2*n-1),
          wm_asc s j * (if z ∈ s.val ∧ l ∉ s.val then (1:ℤ) else 0) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [wm_card_ascents, Finset.sum_mul]
    _ = ∑ j : Fin (2*n-1), ∑ s : Word n,
          wm_asc s j * (if z ∈ s.val ∧ l ∉ s.val then (1:ℤ) else 0) := Finset.sum_comm
    _ = ∑ j : Fin (2*n-1),
          (if 0 < j.val ∧ j.val + 2 < 2*n then ((Nat.centralBinom (n-2) : ℕ) : ℤ) else 0) :=
        Finset.sum_congr rfl fun j _ => wm_sum_asc_ends hn z l hz hl j
    _ = _ := wm_interior n _

/-! ### The sum of `ascBound` -/

/-- `2 ascBound` in terms of the number of ascents and of the two end sites; `z` is the first
site and `l` the last one. -/
lemma wm_two_ascBound (s : Word n) (z l : Fin (2*n)) (hz : z.val = 0) (hl : l.val + 1 = 2*n) :
    2 * ascBound s = ((ascents s).card : ℤ)^2 - ((ascents s).card : ℤ)
      + 2 * (n : ℤ) * (1 - (if z ∈ s.val ∧ l ∉ s.val then (1:ℤ) else 0)
          - (if l ∈ s.val ∧ z ∉ s.val then (1:ℤ) else 0))
      + 2 * (((ascents s).card : ℤ) * (if z ∈ s.val ∧ l ∉ s.val then (1:ℤ) else 0)) := by
  have hs : startOcc s ↔ z ∈ s.val := by
    unfold startOcc
    constructor
    · rintro ⟨a, ha, h0⟩
      have e : a = z := Fin.ext (h0.trans hz.symm)
      rw [← e]
      exact ha
    · exact fun h => ⟨z, h, hz⟩
  have he : endOcc s ↔ l ∈ s.val := by
    unfold endOcc
    constructor
    · rintro ⟨a, ha, h0⟩
      have e : a = l := Fin.ext (by omega)
      rw [← e]
      exact ha
    · exact fun h => ⟨l, h, hl⟩
  have hq : (2:ℤ) * (((ascents s).card * ((ascents s).card + 1) / 2 : ℕ) : ℤ)
      = ((ascents s).card : ℤ) * (((ascents s).card : ℤ) + 1) := by
    have := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (ascents s).card)
    exact_mod_cast this
  unfold ascBound
  rw [if_congr (iff_congr hs he) rfl rfl, if_congr (and_congr (not_congr hs) he) rfl rfl]
  by_cases h1 : z ∈ s.val <;> by_cases h2 : l ∈ s.val <;>
    simp only [h1, h2, iff_self, iff_true, iff_false, not_true_eq_false, not_false_eq_true,
      and_true, and_false, ite_true, ite_false] <;>
    linear_combination hq

/-- Twice the sum of `ascBound` over all words. -/
theorem sum_ascBound (hn : 2 ≤ n) :
    2 * ∑ s : Word n, ascBound s = (((n + 4) * (n - 1) * Nat.centralBinom (n - 1) : ℕ) : ℤ) := by
  have hpos : 0 < 2*n := by omega
  have hlast : 2*n-1 < 2*n := by omega
  have hzl : (⟨0, hpos⟩ : Fin (2*n)) ≠ ⟨2*n-1, hlast⟩ :=
    Fin.ne_of_val_ne (by show 0 ≠ 2*n-1; omega)
  have hl : (⟨2*n-1, hlast⟩ : Fin (2*n)).val + 1 = 2*n := by show 2*n-1+1 = 2*n; omega
  have hD : ∑ _s : Word n, (1:ℤ) = (((2*n).choose n : ℕ) : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, XXZ.sector_card]
  have h1 := wm_pat1 (by omega : 1 ≤ n) _ _ hzl
  have h2 := wm_pat1 (by omega : 1 ≤ n) _ _ hzl.symm
  have hq := wm_sum_card (n := n) (by omega)
  have hq2 := wm_sum_card_sq hn
  have hq1 := wm_sum_card_ends hn ⟨0, hpos⟩ ⟨2*n-1, hlast⟩ rfl hl
  rw [Finset.mul_sum,
    Finset.sum_congr rfl (fun s _ => wm_two_ascBound s ⟨0, hpos⟩ ⟨2*n-1, hlast⟩ rfl hl)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hD, h1, h2, hq, hq2, hq1]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  have e3 : 2*(m+2) - 1 - 1 = 2*m+2 := by omega
  have e4 : 2*(m+2) - 1 - 2 = 2*m+1 := by omega
  have e5 : 2*(m+2) - 3 = 2*m+1 := by omega
  rw [e1, e2, e3, e4, e5, ← Nat.centralBinom_eq_two_mul_choose]
  have r1 : (m + 1) * Nat.centralBinom (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m :=
    Nat.succ_mul_centralBinom_succ m
  have r2 : (m + 2) * Nat.centralBinom (m + 2)
      = 2 * (2 * (m + 1) + 1) * Nat.centralBinom (m + 1) := Nat.succ_mul_centralBinom_succ (m + 1)
  have r1' : ((m:ℤ) + 1) * (Nat.centralBinom (m + 1) : ℤ)
      = 2 * (2 * (m:ℤ) + 1) * (Nat.centralBinom m : ℤ) := by exact_mod_cast r1
  have r2' : ((m:ℤ) + 2) * (Nat.centralBinom (m + 2) : ℤ)
      = 2 * (2 * ((m:ℤ) + 1) + 1) * (Nat.centralBinom (m + 1) : ℤ) := by exact_mod_cast r2
  push_cast
  linear_combination (-((m:ℤ) + 2)) * r1' + 2 * r2'

end XXZ.Step37
