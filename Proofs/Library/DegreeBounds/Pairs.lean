import Mathlib
import XXZ.Step37Defs

/-! Step 37. Elementary structure of a word relative to a pairing.

A word is read as a set of mode labels; a pairing `p` groups the labels in pairs
`p (i, true)`, `p (i, false)` with opposite nodes. Relative to `p` a word consists of its
singles (labels whose partner is absent) and its doubles (pairs with both labels present).

* `partner` is an involution without fixed points; it reverses the sign of `node`.
* `node` is injective, nonzero, of absolute value `< 2`; its squares separate the pairs.
* `prod_word`, `sum_word`, `card_decomp`, `card_freePairs`: a word is the disjoint union of its
  singles and of the labels of its doubles.
* `group_data`, `word_ext`, `group_bij`: the words with given singles are parametrized by the
  subsets of the free pairs with the right number of elements.

Auxiliary declarations carry the prefix `pair_`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### The partner of a label -/

theorem pair_partner_apply (p : Pairing n) (i : Fin n) (c : Bool) :
    partner p (p (i, c)) = p (i, !c) := by
  simp [partner]

theorem pair_pairOf_apply (p : Pairing n) (i : Fin n) (c : Bool) : pairOf p (p (i, c)) = i := by
  simp [pairOf]

/-- Every label is one of the two labels of its pair. -/
theorem pair_apply_pairOf (p : Pairing n) (a : Fin (2*n)) :
    p (pairOf p a, (p.symm a).2) = a := by
  simp [pairOf]

theorem pair_pairOf_partner (p : Pairing n) (a : Fin (2*n)) :
    pairOf p (partner p a) = pairOf p a := by
  simp [pairOf, partner]

theorem partner_partner (p : Pairing n) (a : Fin (2*n)) : partner p (partner p a) = a := by
  simp [partner]

theorem partner_ne (p : Pairing n) (a : Fin (2*n)) : partner p a ≠ a := by
  intro h
  have h2 := congrArg (fun b => (p.symm b).2) h
  simp [partner] at h2

theorem partner_true (p : Pairing n) (i : Fin n) : partner p (p (i, true)) = p (i, false) := by
  simp [partner]

theorem partner_false (p : Pairing n) (i : Fin n) : partner p (p (i, false)) = p (i, true) := by
  simp [partner]

theorem pair_partner_injective (p : Pairing n) : Function.Injective (partner p) :=
  Function.LeftInverse.injective (partner_partner p)

/-- Two labels of the same pair are equal or partners. -/
theorem pair_eq_or_eq_partner (p : Pairing n) {a b : Fin (2*n)} (h : pairOf p a = pairOf p b) :
    b = a ∨ b = partner p a := by
  obtain ⟨⟨i, c⟩, rfl⟩ := p.surjective a
  obtain ⟨⟨j, d⟩, rfl⟩ := p.surjective b
  rw [pair_pairOf_apply, pair_pairOf_apply] at h
  subst h
  cases c <;> cases d <;> simp [pair_partner_apply]

/-! ### Nodes -/

theorem pair_number_apply (p : Pairing n) (i : Fin n) (c : Bool) :
    number p (p (i, c)) = index n i c := by
  simp [number]

/-- The node of the first label of the pair `i` is `2 cos (π (i+1) / (2n+1))`. -/
theorem pair_node_true (p : Pairing n) (i : Fin n) :
    node p (p (i, true)) = 2 * cos (angle i) := by
  rw [node, pair_number_apply, index_phase]
  simp

theorem pair_node_false (p : Pairing n) (i : Fin n) :
    node p (p (i, false)) = -(2 * cos (angle i)) := by
  rw [node, pair_number_apply, index_phase]
  simp [cos_pi_sub]

theorem node_partner (p : Pairing n) (a : Fin (2*n)) : node p (partner p a) = - node p a := by
  obtain ⟨⟨i, c⟩, rfl⟩ := p.surjective a
  cases c
  · rw [partner_false, pair_node_true, pair_node_false, neg_neg]
  · rw [partner_true, pair_node_true, pair_node_false]

theorem node_injective (p : Pairing n) : Function.Injective (node p) := by
  intro a b h
  apply value_inj p
  unfold node at h
  unfold value
  linarith

theorem node_ne_zero (p : Pairing n) (a : Fin (2*n)) : node p a ≠ 0 := by
  intro h
  have hc : cos (phase (2*n+1) (number p a)) + cos (phase (2*n+1) (number p a)) = 0 := by
    unfold node at h
    linarith
  have hs := sum_opp (number_pos p a) (number_lt p a) (number_pos p a) (number_lt p a) hc
  omega

theorem node_abs_lt (p : Pairing n) (a : Fin (2*n)) : |node p a| < 2 := by
  have hm := phase_mem (number_pos p a) (number_lt p a)
  have h1 : cos (phase (2*n+1) (number p a)) < 1 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl hm.2.le hm.1
    rwa [cos_zero] at h
  have h2 : -1 < cos (phase (2*n+1) (number p a)) := by
    have h := cos_lt_cos_of_nonneg_of_le_pi hm.1.le le_rfl hm.2
    rwa [cos_pi] at h
  unfold node
  rw [abs_lt]
  constructor <;> linarith

theorem node_sq_injective (p : Pairing n) :
    Function.Injective fun i : Fin n => (node p (p (i, true))) ^ 2 := by
  intro i j h
  have h' : node p (p (i, true)) ^ 2 = node p (p (j, true)) ^ 2 := h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h1 | h1
  · have h2 := p.injective (node_injective p h1)
    exact (Prod.mk.inj h2).1
  · rw [← node_partner, partner_true] at h1
    have h2 := p.injective (node_injective p h1)
    exact absurd (Prod.mk.inj h2).2 (by simp)

/-- The angle of the pair `i` lies in `(0, π/2)`. -/
theorem pair_angle_mem (i : Fin n) : angle i ∈ Set.Ioo 0 (π / 2) := by
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hn : (0:ℝ) < 2 * n + 1 := by positivity
  unfold angle phase
  push_cast
  constructor
  · positivity
  · rw [div_lt_div_iff₀ hn two_pos]
    nlinarith [pi_pos]

theorem pair_node_true_pos (p : Pairing n) (i : Fin n) : 0 < node p (p (i, true)) := by
  rw [pair_node_true]
  have h := pair_angle_mem i
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩
  linarith

theorem pair_node_false_neg (p : Pairing n) (i : Fin n) : node p (p (i, false)) < 0 := by
  rw [pair_node_false, ← pair_node_true p i]
  linarith [pair_node_true_pos p i]

/-- The value of a mode at the first site is positive. -/
theorem pair_lead_pos (p : Pairing n) (a : Fin (2*n)) : 0 < lead p a := by
  have hm := phase_mem (number_pos p a) (number_lt p a)
  have h1 : 0 < √(2 / ((2*n+1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < sin (((1 : ℕ) : ℝ) * phase (2*n+1) (number p a)) := by
    rw [Nat.cast_one, one_mul]
    exact sin_pos_of_mem_Ioo hm
  exact mul_pos h1 h2

/-- The two modes of a pair have the same value at the first site. -/
theorem pair_lead_partner (p : Pairing n) (a : Fin (2*n)) : lead p (partner p a) = lead p a := by
  obtain ⟨⟨i, c⟩, rfl⟩ := p.surjective a
  unfold lead wave
  cases c
  · rw [partner_false, pair_number_apply, pair_number_apply, index_phase, index_phase]
    simp [sin_pi_sub]
  · rw [partner_true, pair_number_apply, pair_number_apply, index_phase, index_phase]
    simp [sin_pi_sub]

/-! ### Singles, doubles, free pairs -/

theorem mem_singles (p : Pairing n) (w : Word n) (a : Fin (2*n)) :
    a ∈ singles p w ↔ a ∈ w.val ∧ partner p a ∉ w.val := by
  simp [singles]

theorem mem_doubles (p : Pairing n) (w : Word n) (i : Fin n) :
    i ∈ doubles p w ↔ p (i, true) ∈ w.val ∧ p (i, false) ∈ w.val := by
  simp [doubles]

theorem mem_freePairs (p : Pairing n) (w : Word n) (i : Fin n) :
    i ∈ freePairs p w ↔ (p (i, true) ∈ w.val ↔ p (i, false) ∈ w.val) := by
  simp [freePairs]

theorem doubles_subset_freePairs (p : Pairing n) (w : Word n) : doubles p w ⊆ freePairs p w := by
  intro i hi
  rw [mem_doubles] at hi
  rw [mem_freePairs]
  exact ⟨fun _ => hi.2, fun _ => hi.1⟩

theorem pair_singles_subset (p : Pairing n) (w : Word n) : singles p w ⊆ w.val :=
  Finset.filter_subset _ _

/-- Distinct singles lie in distinct pairs. -/
theorem pair_pairOf_injOn_singles (p : Pairing n) (w : Word n) :
    Set.InjOn (pairOf p) (singles p w : Set (Fin (2*n))) := by
  intro a ha b hb h
  rcases pair_eq_or_eq_partner p h with h1 | h1
  · exact h1.symm
  · exact absurd (h1 ▸ ((mem_singles p w b).mp hb).1) ((mem_singles p w a).mp ha).2

/-! ### Products and sums over the labels -/

/-- A product over all labels, taken pair by pair. -/
@[to_additive /-- A sum over all labels, taken pair by pair. -/]
theorem pair_prod_univ {M : Type*} [CommMonoid M] (p : Pairing n) (g : Fin (2*n) → M) :
    ∏ a, g a = ∏ i, (g (p (i, true)) * g (p (i, false))) := by
  rw [← Equiv.prod_comp p g, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Fintype.prod_bool _

/-- A product over a set of labels: the labels whose partner is absent, and the pairs with both
labels present. -/
@[to_additive /-- A sum over a set of labels: the labels whose partner is absent, and the pairs
with both labels present. -/]
theorem pair_prod_set {M : Type*} [CommMonoid M] (p : Pairing n) (s : Finset (Fin (2*n)))
    (f : Fin (2*n) → M) :
    ∏ a ∈ s, f a = (∏ a ∈ s.filter (fun a => partner p a ∉ s), f a) *
      ∏ i ∈ univ.filter (fun i : Fin n => p (i, true) ∈ s ∧ p (i, false) ∈ s),
        (f (p (i, true)) * f (p (i, false))) := by
  rw [← Fintype.prod_ite_mem s f, ← Fintype.prod_ite_mem (s.filter fun a => partner p a ∉ s) f,
    pair_prod_univ p, pair_prod_univ p, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : p (i, true) ∈ s <;> by_cases h2 : p (i, false) ∈ s <;>
    simp [h1, h2, partner_true, partner_false]

theorem prod_word (p : Pairing n) (w : Word n) (f : Fin (2*n) → ℝ) :
    ∏ a ∈ w.val, f a = (∏ a ∈ singles p w, f a) *
      ∏ i ∈ doubles p w, (f (p (i, true)) * f (p (i, false))) :=
  pair_prod_set p w.val f

theorem sum_word (p : Pairing n) (w : Word n) (f : Fin (2*n) → ℕ) :
    ∑ a ∈ w.val, f a = (∑ a ∈ singles p w, f a) +
      ∑ i ∈ doubles p w, (f (p (i, true)) + f (p (i, false))) :=
  pair_sum_set p w.val f

/-! ### Counting -/

/-- The number of labels of a set: the labels whose partner is absent, and two for each pair
with both labels present. -/
theorem pair_card_set (p : Pairing n) (s : Finset (Fin (2*n))) :
    s.card = (s.filter fun a => partner p a ∉ s).card +
      2 * (univ.filter fun i : Fin n => p (i, true) ∈ s ∧ p (i, false) ∈ s).card := by
  have h := pair_sum_set p s (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  omega

theorem card_decomp (p : Pairing n) (w : Word n) :
    (singles p w).card + 2 * (doubles p w).card = n := by
  have h := pair_card_set p w.val
  rw [w.property] at h
  exact h.symm

/-- Counting pairs: each pair carries a single or is free. -/
theorem pair_card_singles_add_freePairs (p : Pairing n) (w : Word n) :
    (singles p w).card + (freePairs p w).card = n := by
  have h1 : (singles p w).card = ∑ i : Fin n,
      ((if p (i, true) ∈ singles p w then 1 else 0) +
        (if p (i, false) ∈ singles p w then 1 else 0)) := by
    rw [Finset.card_eq_sum_ones, ← Fintype.sum_ite_mem (singles p w) (fun _ => 1),
      pair_sum_univ p]
  have h2 : (freePairs p w).card = ∑ i : Fin n, (if i ∈ freePairs p w then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, ← Fintype.sum_ite_mem (freePairs p w) (fun _ => 1)]
  have h3 : ∀ i : Fin n, ((if p (i, true) ∈ singles p w then 1 else 0) +
      (if p (i, false) ∈ singles p w then 1 else 0)) +
      (if i ∈ freePairs p w then 1 else 0) = 1 := by
    intro i
    by_cases h1 : p (i, true) ∈ w.val <;> by_cases h2 : p (i, false) ∈ w.val <;>
      simp [mem_singles, mem_freePairs, partner_true, partner_false, h1, h2]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h3 i]
  simp

theorem card_freePairs (p : Pairing n) (w : Word n) :
    (freePairs p w).card = 2 * (doubles p w).card := by
  have h1 := pair_card_singles_add_freePairs p w
  have h2 := card_decomp p w
  omega

/-! ### Words with given singles -/

/-- A pair is free exactly when none of its labels is a single. -/
theorem pair_mem_freePairs_iff (p : Pairing n) (w : Word n) (i : Fin n) :
    i ∈ freePairs p w ↔ p (i, true) ∉ singles p w ∧ p (i, false) ∉ singles p w := by
  rw [mem_freePairs, mem_singles, mem_singles, partner_true, partner_false]
  tauto

/-- The pair of a single is not free. -/
theorem pair_pairOf_singles (p : Pairing n) (w : Word n) {a : Fin (2*n)}
    (ha : a ∈ singles p w) : pairOf p a ∉ freePairs p w := by
  obtain ⟨⟨i, c⟩, rfl⟩ := p.surjective a
  rw [pair_pairOf_apply, pair_mem_freePairs_iff]
  cases c
  · exact fun h => h.2 ha
  · exact fun h => h.1 ha

/-- A label of a word is a single or a label of a double pair. -/
theorem pair_mem_word_iff (p : Pairing n) (w : Word n) (a : Fin (2*n)) :
    a ∈ w.val ↔ a ∈ singles p w ∨ pairOf p a ∈ doubles p w := by
  obtain ⟨⟨i, c⟩, rfl⟩ := p.surjective a
  rw [mem_singles, mem_doubles, pair_pairOf_apply]
  cases c
  · rw [partner_false]
    tauto
  · rw [partner_true]
    tauto

theorem group_data (p : Pairing n) {w w' : Word n} (h : singles p w = singles p w') :
    freePairs p w = freePairs p w' ∧ (doubles p w).card = (doubles p w').card := by
  have hf : freePairs p w = freePairs p w' := by
    ext i
    rw [pair_mem_freePairs_iff, pair_mem_freePairs_iff, h]
  refine ⟨hf, ?_⟩
  have h1 := card_freePairs p w
  have h2 := card_freePairs p w'
  rw [hf] at h1
  omega

theorem word_ext (p : Pairing n) {w w' : Word n} (hs : singles p w = singles p w')
    (hd : doubles p w = doubles p w') : w = w' := by
  apply Subtype.ext
  ext a
  rw [pair_mem_word_iff p w, pair_mem_word_iff p w', hs, hd]

/-- The doubles of a word with the singles of `q` form a subset of the free pairs of `q` with
as many elements as the doubles of `q`. -/
theorem pair_doubles_mem (p : Pairing n) {q w : Word n} (hw : singles p w = singles p q) :
    doubles p w ∈ (freePairs p q).powersetCard (doubles p q).card := by
  obtain ⟨hf, hd⟩ := group_data p hw
  rw [Finset.mem_powersetCard]
  exact ⟨hf ▸ doubles_subset_freePairs p w, hd⟩

/-- The set of labels with the singles of `q` and both labels of the pairs in `J`. -/
def pair_fill (p : Pairing n) (q : Word n) (J : Finset (Fin n)) : Finset (Fin (2*n)) :=
  univ.filter fun a => a ∈ singles p q ∨ pairOf p a ∈ J

theorem pair_mem_fill (p : Pairing n) (q : Word n) (J : Finset (Fin n)) (a : Fin (2*n)) :
    a ∈ pair_fill p q J ↔ a ∈ singles p q ∨ pairOf p a ∈ J := by
  simp [pair_fill]

theorem pair_fill_singles (p : Pairing n) (q : Word n) {J : Finset (Fin n)}
    (hJ : J ⊆ freePairs p q) :
    (pair_fill p q J).filter (fun a => partner p a ∉ pair_fill p q J) = singles p q := by
  ext a
  rw [Finset.mem_filter, pair_mem_fill, pair_mem_fill, pair_pairOf_partner]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd (Or.inr h1) h2
  · intro ha
    refine ⟨Or.inl ha, ?_⟩
    rintro (h | h)
    · exact ((mem_singles p q a).mp ha).2 ((mem_singles p q _).mp h).1
    · exact pair_pairOf_singles p q ha (hJ h)

theorem pair_fill_doubles (p : Pairing n) (q : Word n) (J : Finset (Fin n)) :
    (univ.filter fun i : Fin n =>
      p (i, true) ∈ pair_fill p q J ∧ p (i, false) ∈ pair_fill p q J) = J := by
  ext i
  rw [Finset.mem_filter, pair_mem_fill, pair_mem_fill, pair_pairOf_apply, pair_pairOf_apply]
  constructor
  · rintro ⟨-, h1, h2⟩
    by_contra hi
    have a1 := ((mem_singles p q _).mp (h1.resolve_right hi)).2
    rw [partner_true] at a1
    exact a1 ((mem_singles p q _).mp (h2.resolve_right hi)).1
  · intro hi
    exact ⟨mem_univ _, Or.inr hi, Or.inr hi⟩

theorem pair_fill_card (p : Pairing n) (q : Word n) {J : Finset (Fin n)}
    (hJ : J ∈ (freePairs p q).powersetCard (doubles p q).card) :
    (pair_fill p q J).card = n := by
  rw [Finset.mem_powersetCard] at hJ
  rw [pair_card_set p (pair_fill p q J), pair_fill_singles p q hJ.1, pair_fill_doubles p q J,
    hJ.2]
  exact card_decomp p q

/-- The word with the singles of `q` and the double pairs `J`. It is the word `q` when that set
of labels does not have `n` elements; this does not happen when `J` is a subset of the free
pairs of `q` with as many elements as the doubles of `q`. -/
def pair_groupWord (p : Pairing n) (q : Word n) (J : Finset (Fin n)) : Word n :=
  if h : (pair_fill p q J).card = n then ⟨pair_fill p q J, h⟩ else q

theorem pair_groupWord_eq (p : Pairing n) (q : Word n) {J : Finset (Fin n)}
    (hJ : J ∈ (freePairs p q).powersetCard (doubles p q).card) :
    pair_groupWord p q J = ⟨pair_fill p q J, pair_fill_card p q hJ⟩ := by
  unfold pair_groupWord
  exact dite_eq_left (pair_fill_card p q hJ)

theorem pair_groupWord_singles (p : Pairing n) (q : Word n) {J : Finset (Fin n)}
    (hJ : J ∈ (freePairs p q).powersetCard (doubles p q).card) :
    singles p (pair_groupWord p q J) = singles p q := by
  rw [pair_groupWord_eq p q hJ]
  exact pair_fill_singles p q (Finset.mem_powersetCard.mp hJ).1

theorem pair_groupWord_doubles (p : Pairing n) (q : Word n) {J : Finset (Fin n)}
    (hJ : J ∈ (freePairs p q).powersetCard (doubles p q).card) :
    doubles p (pair_groupWord p q J) = J := by
  rw [pair_groupWord_eq p q hJ]
  exact pair_fill_doubles p q J

theorem pair_groupWord_self (p : Pairing n) {q w : Word n} (hw : singles p w = singles p q) :
    pair_groupWord p q (doubles p w) = w :=
  word_ext p ((pair_groupWord_singles p q (pair_doubles_mem p hw)).trans hw.symm)
    (pair_groupWord_doubles p q (pair_doubles_mem p hw))

theorem group_bij (p : Pairing n) (q : Word n) : ∃ φ : Finset (Fin n) → Word n,
    (∀ J ∈ (freePairs p q).powersetCard (doubles p q).card,
        singles p (φ J) = singles p q ∧ doubles p (φ J) = J) ∧
    (∀ w, singles p w = singles p q →
        doubles p w ∈ (freePairs p q).powersetCard (doubles p q).card ∧ φ (doubles p w) = w) :=
  ⟨pair_groupWord p q,
    fun _ hJ => ⟨pair_groupWord_singles p q hJ, pair_groupWord_doubles p q hJ⟩,
    fun _ hw => ⟨pair_doubles_mem p hw, pair_groupWord_self p hw⟩⟩

/-- A product over the words with the singles of `q`, as a product over the subsets of the free
pairs of `q` with as many elements as the doubles of `q`. -/
@[to_additive pair_sum_group /-- A sum over the words with the singles of `q`, as a sum over the
subsets of the free pairs of `q` with as many elements as the doubles of `q`. -/]
theorem pair_prod_group {M : Type*} [CommMonoid M] (p : Pairing n) (q : Word n)
    (F : Word n → M) :
    ∏ w ∈ univ.filter (fun w : Word n => singles p w = singles p q), F w =
      ∏ J ∈ (freePairs p q).powersetCard (doubles p q).card, F (pair_groupWord p q J) := by
  refine Finset.prod_nbij' (fun w => doubles p w) (fun J => pair_groupWord p q J) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    exact pair_doubles_mem p (Finset.mem_filter.mp hw).2
  · intro J hJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pair_groupWord_singles p q hJ⟩
  · intro w hw
    exact pair_groupWord_self p (Finset.mem_filter.mp hw).2
  · intro J hJ
    exact pair_groupWord_doubles p q hJ
  · intro w hw
    rw [pair_groupWord_self p (Finset.mem_filter.mp hw).2]

/-- The number of words with the singles of `q`. -/
theorem pair_card_group (p : Pairing n) (q : Word n) :
    (univ.filter fun w : Word n => singles p w = singles p q).card =
      (2 * (doubles p q).card).choose (doubles p q).card := by
  have h := pair_sum_group p q (fun _ => 1)
  rw [← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones, Finset.card_powersetCard,
    card_freePairs] at h
  exact h

/-! ### The degrees and polynomials attached to the labels of a word -/

theorem pair_rowDeg_single (p : Pairing n) (w : Word n) {a : Fin (2*n)}
    (ha : a ∈ singles p w) : rowDeg p w a = sglRank p w a := by
  unfold rowDeg
  rw [ite_eq_right ((mem_singles p w a).mp ha).2]

theorem pair_rowDeg_true (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ doubles p w) :
    rowDeg p w (p (i, true)) = (singles p w).card + 2 * freeRank p w i := by
  unfold rowDeg
  rw [partner_true, ite_eq_left ((mem_doubles p w i).mp hi).2, pair_pairOf_apply]
  simp

theorem pair_rowDeg_false (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ doubles p w) :
    rowDeg p w (p (i, false)) = (singles p w).card + (2 * dblRank p w i + 1) := by
  unfold rowDeg
  rw [partner_false, ite_eq_left ((mem_doubles p w i).mp hi).1, pair_pairOf_apply]
  simp

/-- The total degree of a word, split into its singles and its doubles. -/
theorem pair_degSum (p : Pairing n) (w : Word n) :
    degSum p w = ∑ a ∈ singles p w, sglRank p w a +
      ∑ i ∈ doubles p w, (((singles p w).card + 2 * freeRank p w i) +
        ((singles p w).card + (2 * dblRank p w i + 1))) := by
  unfold degSum
  rw [sum_word p w (rowDeg p w)]
  congr 1
  · exact Finset.sum_congr rfl fun a ha => pair_rowDeg_single p w ha
  · exact Finset.sum_congr rfl fun i hi => by
      rw [pair_rowDeg_true p w hi, pair_rowDeg_false p w hi]

theorem pair_rowPoly_single (p : Pairing n) (w : Word n) {a : Fin (2*n)}
    (ha : a ∈ singles p w) : rowPoly p w a = X ^ sglRank p w a := by
  unfold rowPoly
  rw [ite_eq_right ((mem_singles p w a).mp ha).2, pair_rowDeg_single p w ha]

theorem pair_rowPoly_true (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ doubles p w) :
    rowPoly p w (p (i, true)) = Rpoly p w * X ^ (2 * freeRank p w i) := by
  unfold rowPoly
  rw [partner_true, ite_eq_left ((mem_doubles p w i).mp hi).2, pair_rowDeg_true p w hi,
    Nat.add_sub_cancel_left]

theorem pair_rowPoly_false (p : Pairing n) (w : Word n) {i : Fin n} (hi : i ∈ doubles p w) :
    rowPoly p w (p (i, false)) = Rpoly p w * X ^ (2 * dblRank p w i + 1) := by
  unfold rowPoly
  rw [partner_false, ite_eq_left ((mem_doubles p w i).mp hi).1, pair_rowDeg_false p w hi,
    Nat.add_sub_cancel_left]

/-- The polynomial of the singles depends only on the singles. -/
theorem pair_Rpoly_congr (p : Pairing n) {w w' : Word n} (h : singles p w = singles p w') :
    Rpoly p w = Rpoly p w' := by
  unfold Rpoly
  rw [h]

end XXZ.Step37
