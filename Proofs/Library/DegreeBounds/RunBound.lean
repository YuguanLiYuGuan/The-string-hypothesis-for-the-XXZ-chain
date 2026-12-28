import Mathlib
import XXZ.Step37Defs

/-! Step 37. The sum of the occupied positions of a word is bounded below in terms of its
ascents and its two end sites: `asc_bound`.

An inversion pair of a word is a pair (empty site, occupied site) with the empty site on the
left. The sum of the occupied positions is the number of inversion pairs plus `n(n-1)/2`
(`run_posSum`). Three families of inversion pairs are exhibited:

* `run_A`: the left site of an ascent with the right site of the same or a later ascent;
  there are `q(q+1)/2` of them, `q` the number of ascents (`run_card_A`);
* `run_B`: an empty site which is not the left site of an ascent, with the last site when the
  last site is occupied; there are `n - q` of them (`run_card_B`);
* `run_C`: the first site, when it is empty, with an occupied site which is not the right site of
  an ascent; there are `n - q` of them (`run_card_C`).

The first family is disjoint from each of the other two. -/
noncomputable section
open Finset
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### Pairs in a finite linearly ordered set -/

/-- A finite linearly ordered set with `k` elements has `k(k-1)/2` pairs `x < y`. -/
lemma run_sum_card_lt {α : Type*} [LinearOrder α] (t : Finset α) :
    ∑ y ∈ t, (t.filter fun x => x < y).card = t.card * (t.card - 1) / 2 := by
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert a t ha ih =>
    have hat : a ∉ t := fun h => lt_irrefl a (ha a h)
    have h1 : (insert a t).filter (fun x => x < a) = t := by
      ext x
      rw [mem_filter, mem_insert]
      constructor
      · rintro ⟨hx | hx, hlt⟩
        · exact absurd hlt (hx ▸ lt_irrefl a)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, ha x hx⟩
    have h2 : ∀ y ∈ t, ((insert a t).filter fun x => x < y).card =
        (t.filter fun x => x < y).card := by
      intro y hy
      refine congrArg Finset.card ?_
      ext x
      rw [mem_filter, mem_filter, mem_insert]
      constructor
      · rintro ⟨hx | hx, hlt⟩
        · exact absurd (hx ▸ hlt) (lt_asymm (ha y hy))
        · exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨Or.inr hx, hlt⟩
    rw [sum_insert hat, h1, sum_congr rfl h2, ih, card_insert_of_notMem hat, Nat.triangle_succ]
    omega

/-- A finite linearly ordered set with `k` elements has `k(k+1)/2` pairs `x ≤ y`. -/
lemma run_sum_card_le {α : Type*} [LinearOrder α] (t : Finset α) :
    ∑ y ∈ t, (t.filter fun x => x ≤ y).card = t.card * (t.card + 1) / 2 := by
  have h : ∀ y ∈ t, (t.filter fun x => x ≤ y).card = (t.filter fun x => x < y).card + 1 := by
    intro y hy
    have e : (t.filter fun x => x ≤ y) = insert y (t.filter fun x => x < y) := by
      ext x
      rw [mem_filter, mem_insert, mem_filter]
      constructor
      · rintro ⟨hx, hle⟩
        rcases eq_or_lt_of_le hle with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      · rintro (hx | ⟨hx, hlt⟩)
        · exact ⟨hx ▸ hy, hx.le⟩
        · exact ⟨hx, hlt.le⟩
    rw [e, card_insert_of_notMem]
    intro hmem
    exact lt_irrefl y (mem_filter.mp hmem).2
  have h3 := Nat.triangle_succ t.card
  rw [Nat.add_sub_cancel, Nat.mul_comm (t.card + 1) t.card] at h3
  rw [sum_congr rfl h, sum_add_distrib, run_sum_card_lt, sum_const, smul_eq_mul, mul_one, h3]

/-! ### Inversion pairs -/

/-- The inversion pairs of a word: an empty site to the left of an occupied site. -/
def run_inv (s : Word n) : Finset (Fin (2*n) × Fin (2*n)) :=
  (univ ×ˢ s.val).filter fun p => p.1 ∉ s.val ∧ p.1 < p.2

lemma run_mem_inv (s : Word n) (e o : Fin (2*n)) :
    (e, o) ∈ run_inv s ↔ e ∉ s.val ∧ o ∈ s.val ∧ e < o := by
  unfold run_inv
  rw [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨_, ho⟩, he, hlt⟩
    exact ⟨he, ho, hlt⟩
  · rintro ⟨he, ho, hlt⟩
    exact ⟨⟨mem_univ _, ho⟩, he, hlt⟩

/-- The sum of the occupied positions is the number of inversion pairs plus `n(n-1)/2`. -/
theorem run_posSum (s : Word n) : posSum s = (run_inv s).card + n * (n - 1) / 2 := by
  have h1 : (run_inv s).card =
      ∑ o ∈ s.val, (univ.filter fun e : Fin (2*n) => e ∉ s.val ∧ e < o).card := by
    unfold run_inv
    rw [card_filter, sum_product_right]
    refine sum_congr rfl fun o _ => ?_
    rw [card_filter]
  have h2 : ∑ o ∈ s.val, (s.val.filter fun x => x < o).card = n * (n - 1) / 2 := by
    rw [run_sum_card_lt, s.property]
  rw [h1, ← h2, ← sum_add_distrib]
  unfold posSum
  refine sum_congr rfl fun o _ => ?_
  have e1 : (univ.filter fun e : Fin (2*n) => e ∉ s.val ∧ e < o) =
      (Iio o).filter fun x => ¬ x ∈ s.val := by
    ext x
    rw [mem_filter, mem_filter, mem_Iio]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨mem_univ _, h.2, h.1⟩⟩
  have e2 : (s.val.filter fun x => x < o) = (Iio o).filter fun x => x ∈ s.val := by
    ext x
    rw [mem_filter, mem_filter, mem_Iio]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have h3 := card_filter_add_card_filter_not (s := Iio o) (fun x => x ∈ s.val)
  rw [Fin.card_Iio] at h3
  rw [e1, e2]
  omega

/-! ### Ascents -/

lemma run_left_injective : Function.Injective (left (n := n)) := by
  intro a b h
  have h' : (left a).val = (left b).val := congrArg Fin.val h
  exact Fin.ext h'

lemma run_right_injective : Function.Injective (right (n := n)) := by
  intro a b h
  have h' : (right a).val = (right b).val := congrArg Fin.val h
  have h'' : a.val + 1 = b.val + 1 := h'
  exact Fin.ext (by omega)

lemma run_ascents_left (s : Word n) {j : Fin (2*n-1)} (hj : j ∈ ascents s) :
    left j ∉ s.val := by
  unfold ascents at hj
  exact (mem_filter.mp hj).2.1

lemma run_ascents_right (s : Word n) {j : Fin (2*n-1)} (hj : j ∈ ascents s) :
    right j ∈ s.val := by
  unfold ascents at hj
  exact (mem_filter.mp hj).2.2

/-- A word has at most `n` ascents. -/
lemma run_card_le (s : Word n) : (ascents s).card ≤ n := by
  have hsub : (ascents s).image right ⊆ s.val := by
    intro o ho
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ho
    exact run_ascents_right s hj
  have h := card_le_card hsub
  rw [card_image_of_injective _ run_right_injective, s.property] at h
  exact h

/-! ### Three families of inversion pairs -/

/-- The left site of an ascent with the right site of the same or a later ascent. -/
def run_A (s : Word n) : Finset (Fin (2*n) × Fin (2*n)) :=
  ((ascents s ×ˢ ascents s).filter fun p => p.1 ≤ p.2).image fun p => (left p.1, right p.2)

/-- An empty site which is not the left site of an ascent, with a fixed site `z`. -/
def run_B (s : Word n) (z : Fin (2*n)) : Finset (Fin (2*n) × Fin (2*n)) :=
  ((univ.filter fun e : Fin (2*n) => e ∉ s.val) \ (ascents s).image left).image fun e => (e, z)

/-- A fixed site `z` with an occupied site which is not the right site of an ascent. -/
def run_C (s : Word n) (z : Fin (2*n)) : Finset (Fin (2*n) × Fin (2*n)) :=
  (s.val \ (ascents s).image right).image fun o => (z, o)

lemma run_card_A (s : Word n) :
    (run_A s).card = (ascents s).card * ((ascents s).card + 1) / 2 := by
  have hinj : Function.Injective
      fun p : Fin (2*n-1) × Fin (2*n-1) => (left p.1, right p.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 : left a = left c := congrArg Prod.fst h
    have h2 : right b = right d := congrArg Prod.snd h
    rw [run_left_injective h1, run_right_injective h2]
  unfold run_A
  rw [card_image_of_injective _ hinj, card_filter, sum_product_right,
    ← run_sum_card_le (ascents s)]
  refine sum_congr rfl fun y _ => ?_
  rw [card_filter]

lemma run_card_B (s : Word n) (z : Fin (2*n)) :
    (run_B s z).card + (ascents s).card = n := by
  have hinj : Function.Injective fun e : Fin (2*n) => (e, z) :=
    fun a b h => congrArg Prod.fst h
  have hsub : (ascents s).image left ⊆ univ.filter fun e : Fin (2*n) => e ∉ s.val := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨mem_univ _, run_ascents_left s hj⟩
  have hcard : (univ.filter fun e : Fin (2*n) => e ∉ s.val).card = n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2*n))))
      (fun e => e ∈ s.val)
    have h' : (univ.filter fun e : Fin (2*n) => e ∈ s.val) = s.val := by
      ext x
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [h', s.property, card_univ, Fintype.card_fin] at h
    omega
  unfold run_B
  rw [card_image_of_injective _ hinj]
  have h := card_sdiff_add_card_eq_card hsub
  rw [card_image_of_injective _ run_left_injective, hcard] at h
  exact h

lemma run_card_C (s : Word n) (z : Fin (2*n)) :
    (run_C s z).card + (ascents s).card = n := by
  have hinj : Function.Injective fun o : Fin (2*n) => (z, o) :=
    fun a b h => congrArg Prod.snd h
  have hsub : (ascents s).image right ⊆ s.val := by
    intro o ho
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ho
    exact run_ascents_right s hj
  unfold run_C
  rw [card_image_of_injective _ hinj]
  have h := card_sdiff_add_card_eq_card hsub
  rw [card_image_of_injective _ run_right_injective, s.property] at h
  exact h

lemma run_A_subset (s : Word n) : run_A s ⊆ run_inv s := by
  intro x hx
  unfold run_A at hx
  obtain ⟨⟨j, j'⟩, hp, rfl⟩ := mem_image.mp hx
  have hp' := mem_filter.mp hp
  have hj : j ∈ ascents s := (mem_product.mp hp'.1).1
  have hj' : j' ∈ ascents s := (mem_product.mp hp'.1).2
  have hle : j.val ≤ j'.val := Fin.le_def.mp hp'.2
  refine (run_mem_inv s _ _).mpr ⟨run_ascents_left s hj, run_ascents_right s hj', ?_⟩
  show j.val < j'.val + 1
  omega

lemma run_B_subset (s : Word n) {z : Fin (2*n)} (hz : z ∈ s.val) (hlast : z.val + 1 = 2*n) :
    run_B s z ⊆ run_inv s := by
  intro x hx
  unfold run_B at hx
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  have he' : e ∉ s.val := (mem_filter.mp (mem_sdiff.mp he).1).2
  have hne : e.val ≠ z.val := fun h => he' (by rw [Fin.ext h]; exact hz)
  have hlt := e.isLt
  refine (run_mem_inv s _ _).mpr ⟨he', hz, ?_⟩
  show e.val < z.val
  omega

lemma run_C_subset (s : Word n) {z : Fin (2*n)} (hz : z ∉ s.val) (hfirst : z.val = 0) :
    run_C s z ⊆ run_inv s := by
  intro x hx
  unfold run_C at hx
  obtain ⟨o, ho, rfl⟩ := mem_image.mp hx
  have ho' : o ∈ s.val := (mem_sdiff.mp ho).1
  have hne : z.val ≠ o.val := fun h => hz (by rw [Fin.ext h]; exact ho')
  refine (run_mem_inv s _ _).mpr ⟨hz, ho', ?_⟩
  show z.val < o.val
  omega

lemma run_disjoint_A_B (s : Word n) (z : Fin (2*n)) : Disjoint (run_A s) (run_B s z) := by
  rw [disjoint_left]
  intro x hxA hxB
  unfold run_A at hxA
  unfold run_B at hxB
  obtain ⟨⟨j, j'⟩, hp, rfl⟩ := mem_image.mp hxA
  obtain ⟨e, he, heq⟩ := mem_image.mp hxB
  have h1 : e = left j := congrArg Prod.fst heq
  have hj : j ∈ ascents s := (mem_product.mp (mem_filter.mp hp).1).1
  exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨j, hj, h1.symm⟩)

lemma run_disjoint_A_C (s : Word n) (z : Fin (2*n)) : Disjoint (run_A s) (run_C s z) := by
  rw [disjoint_left]
  intro x hxA hxC
  unfold run_A at hxA
  unfold run_C at hxC
  obtain ⟨⟨j, j'⟩, hp, rfl⟩ := mem_image.mp hxA
  obtain ⟨o, ho, heq⟩ := mem_image.mp hxC
  have h1 : o = right j' := congrArg Prod.snd heq
  have hj' : j' ∈ ascents s := (mem_product.mp (mem_filter.mp hp).1).2
  exact (mem_sdiff.mp ho).2 (mem_image.mpr ⟨j', hj', h1.symm⟩)

/-! ### The number of inversion pairs -/

/-- `q` ascents give at least `q(q+1)/2` inversion pairs. -/
theorem run_bound_A (s : Word n) :
    (ascents s).card * ((ascents s).card + 1) / 2 ≤ (run_inv s).card := by
  rw [← run_card_A]
  exact card_le_card (run_A_subset s)

/-- If the last site is occupied there are `n - q` more inversion pairs. -/
theorem run_bound_B (s : Word n) (h : endOcc s) :
    (ascents s).card * ((ascents s).card + 1) / 2 + n ≤
      (run_inv s).card + (ascents s).card := by
  obtain ⟨z, hz, hlast⟩ := h
  have h1 := card_le_card (union_subset (run_A_subset s) (run_B_subset s hz hlast))
  rw [card_union_of_disjoint (run_disjoint_A_B s z), run_card_A] at h1
  have h2 := run_card_B s z
  omega

/-- If the first site is empty there are `n - q` more inversion pairs. -/
theorem run_bound_C (s : Word n) (h : ¬ startOcc s) :
    (ascents s).card * ((ascents s).card + 1) / 2 + n ≤
      (run_inv s).card + (ascents s).card := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hq : (ascents s).card ≤ n := run_card_le s
    have hq0 : (ascents s).card = 0 := by omega
    rw [hq0]
    omega
  · have hz : (⟨0, by omega⟩ : Fin (2*n)) ∉ s.val := fun hmem => h ⟨_, hmem, rfl⟩
    have h1 := card_le_card (union_subset (run_A_subset s) (run_C_subset s hz rfl))
    rw [card_union_of_disjoint (run_disjoint_A_C s _), run_card_A] at h1
    have h2 := run_card_C s (⟨0, by omega⟩ : Fin (2*n))
    omega

/-- The bound in terms of the ascents and the two end sites, for the inversion pairs. -/
theorem run_ascBound_le (s : Word n) : ascBound s ≤ ((run_inv s).card : ℤ) := by
  have hq := run_card_le s
  have hA := run_bound_A s
  unfold ascBound
  by_cases hE : endOcc s
  · by_cases hS : startOcc s
    · have hB := run_bound_B s hE
      have c1 : startOcc s ↔ endOcc s := ⟨fun _ => hE, fun _ => hS⟩
      have c2 : ¬ (¬ startOcc s ∧ endOcc s) := fun h => h.1 hS
      rw [ite_eq_left c1, ite_eq_right c2]
      omega
    · have c1 : ¬ (startOcc s ↔ endOcc s) := fun h => hS (h.mpr hE)
      have c2 : ¬ startOcc s ∧ endOcc s := ⟨hS, hE⟩
      rw [ite_eq_right c1, ite_eq_left c2]
      omega
  · by_cases hS : startOcc s
    · have c1 : ¬ (startOcc s ↔ endOcc s) := fun h => hE (h.mp hS)
      have c2 : ¬ (¬ startOcc s ∧ endOcc s) := fun h => hE h.2
      rw [ite_eq_right c1, ite_eq_right c2]
      omega
    · have hC := run_bound_C s hS
      have c1 : startOcc s ↔ endOcc s := ⟨fun h => absurd h hS, fun h => absurd h hE⟩
      have c2 : ¬ (¬ startOcc s ∧ endOcc s) := fun h => hE h.2
      rw [ite_eq_left c1, ite_eq_right c2]
      omega

/-- **The bound for the sum of the occupied positions**: with `q` ascents the sum is at least
`q(q+1)/2 + n(n-1)/2`, plus `n - q` when the two end sites are alike, minus `q` when the first
site is empty and the last one occupied. -/
theorem asc_bound (s : Word n) :
    ascBound s + (((n * (n - 1) / 2 : ℕ) : ℤ)) ≤ (posSum s : ℤ) := by
  have key := run_ascBound_le s
  rw [run_posSum, Nat.cast_add]
  omega

end XXZ.Step37
