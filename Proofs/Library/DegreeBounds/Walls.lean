import Mathlib
import XXZ.Step37Defs

/-! Step 37. Site words: hops, the rational hopping matrix, and the wall count.

* A hop on a bond exchanges its two sites when they are unlike (`wal_hop_eq_some_iff`); it is
  an involution (`wal_hop_symm`) and moves the position sum by one (`hop_posSum`).
* `hopQ` is symmetric, vanishes unless the position sum rises by at most one, and its real
  image is the hopping matrix of the earlier steps (`hopping_eq_hopQ`).
* The number of domain walls is twice the number of ascents, plus one when the first site is
  occupied, minus one when the last site is occupied (`walls_eq`); hence the least number of
  inversions `runBound` of a word with that many walls is `ascBound` (`runBound_eq`). -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### Hops -/

/-- A hop on the bond `j` is the exchange of its two sites, and exists exactly when they are
unlike. -/
lemma wal_hop_eq_some_iff {s s' : Word n} {j : Fin (2*n-1)} :
    hop s j = some s' ↔ ¬(left j ∈ s.val ↔ right j ∈ s.val) ∧
      s'.val = s.val.map (Equiv.swap (left j) (right j)).toEmbedding := by
  constructor
  · intro h
    by_cases hw : (left j ∈ s.val ↔ right j ∈ s.val)
    · rw [hop_none hw] at h
      cases h
    · obtain ⟨t, ht, htval⟩ := hop_some hw
      rw [ht] at h
      have e : t = s' := Option.some.inj h
      exact ⟨hw, e ▸ htval⟩
  · rintro ⟨hw, hval⟩
    obtain ⟨t, ht, htval⟩ := hop_some hw
    rw [ht]
    exact congrArg some (Subtype.ext (htval.trans hval.symm))

/-- The two sites of a bond are unlike when a hop exists. -/
lemma wal_hop_unlike {s s' : Word n} {j : Fin (2*n-1)} (h : hop s j = some s') :
    ¬(left j ∈ s.val ↔ right j ∈ s.val) := (wal_hop_eq_some_iff.mp h).1

/-- Hops are reversible, on the same bond. -/
lemma wal_hop_symm {s s' : Word n} {j : Fin (2*n-1)} (h : hop s j = some s') :
    hop s' j = some s := by
  obtain ⟨hw, hval⟩ := wal_hop_eq_some_iff.mp h
  have hl : left j ∈ s'.val ↔ right j ∈ s.val := by
    rw [hval, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
  have hr : right j ∈ s'.val ↔ left j ∈ s.val := by
    rw [hval, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
  refine wal_hop_eq_some_iff.mpr ⟨?_, ?_⟩
  · rw [hl, hr]
    exact fun h' => hw h'.symm
  · ext x
    rw [hval, Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_swap,
      Equiv.swap_apply_self]

lemma wal_hop_symm_iff {s s' : Word n} {j : Fin (2*n-1)} :
    hop s j = some s' ↔ hop s' j = some s := ⟨wal_hop_symm, wal_hop_symm⟩

/-- A particle hopping to the right raises the position sum by one. -/
lemma wal_posSum_hop_right {s s' : Word n} {j : Fin (2*n-1)} (h : hop s j = some s')
    (hl : left j ∈ s.val) : posSum s' = posSum s + 1 := by
  obtain ⟨hw, hval⟩ := wal_hop_eq_some_iff.mp h
  have hr : right j ∉ s.val := fun hr => hw (iff_of_true hl hr)
  rw [map_swap_eq_insert s.val hl hr] at hval
  have h1 : ∑ a ∈ insert (right j) (s.val.erase (left j)), a.val =
      (right j).val + ∑ a ∈ s.val.erase (left j), a.val :=
    sum_insert (fun hmem => hr (mem_of_mem_erase hmem))
  have h2 : (left j).val + ∑ a ∈ s.val.erase (left j), a.val = ∑ a ∈ s.val, a.val :=
    add_sum_erase s.val (fun a => a.val) hl
  have hlv : (left j).val = j.val := rfl
  have hrv : (right j).val = j.val + 1 := rfl
  unfold posSum
  rw [hval, h1]
  omega

/-- A particle hopping to the left lowers the position sum by one. -/
lemma wal_posSum_hop_left {s s' : Word n} {j : Fin (2*n-1)} (h : hop s j = some s')
    (hr : right j ∈ s.val) : posSum s' + 1 = posSum s := by
  obtain ⟨hw, hval⟩ := wal_hop_eq_some_iff.mp h
  have hl : left j ∉ s.val := fun hl => hw (iff_of_true hl hr)
  rw [Equiv.swap_comm, map_swap_eq_insert s.val hr hl] at hval
  have h1 : ∑ a ∈ insert (left j) (s.val.erase (right j)), a.val =
      (left j).val + ∑ a ∈ s.val.erase (right j), a.val :=
    sum_insert (fun hmem => hl (mem_of_mem_erase hmem))
  have h2 : (right j).val + ∑ a ∈ s.val.erase (right j), a.val = ∑ a ∈ s.val, a.val :=
    add_sum_erase s.val (fun a => a.val) hr
  have hlv : (left j).val = j.val := rfl
  have hrv : (right j).val = j.val + 1 := rfl
  unfold posSum
  rw [hval, h1]
  omega

/-- **A hop moves the position sum by one.** -/
theorem hop_posSum {s s' : Word n} {j : Fin (2*n-1)} (h : hop s j = some s') :
    posSum s' = posSum s + 1 ∨ posSum s' + 1 = posSum s := by
  by_cases hl : left j ∈ s.val
  · exact Or.inl (wal_posSum_hop_right h hl)
  · have hr : right j ∈ s.val := by
      by_contra hr
      exact wal_hop_unlike h (iff_of_false hl hr)
    exact Or.inr (wal_posSum_hop_left h hr)

/-! ### The rational hopping matrix -/

lemma wal_hopQ_apply (s s' : Word n) :
    hopQ n s s' = -((univ.filter fun j : Fin (2*n-1) => hop s j = some s').card : ℚ) := rfl

/-- A nonzero entry of `hopQ` comes from a hop. -/
lemma wal_hopQ_ne_zero_iff {s s' : Word n} :
    hopQ n s s' ≠ 0 ↔ ∃ j : Fin (2*n-1), hop s j = some s' := by
  rw [wal_hopQ_apply]
  constructor
  · intro h
    by_contra hne
    apply h
    have he : (univ.filter fun j : Fin (2*n-1) => hop s j = some s') = ∅ := by
      rw [filter_eq_empty_iff]
      intro j _ hj
      exact hne ⟨j, hj⟩
    rw [he]
    simp
  · rintro ⟨j, hj⟩ h0
    have hmem : j ∈ univ.filter fun j : Fin (2*n-1) => hop s j = some s' :=
      mem_filter.mpr ⟨mem_univ _, hj⟩
    have hpos : 0 < (univ.filter fun j : Fin (2*n-1) => hop s j = some s').card :=
      card_pos.mpr ⟨j, hmem⟩
    have hq : (0:ℚ) < ((univ.filter fun j : Fin (2*n-1) => hop s j = some s').card : ℚ) := by
      exact_mod_cast hpos
    linarith

/-- **Nonzero entries of `hopQ` raise the position sum by at most one.** -/
theorem hopQ_ne_zero {s s' : Word n} (h : hopQ n s s' ≠ 0) : posSum s' ≤ posSum s + 1 := by
  obtain ⟨j, hj⟩ := wal_hopQ_ne_zero_iff.mp h
  rcases hop_posSum hj with h1 | h1 <;> omega

/-- **`hopQ` is symmetric.** -/
theorem hopQ_symm (s s' : Word n) : hopQ n s s' = hopQ n s' s := by
  rw [wal_hopQ_apply, wal_hopQ_apply]
  have e : (univ.filter fun j : Fin (2*n-1) => hop s j = some s') =
      univ.filter fun j : Fin (2*n-1) => hop s' j = some s := by
    ext j
    rw [mem_filter, mem_filter]
    exact and_congr_right fun _ => wal_hop_symm_iff
  rw [e]

/-- **The real hopping matrix of the earlier steps is the image of `hopQ`.** -/
theorem hopping_eq_hopQ (s s' : Word n) : hopping n s s' = ((hopQ n s s' : ℚ) : ℝ) := by
  have h := hopping_mulVec (Pi.single s' (1:ℝ)) s
  have hL : (hopping n).mulVec (Pi.single s' (1:ℝ)) s = hopping n s s' := by
    rw [Matrix.mulVec_single_one]
    rfl
  have hR : ∑ j : Fin (2*n-1), (hop s j).elim 0 (Pi.single s' (1:ℝ)) =
      ((univ.filter fun j : Fin (2*n-1) => hop s j = some s').card : ℝ) := by
    rw [Finset.natCast_card_filter]
    refine sum_congr rfl fun j _ => ?_
    cases hj : hop s j with
    | none => simp
    | some t =>
      by_cases ht : t = s'
      · subst ht
        simp
      · simp [ht]
  rw [hL, hR] at h
  rw [h, wal_hopQ_apply]
  push_cast
  rfl

/-- A nonzero entry of `hopQ` moves the position sum by exactly one. -/
lemma wal_hopQ_ne_zero_posSum {s s' : Word n} (h : hopQ n s s' ≠ 0) :
    posSum s' = posSum s + 1 ∨ posSum s' + 1 = posSum s := by
  obtain ⟨j, hj⟩ := wal_hopQ_ne_zero_iff.mp h
  exact hop_posSum hj

/-- The diagonal of `hopQ` vanishes. -/
lemma wal_hopQ_diag (s : Word n) : hopQ n s s = 0 := by
  by_contra h
  rcases wal_hopQ_ne_zero_posSum h with h1 | h1 <;> omega

lemma wal_hopQ_transpose (n : ℕ) : (hopQ n).transpose = hopQ n := by
  ext s s'
  exact hopQ_symm s' s

/-- The real hopping matrix is the entrywise image of `hopQ`. -/
lemma wal_hopping_eq_map (n : ℕ) : hopping n = (hopQ n).map fun q : ℚ => (q : ℝ) := by
  ext s s'
  exact hopping_eq_hopQ s s'

/-! ### Walls, ascents and the two end sites -/

/-- Indicator of an occupied site, by its number. -/
def wal_occ (s : Word n) (k : ℕ) : ℤ := if ∃ a ∈ s.val, a.val = k then 1 else 0

lemma wal_occ_left (s : Word n) (j : Fin (2*n-1)) :
    wal_occ s j.val = if left j ∈ s.val then 1 else 0 := by
  unfold wal_occ
  have e : (∃ a ∈ s.val, a.val = j.val) ↔ left j ∈ s.val := by
    constructor
    · rintro ⟨a, ha, hav⟩
      have ea : a = left j := Fin.ext hav
      exact ea ▸ ha
    · intro h
      exact ⟨left j, h, rfl⟩
  by_cases h : left j ∈ s.val
  · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h'))]

lemma wal_occ_right (s : Word n) (j : Fin (2*n-1)) :
    wal_occ s (j.val + 1) = if right j ∈ s.val then 1 else 0 := by
  unfold wal_occ
  have e : (∃ a ∈ s.val, a.val = j.val + 1) ↔ right j ∈ s.val := by
    constructor
    · rintro ⟨a, ha, hav⟩
      have ea : a = right j := Fin.ext hav
      exact ea ▸ ha
    · intro h
      exact ⟨right j, h, rfl⟩
  by_cases h : right j ∈ s.val
  · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h'))]

lemma wal_occ_zero (s : Word n) : wal_occ s 0 = if startOcc s then 1 else 0 := by
  unfold wal_occ
  by_cases h : startOcc s
  · have h' : ∃ a ∈ s.val, a.val = 0 := h
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ ∃ a ∈ s.val, a.val = 0 := h
    rw [ite_eq_right h, ite_eq_right h']

lemma wal_occ_last (s : Word n) : wal_occ s (2*n-1) = if endOcc s then 1 else 0 := by
  unfold wal_occ
  have e : (∃ a ∈ s.val, a.val = 2*n-1) ↔ endOcc s := by
    constructor
    · rintro ⟨a, ha, hav⟩
      exact ⟨a, ha, by have := a.isLt; omega⟩
    · rintro ⟨a, ha, hav⟩
      exact ⟨a, ha, by omega⟩
  by_cases h : endOcc s
  · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h'))]

/-- One bond: a wall is twice an ascent plus the difference of the two occupations. -/
lemma wal_wall_bond (s : Word n) (j : Fin (2*n-1)) :
    ((if (left j ∈ s.val ↔ right j ∈ s.val) then 0 else 1 : ℕ) : ℤ) =
      2 * (if left j ∉ s.val ∧ right j ∈ s.val then (1:ℤ) else 0) +
        (wal_occ s j.val - wal_occ s (j.val + 1)) := by
  rw [wal_occ_left, wal_occ_right]
  by_cases ha : left j ∈ s.val <;> by_cases hb : right j ∈ s.val <;> simp [ha, hb]

lemma wal_card_ascents (s : Word n) : ((ascents s).card : ℤ) =
    ∑ j : Fin (2*n-1), if left j ∉ s.val ∧ right j ∈ s.val then (1:ℤ) else 0 := by
  unfold ascents
  exact Finset.natCast_card_filter _ _

/-- **Walls, ascents and end sites.** -/
theorem walls_eq (s : Word n) : (domainWallCount s : ℤ) =
    2 * ((ascents s).card : ℤ) + (if startOcc s then 1 else 0) - (if endOcc s then 1 else 0) := by
  have h : domainWallCount s =
      ∑ j : Fin (2*n-1), if (left j ∈ s.val ↔ right j ∈ s.val) then 0 else 1 := rfl
  have htel : ∑ j : Fin (2*n-1), (wal_occ s j.val - wal_occ s (j.val + 1)) =
      wal_occ s 0 - wal_occ s (2*n-1) := by
    have h1 := Finset.sum_range (n := 2*n-1) (fun k => wal_occ s k - wal_occ s (k+1))
    have h2 := Finset.sum_range_sub' (wal_occ s) (2*n-1)
    exact h1.symm.trans h2
  have hsum : (∑ j : Fin (2*n-1),
        ((if (left j ∈ s.val ↔ right j ∈ s.val) then 0 else 1 : ℕ) : ℤ)) =
      2 * (∑ j : Fin (2*n-1), if left j ∉ s.val ∧ right j ∈ s.val then (1:ℤ) else 0) +
        ∑ j : Fin (2*n-1), (wal_occ s j.val - wal_occ s (j.val + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => wal_wall_bond s j
  rw [h, Nat.cast_sum, hsum, htel, wal_card_ascents, wal_occ_zero, wal_occ_last]
  ring

/-- **There are at most `n` ascents.** -/
theorem card_ascents_le (s : Word n) : (ascents s).card ≤ n := by
  have h : (ascents s).card ≤ s.val.card := by
    apply Finset.card_le_card_of_injOn (fun j => right j)
    · intro j hj
      exact Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp hj)).2.2
    · intro j _ j' _ e
      have e' : (right j).val = (right j').val := congrArg Fin.val e
      have hrv : (right j).val = j.val + 1 := rfl
      have hrv' : (right j').val = j'.val + 1 := rfl
      apply Fin.ext
      omega
  rw [s.property] at h
  exact h

/-! ### The run bound -/

lemma wal_runBound_even (n q : ℕ) : runBound n (2*q) = q*(q+1)/2 + (n - q) := by
  unfold runBound
  have h1 : 2*q/2 = q := by omega
  have h2 : 2*q % 2 = 0 := by omega
  rw [h1, ite_eq_left h2]

lemma wal_runBound_odd (n q : ℕ) : runBound n (2*q+1) = q*(q+1)/2 := by
  unfold runBound
  have h1 : (2*q+1)/2 = q := by omega
  have h2 : ¬ (2*q+1) % 2 = 0 := by omega
  rw [h1, ite_eq_right h2, add_zero]

/-- **The run bound in terms of the ascents and the end sites.** -/
theorem runBound_eq (s : Word n) : (runBound n (domainWallCount s) : ℤ) = ascBound s := by
  have hw := walls_eq s
  have hq := card_ascents_le s
  unfold ascBound
  by_cases hs : startOcc s <;> by_cases he : endOcc s
  · rw [ite_eq_left hs, ite_eq_left he] at hw
    have hk : domainWallCount s = 2 * (ascents s).card := by omega
    rw [hk, wal_runBound_even, ite_eq_left (iff_of_true hs he), ite_eq_right (fun h => h.1 hs),
      Nat.cast_add, Nat.cast_sub hq]
    ring
  · rw [ite_eq_left hs, ite_eq_right he] at hw
    have hk : domainWallCount s = 2 * (ascents s).card + 1 := by omega
    rw [hk, wal_runBound_odd, ite_eq_right (fun h => he (h.mp hs)), ite_eq_right (fun h => he h.2)]
    ring
  · rw [ite_eq_right hs, ite_eq_left he] at hw
    obtain ⟨m, hm⟩ : ∃ m, (ascents s).card = m + 1 := ⟨(ascents s).card - 1, by omega⟩
    have hk : domainWallCount s = 2 * m + 1 := by omega
    have e : (m+1)*(m+1+1)/2 = m*(m+1)/2 + (m+1) := by
      have h1 : (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) := by ring
      omega
    rw [hk, wal_runBound_odd, ite_eq_right (fun h => hs (h.mpr he)), ite_eq_left ⟨hs, he⟩, hm, e,
      Nat.cast_add]
    ring
  · rw [ite_eq_right hs, ite_eq_right he] at hw
    have hk : domainWallCount s = 2 * (ascents s).card := by omega
    rw [hk, wal_runBound_even, ite_eq_left (iff_of_false hs he), ite_eq_right (fun h => he h.2),
      Nat.cast_add, Nat.cast_sub hq]
    ring

end XXZ.Step37
