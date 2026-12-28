import Mathlib

/-! Step 26 arithmetic §3. Alternating half-powers in the rows with
an endpoint evaluation keep the cumulative error below the strict
quadratic gain for distinct shapes. Row i has length i.val + 1. -/
noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Anchor
variable {L : ℕ}
abbrev Shape (L : ℕ) := Fin L → ℕ

def col (m : Shape L) (i : Fin L) := ∑ j : Fin L, if i ≤ j then m j else 0
def H (m : Shape L) (j : Fin L) := ∑ i : Fin L, if j < i then col m i else 0
def mass (m : Shape L) := ∑ i : Fin L, col m i
def energy (m : Shape L) : ℤ := ∑ i, (col m i : ℤ)^2

def before (S : Finset (Fin L)) (j : Fin L) := S.filter (· < j)
def drift (S : Finset (Fin L)) (j : Fin L) : ℤ :=
  if j ∈ S then 1-2*((before S j).card%2:ℕ) else 0
def pad (m : Shape L) (S : Finset (Fin L)) (j : Fin L) :=
  2*m j - if j ∈ S then (before S j).card%2 else 0

theorem alternating (S : Finset (Fin L)) :
    ∑ i ∈ S, drift S i = ((S.card%2:ℕ):ℤ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    let a := S.max' h
    have ha : a ∈ S := max'_mem S h
    have he : before S a = S.erase a := by
      ext i
      simp only [before,mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.2.ne,h.1⟩,fun h => ⟨h.2,lt_of_le_of_ne (le_max' S i h.2) h.1⟩⟩
    have hsum : ∑ i ∈ S.erase a, drift S i = ∑ i ∈ S.erase a, drift (S.erase a) i := by
      apply sum_congr rfl
      intro i hi
      have hia := (mem_erase.mp hi).1
      have hsi := (mem_erase.mp hi).2
      have hbefore : before S i = before (S.erase a) i := by
        ext j
        simp only [before,mem_filter,mem_erase]
        exact ⟨fun h => ⟨⟨(lt_of_lt_of_le h.2 (le_max' S i hsi)).ne,h.1⟩,h.2⟩,
          fun h => ⟨h.1.2,h.2⟩⟩
      simp [drift,hbefore,hsi,hi]
    rw [← add_sum_erase S _ ha, hsum, ih _ (erase_ssubset ha),drift,if_pos ha,he,
      card_erase_of_mem ha]
    have := card_pos.mpr h
    omega

theorem drift_prefix (S : Finset (Fin L)) (i : Fin L) :
    (∑ j : Fin L, if j < i then drift S j else 0) =
      (((before S i).card % 2:ℕ):ℤ) := by
  rw [← alternating]
  have hf : (∑ j, if j ∈ before S i then drift (before S i) j else 0) =
      ∑ j ∈ before S i, drift (before S i) j := by
    rw [← sum_filter]
    simp
  rw [← hf]
  apply sum_congr rfl
  intro j _
  by_cases hj : j < i
  · have he : before (before S i) j = before S j := by
      ext k
      simp only [before,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hj⟩,h.2⟩⟩
    have he' : j ∈ before S i ↔ j ∈ S := by simp [before,hj]
    simp only [drift,he,if_pos hj,he']
    split <;> simp_all only [ite_true,ite_false]
  simp [hj,before]

theorem pad_ge {m : Shape L} {S : Finset (Fin L)} (hs : ∀ i ∈ S, 0 < m i) (j : Fin L) :
    m j ≤ pad m S j := by
  unfold pad
  split
  · have := hs j (by assumption)
    omega
  omega

end XXZ.Step61.Fixed.Anchor

