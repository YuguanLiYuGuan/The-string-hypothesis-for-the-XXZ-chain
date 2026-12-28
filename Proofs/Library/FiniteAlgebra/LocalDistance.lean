import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Step 61, fixed angle, §2. Place a cut just before site c. If a sites
move from positions at least c to positions below c, their total displacement
is at least a². A single adjacent exchange changes the sum by at most one. -/

open Finset
namespace XXZ.Step61.Fixed

private theorem range_displacement (c : ℤ) (a : ℕ) :
    (∑ i ∈ range a, (c - 1 - i)) + (a : ℤ) ^ 2 = ∑ i ∈ range a, (c + i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, sum_range_succ, ← ih]
    push_cast
    ring

variable {α : Type}

/-- F and G record the same number of sites on opposite sides of a cut.
The coordinates may be measured from either end of the chain. -/
theorem displacement_sq {F G : Finset α} (p : α → ℤ) (hp : Function.Injective p)
    {c : ℤ} (hF : ∀ i ∈ F, p i < c) (hG : ∀ i ∈ G, c ≤ p i) (hcard : G.card = F.card) :
    (∑ i ∈ F, p i) + (F.card : ℤ) ^ 2 ≤ ∑ i ∈ G, p i := by
  have hu := Finset.sum_le_sum_range (s := F.image p) (c := c - 1) (by
    rintro _ hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact Int.le_sub_one_of_lt (hF i hi))
  have hl := Finset.sum_range_le_sum (s := G.image p) (c := c) (by
    rintro _ hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hG i hi)
  rw [sum_image hp.injOn, card_image_of_injective _ hp] at hu hl
  rw [hcard, ← range_displacement c F.card] at hl
  exact (add_le_add_left hu _).trans hl

variable [DecidableEq α]

private theorem swap_sum_le_of_le (s : Finset α) (p : α → ℤ) (a b : α)
    (hab : p a ≤ p b) (hba : p b ≤ p a + 1) :
    ∑ i ∈ s.map (Equiv.swap a b).toEmbedding, p i ≤ (∑ i ∈ s, p i) + 1 := by
  rw [sum_map]
  have hx (i : α) : p ((Equiv.swap a b).toEmbedding i) ≤ p i + if i = a then 1 else 0 := by
    by_cases hi : i = a
    · simpa [hi] using hba
    by_cases hi' : i = b
    · subst i
      simpa [hi] using hab
    simp [Equiv.swap_apply_of_ne_of_ne hi hi', hi]
  refine (sum_le_sum (fun i _ => hx i)).trans ?_
  rw [sum_add_distrib, sum_ite_eq']
  split <;> omega

theorem swap_sum_le (s : Finset α) (p : α → ℤ) (a b : α)
    (hab : p a ≤ p b + 1) (hba : p b ≤ p a + 1) :
    ∑ i ∈ s.map (Equiv.swap a b).toEmbedding, p i ≤ (∑ i ∈ s, p i) + 1 := by
  rcases le_total (p a) (p b) with h | h
  · exact swap_sum_le_of_le s p a b h hba
  · rw [Equiv.swap_comm]
    exact swap_sum_le_of_le s p b a h hab

end XXZ.Step61.Fixed
