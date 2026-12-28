import StringsIX.UniformSector
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Full ensemble of Section 6. There is no assumed independence
between sector and failure. Choose an exponent common to all sectors
in the density window, then average with the actual sector masses. -/
namespace XXZ.StringsIX.Ensemble
open Filter Finset
open scoped Topology
variable {α : Type*} {S : ℕ → Set α} {f : ℕ → ℕ → α → ℝ}

theorem uniform (hne : ∀ L, (S L).Nonempty)
    (h : ∀ z : ℕ → α, (∀ L, z L ∈ S L) →
        ∃ k, Tendsto (fun L => f k L (z L)) atTop (𝓝 0)) :
    ∃ k, ∀ ε > 0, ∀ᶠ L in atTop, ∀ x ∈ S L, f k L x < ε := by
  apply simultaneous (fun k ε L x => f k L x < ε) hne
  intro z hz
  obtain ⟨k,hk⟩ := h z hz
  exact ⟨k,fun ε he => hk.eventually (gt_mem_nhds he)⟩

open scoped Classical in
theorem mixture (hne : ∀ L, (S L).Nonempty)
    (hfail : ∀ k L x, f k L x ∈ Set.Icc (0:ℝ) 1)
    (A : ℕ → Finset α) (p : ℕ → α → ℝ)
    (hp : ∀ L x, 0 ≤ p L x)
    (hw : ∀ L, ∑ x ∈ A L, p L x = 1)
    (tail : Tendsto (fun L => ∑ x ∈ A L, if x ∈ S L then 0 else p L x) atTop (𝓝 0))
    (h : ∀ z : ℕ → α, (∀ L, z L ∈ S L) →
        ∃ k, Tendsto (fun L => f k L (z L)) atTop (𝓝 0)) :
    ∃ k, Tendsto (fun L => ∑ x ∈ A L, p L x * f k L x) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := uniform hne h
  use k
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hk (ε/2) (half_pos he), tail.eventually (gt_mem_nhds (half_pos he))]
    with L hL htail
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (sum_nonneg fun x _ => mul_nonneg (hp L x) (hfail k L x).1)]
  calc
    _ ≤ ∑ x ∈ A L, (p L x*(ε/2) + if x ∈ S L then 0 else p L x) := by
      apply sum_le_sum
      intro x _
      split
      · rename_i hx
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (hL x hx).le (hp L x)
      · exact le_add_of_nonneg_of_le (mul_nonneg (hp L x) (half_pos he).le)
          (mul_le_of_le_one_right (hp L x) (hfail k L x).2)
    _ < ε := by
      rw [sum_add_distrib,← sum_mul,hw,one_mul]
      exact (add_lt_add_right htail _).trans_eq (add_halves ε)

#print axioms uniform
#print axioms mixture
end XXZ.StringsIX.Ensemble
