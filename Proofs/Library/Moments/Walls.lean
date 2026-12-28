import Mathlib
import XXZ.Step34WallsHistogram
import XXZ.Step34Central

/-! The wall hypotheses in the real-axis lower bound hold in every nonempty
half-filling size. The factor 16 is uniform and need not be optimal. -/
noncomputable section
open Finset
namespace XXZ.Step33

namespace WallCount

lemma reflect_le (n w : ℕ) :
    (∑ i ∈ range n, if w = 2*n-i then (1:ℕ) else 0) ≤
    (if n ≤ w then (1:ℕ) else 0) := by
  calc
    _ ≤ ∑ i ∈ range n, if 2*n-w = i then (if n ≤ w then (1:ℕ) else 0) else 0 := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      split_ifs <;> omega
    _ ≤ _ := by
      rw [sum_ite_eq]
      split <;> omega

lemma lower_le_upper (n : ℕ) (hn : 1 ≤ n) :
    (∑ w : Word n, if domainWallCount w < n then (1:ℕ) else 0) ≤
    ∑ w : Word n, if n ≤ domainWallCount w then (1:ℕ) else 0 := by
  have hs (k : ℕ) (hk : k < n) : hist n k = hist n (2*n-k) := by
    cases n with
    | zero => omega
    | succ m => exact hist_symm m k (by omega)
  calc
    _ = ∑ i ∈ range n, hist n i := by
      unfold hist
      rw [sum_comm]
      simp only [sum_ite_eq,mem_range]
    _ = ∑ i ∈ range n, hist n (2*n-i) := sum_congr rfl (fun i hi => hs i (mem_range.mp hi))
    _ ≤ _ := by
      unfold hist
      rw [sum_comm]
      exact sum_le_sum (fun w _ => reflect_le n (domainWallCount w))

theorem half (n : ℕ) (hn : 1 ≤ n) :
    dimR n ≤ 2 * ∑ w : Word n, if n ≤ domainWallCount w then (1:ℝ) else 0 := by
  have hcard : (∑ w : Word n, if domainWallCount w < n then (1:ℕ) else 0) +
      (∑ w : Word n, if n ≤ domainWallCount w then (1:ℕ) else 0) = (2*n).choose n := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _w : Word n, (1:ℕ) := sum_congr rfl (fun w _ => by split_ifs <;> omega)
      _ = _ := by simp [Word,sector_card]
  have hc : (2*n).choose n ≤ 2 * ∑ w : Word n, if n ≤ domainWallCount w then (1:ℕ) else 0 :=
    by have := lower_le_upper n hn; omega
  unfold dimR
  exact_mod_cast hc

lemma hist_cast (n k : ℕ) :
    (∑ w : Word n, if domainWallCount w = k then (1:ℝ) else 0) = (hist n k : ℝ) := by
  simp [hist]

theorem atom (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (∑ w : Word n, if domainWallCount w = k then (1:ℝ) else 0) ≤
    16 * dimR n / Real.sqrt (2 * (n : ℝ)) := by
  rw [hist_cast]
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero =>
      rw [hist_zero, Nat.cast_zero]
      unfold dimR
      positivity
    | succ k =>
      rw [hist_succ]
      push_cast
      simpa using wall_binomial_bound n ((k+1)/2) (k/2)

end WallCount

/-- Both histogram estimates for the physical open chain, with no analytic input. -/
theorem walls_all (n : ℕ) (hn : 1 ≤ n) :
    Walls n (16 * dimR n / Real.sqrt (2 * (n : ℝ))) :=
  ⟨WallCount.half n hn, WallCount.atom n hn⟩

end XXZ.Step33
