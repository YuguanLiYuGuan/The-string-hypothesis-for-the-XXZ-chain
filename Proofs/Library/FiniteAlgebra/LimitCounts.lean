import XXZ.PhaseThreeLimitAverage
import XXZ.PhaseThreeLimitOrder
import XXZ.PhaseThreeCountTwo
import XXZ.PhaseThreeCountThree

/-! Consequences for the explicit combinatorial counts. The conclusions
for s = 2 and s = 3 use the previously verified solutions of
the triangular system. Their interpretation for the physical spectrum
requires a separate identification of the groups. -/

noncomputable section
open Finset Real Filter
open scoped Topology
namespace XXZ.PhaseThreeCount

theorem Rows.zero_group {n s : ℕ} {t : ℕ → ℕ} (hs : 0 < s) (h : Rows n s t) :
    (s : ℝ) * t 0 = ∑ j ∈ range s, (2 + 2*cos (angle s π j))^n := by
  have he : 2 + 2*cos π = 0 := by rw [cos_pi]; ring
  simpa [he,zero_pow_eq,mul_ite] using h.average hs π

/-- The first moment with each solution counted with its branch multiplicity. -/
theorem mean_limit (s : ℕ) (hs : 0 < s) (t : ℕ → ℕ → ℕ)
    (ht : ∀ᶠ n in atTop, Rows n s (t n)) :
    Tendsto (fun n => (∑ k ∈ range (n/s+1),
      (t n k : ℝ) * ((2*k).choose k : ℝ) * k) / (n * n.centralBinom : ℝ))
      atTop (𝓝 (1 / (s : ℝ)^2)) := by
  refine (momentSum_limit s hs).congr' ?_
  filter_upwards [ht] with n hn
  apply congrArg (fun x : ℝ => x / (n * n.centralBinom : ℝ))
  simpa [momentSum] using congrArg (fun z : ℤ => (z : ℝ)) hn.first_moment.symm

theorem Two.total_limit :
    Tendsto (fun n => (2 : ℝ) * (∑ k ∈ range (n/2+1), (Two.count n k : ℝ)) /
      (4 * cos (π / 6) ^ 2)^n) atTop (𝓝 1) := by
  simpa only [Nat.cast_ofNat, show (3 : ℝ)*2=6 by norm_num] using
    XXZ.PhaseThreeCount.total_limit 2 (by decide) Two.count (Eventually.of_forall Two.rows)

theorem Three.total_limit :
    Tendsto (fun n => (3 : ℝ) * (∑ k ∈ range (n/3+1), (Three.count n k : ℝ)) /
      (4 * cos (π / 9) ^ 2)^n) atTop (𝓝 1) := by
  simpa only [Nat.cast_ofNat, show (3 : ℝ)*3=9 by norm_num] using
    XXZ.PhaseThreeCount.total_limit 3 (by decide) Three.count
      ((eventually_gt_atTop 0).mono (fun n => Three.rows n))

theorem Two.mean_limit :
    Tendsto (fun n => (∑ k ∈ range (n/2+1),
      (Two.count n k : ℝ) * ((2*k).choose k : ℝ) * k) / (n * n.centralBinom : ℝ))
      atTop (𝓝 (1 / (4 : ℝ))) := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ)^2=4 by norm_num] using
    XXZ.PhaseThreeCount.mean_limit 2 (by decide) Two.count (Eventually.of_forall Two.rows)

theorem Three.mean_limit :
    Tendsto (fun n => (∑ k ∈ range (n/3+1),
      (Three.count n k : ℝ) * ((2*k).choose k : ℝ) * k) / (n * n.centralBinom : ℝ))
      atTop (𝓝 (1 / (9 : ℝ))) := by
  simpa only [Nat.cast_ofNat, show (3 : ℝ)^2=9 by norm_num] using
    XXZ.PhaseThreeCount.mean_limit 3 (by decide) Three.count
      ((eventually_gt_atTop 0).mono (fun n => Three.rows n))

end XXZ.PhaseThreeCount
