import XXZ.PhaseThreeLimitPole
import XXZ.PhaseThreeCountFibre
import Mathlib.Analysis.SpecificLimits.Basic

/-! Fixed denominator in step61_count.md §7 and step61_arithmetic.md §§1–2.
The integer on the right of (4) has the claimed limit without any
assumptions on the transfer spectrum. Once the branch indexing is given,
we obtain the first-moment limit for a uniformly selected branch. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace XXZ.PhaseThreeCount

/-- The integer in (4), also the right hand side of Fibres.jacobian_order. -/
def orderSum (n s : ℕ) : ℤ :=
  -2 * ((s : ℤ)-2) * ∑ r ∈ range (n/s+1), (r : ℤ) * ((2*n).choose (n-r*s) : ℤ)

theorem orderSum_real (n s : ℕ) :
    (orderSum n s : ℝ) = -2 * ((s : ℝ)-2) * momentSum n s := by
  simp [orderSum,momentSum]

theorem orderSum_error (n s : ℕ) (hn : 0 < n) (hs : 2 ≤ s) :
    |(orderSum n s : ℝ) + n * n.centralBinom * ((s : ℝ)-2) / (s : ℝ)^2| ≤
      5 * Real.sqrt n * n.centralBinom := by
  have h : 0 < s := by omega
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h' := mul_le_mul_of_nonneg_left (momentSum_error n s hn h)
    (show 0 ≤ 2 * ((s : ℝ)-2) by linarith)
  rw [orderSum_real,show -2 * ((s : ℝ)-2) * momentSum n s +
      n * n.centralBinom * ((s : ℝ)-2) / (s : ℝ)^2 =
      -(2 * ((s : ℝ)-2)) *
        (momentSum n s - n * n.centralBinom / (2 * (s : ℝ)^2)) by ring,
    abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 2 * ((s : ℝ)-2) by linarith)]
  refine h'.trans ?_
  calc
    _ ≤ 2 * (s : ℝ) * (5 * Real.sqrt n * n.centralBinom / (2 * s)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := mul_div_cancel₀ _ (by positivity)

/-- A dimension-normalized first moment. -/
theorem momentSum_limit (s : ℕ) (hs : 0 < s) :
    Tendsto (fun n : ℕ => 2 * momentSum n s / (n * n.centralBinom : ℝ))
      atTop (𝓝 (1 / (s : ℝ)^2)) := by
  have ht : Tendsto (fun n : ℕ => (5 / (s : ℝ)) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hd : (0 : ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have hr : (0 : ℝ) < Real.sqrt n := by positivity
  have hp : (0 : ℝ) < n * n.centralBinom := by positivity
  rw [Real.dist_eq,div_sub_div _ _ hp.ne' (by positivity),abs_div,
    abs_of_pos (show 0 < (n * n.centralBinom : ℝ) * (s : ℝ)^2 by positivity),div_le_iff₀ (by positivity)]
  convert momentSum_bound n s hn hs using 1
  · congr 1
    ring
  · field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]

theorem orderSum_limit (s : ℕ) (hs : 2 ≤ s) :
    Tendsto (fun n : ℕ => (orderSum n s : ℝ) / (n * n.centralBinom : ℝ))
      atTop (𝓝 (-((s : ℝ)-2) / (s : ℝ)^2)) := by
  have h := (momentSum_limit s (by omega)).const_mul (-((s : ℝ)-2))
  rw [← mul_div_assoc,mul_one] at h
  apply h.congr'
  filter_upwards with n
  rw [orderSum_real]
  ring

theorem Fibres.mean_level_limit (s : ℕ) (hs : 0 < s) (D : ∀ n, Fibres n s) :
    Tendsto (fun n : ℕ => (∑ b : (D n).branch 0, ((D n).level b : ℝ)) /
      (n * Fintype.card ((D n).branch 0) : ℝ)) atTop (𝓝 (1 / (s : ℝ)^2)) := by
  apply (momentSum_limit s hs).congr'
  filter_upwards with n
  have h := ((D n).sum_level (fun k => (k : ℤ))).trans (D n).rows.first_moment
  have e : ∑ b : (D n).branch 0, ((D n).level b : ℝ) = 2 * momentSum n s := by
    simpa [momentSum] using congrArg (fun z : ℤ => (z : ℝ)) h
  rw [e,(D n).degree 0 (Nat.zero_le _),zero_mul,Nat.sub_zero,Nat.centralBinom_eq_two_mul_choose]

end XXZ.PhaseThreeCount
