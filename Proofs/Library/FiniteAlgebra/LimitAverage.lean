import XXZ.PhaseThreeLimitFilter
import Mathlib.Analysis.SpecificLimits.Basic

/-! Formula (16) and the dominant term of the average for θ = 2π/3
in step61_count.md §7. Here each group is counted once. -/

noncomputable section
open Finset Real Filter
open scoped Topology
namespace XXZ.PhaseThreeCount

theorem Rows.average {n s : ℕ} {t : ℕ → ℕ} (hs : 0 < s) (h : Rows n s t) (θ : ℝ) :
    s * (∑ k ∈ range (n/s+1), (t k : ℝ) * (2 + 2*cos θ)^k) =
      ∑ j ∈ range s, (2 + 2*cos (angle s θ j))^n := by
  rw [h.cosine]
  simp_rw [cosine_power]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_comm]
  simp_rw [← mul_sum]
  rw [frequency_sum n s hs θ (fun i => ((2*n).choose (n-i) : ℝ))]
  simp_rw [mul_left_comm (_ : ℝ) (s : ℝ) (cos _),← mul_sum]
  ring

def base (s j : ℕ) : ℝ := 2 + 2*cos (angle s (2*π/3) j)

theorem Rows.total {n s : ℕ} {t : ℕ → ℕ} (hs : 0 < s) (h : Rows n s t) :
    (s : ℝ) * (∑ k ∈ range (n/s+1), (t k : ℝ)) =
      ∑ j ∈ range s, base s j ^ n := by
  have he : 2 + 2*cos (2*π/3) = 1 := by
    rw [show 2*π/3 = 2*(π/3) by ring,cos_two_mul,cos_pi_div_three]
    norm_num
  simpa only [he,one_pow,mul_one,base] using h.average hs (2*π/3)

theorem base_zero (s : ℕ) :
    base s 0 = 4 * cos (π / (3 * s)) ^ 2 := by
  rw [base,angle,Nat.cast_zero,zero_mul,add_zero,
    show 2*π/3/(s : ℝ) = 2*(π/(3*s)) by ring, cos_two_mul]
  ring

theorem base_nonneg (s j : ℕ) : 0 ≤ base s j := by
  unfold base
  linarith [neg_one_le_cos (angle s (2*π/3) j)]

theorem base_pos {s : ℕ} (hs : 0 < s) : 0 < base s 0 := by
  rw [base_zero]
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht : π / (3 * s) < π / 2 := by
    apply div_lt_div_of_pos_left pi_pos (by norm_num)
    linarith
  have hx : 0 < π / (3 * s) := by positivity
  have hp : 0 < cos (π / (3 * s)) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht⟩
  positivity

theorem base_lt {s j : ℕ} (hj : 0 < j) (hjs : j < s) : base s j < base s 0 := by
  have hs : (0 : ℝ) < s := by exact_mod_cast hj.trans hjs
  have hj' : (j : ℝ) + 1 ≤ s := by exact_mod_cast hjs
  let x := angle s (2*π/3) 0
  let y := angle s (2*π/3) j
  have hx : 0 ≤ x := by unfold x angle; positivity
  have hxy : x < y := by
    unfold x y angle
    apply div_lt_div_of_pos_right _ hs
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact lt_add_of_pos_right _ (by positivity)
  have hy : x < 2*π-y := by
    rw [lt_sub_iff_add_lt]
    unfold x y angle
    rw [← add_div,div_lt_iff₀ hs,Nat.cast_zero]
    linarith [mul_le_mul_of_nonneg_left hj' Real.pi_pos.le,Real.pi_pos]
  have hc : cos y < cos x := by
    by_cases h : y ≤ π
    · exact cos_lt_cos_of_nonneg_of_le_pi hx h hxy
    · rw [← cos_two_pi_sub y]
      exact cos_lt_cos_of_nonneg_of_le_pi hx (by linarith) hy
  change 2 + 2*cos y < 2 + 2*cos x
  linarith

theorem total_limit (s : ℕ) (hs : 0 < s) (t : ℕ → ℕ → ℕ)
    (ht : ∀ᶠ n in atTop, Rows n s (t n)) :
    Tendsto (fun n => (s : ℝ) * (∑ k ∈ range (n/s+1), (t n k : ℝ)) /
      (4 * cos (π / (3 * s)) ^ 2)^n) atTop (𝓝 1) := by
  let f (j : ℕ) : ℝ := if j = 0 then 1 else 0
  have p := base_pos hs
  have lim : Tendsto (fun n : ℕ => ∑ j ∈ range s, (base s j / base s 0)^n)
      atTop (𝓝 (∑ j ∈ range s, f j)) := by
    apply tendsto_finsetSum
    intro j hj
    by_cases h : j = 0
    · subst j
      simp [p.ne', f]
      exact (tendsto_const_nhds (x := (1 : ℝ))).congr'
        (Eventually.of_forall fun n : ℕ => (one_pow n).symm)
    · rw [show f j = 0 by simp [f,h]]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (base_nonneg s j) p.le)
        ((div_lt_one p).mpr (base_lt (Nat.pos_of_ne_zero h) (mem_range.mp hj)))
  rw [show ∑ j ∈ range s, f j = 1 by simp [f,hs]] at lim
  refine lim.congr' ?_
  filter_upwards [ht] with n hn
  rw [hn.total hs,← base_zero,div_eq_mul_inv,sum_mul]
  simp_rw [div_pow,div_eq_mul_inv]

end XXZ.PhaseThreeCount
