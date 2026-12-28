import XXZ.PhaseFourLaw

/-! Step 70 potential (1). Vary the centre of the logarithmic potential
when taking an upper limit. A fixed positive increment keeps the test
function continuous. -/
noncomputable section
open MeasureTheory Filter Real Set Polynomial
open scoped Topology
namespace XXZ.Step70
open Arithmetic
variable {μ : ProbabilityMeasure ℂ} {P : ℕ → ℤ[X]}

theorem roof_limit {x : ℝ} (hn : ∀ᵐ z ∂(μ : Measure ℂ), 0 < gap x z)
    (hi : Integrable (kernel x) (μ : Measure ℂ)) :
    Tendsto (fun n : ℕ => ∫ z, barrier x (-1) (1/((n:ℝ)+1)) z ∂(μ : Measure ℂ))
      atTop (𝓝 (U μ x)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖kernel x z‖ + log 3)
    (fun n => (show Measurable (barrier x (-1) (1/((n:ℝ)+1))) by
      unfold barrier gap; fun_prop).aestronglyMeasurable)
    (hi.norm.add (integrable_const _)) ?_ ?_
  · intro n
    let r := 1/((n:ℝ)+1)
    have hr : 0 < r := by unfold r; positivity
    have he : r ≤ 1 := by unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (by simp)
    filter_upwards [hn] with z hz
    let w := max r (gap x z-2*(-1)*r)
    have hw : 0 < w := lt_max_of_lt_left hr
    have hd : gap x z ≤ w := by unfold w; exact le_max_of_le_right (by linarith)
    have hl := log_le_log hz hd
    change ‖log w‖ ≤ ‖log (gap x z)‖ + _
    have hc := log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    refine ⟨by linarith [neg_le_abs (log (gap x z))],?_⟩
    rcases le_total 1 (gap x z) with h|h
    · have hu := log_le_log hw (show w ≤ gap x z*3 from max_le (by linarith) (by linarith))
      rw [log_mul hz.ne' (by norm_num)] at hu
      linarith [le_abs_self (log (gap x z))]
    · have hu := log_le_log hw (show w ≤ 3 from max_le (by linarith) (by linarith))
      linarith [abs_nonneg (log (gap x z))]
  · filter_upwards [hn] with z hz
    have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hd := ht.max ((ht.const_mul (2*(-1))).const_sub (gap x z))
    rw [mul_zero,sub_zero,max_eq_right hz.le] at hd
    exact hd.log hz.ne'

theorem moving_upper (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    {x : ℝ} {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x))
    (hn : ∀ᵐ z ∂(μ : Measure ℂ), 0 < gap x z)
    (hi : Integrable (kernel x) (μ : Measure ℂ)) {A : ℝ} (ha : U μ x < A) :
    ∀ᶠ n in atTop, potential (P n) (y n) < A := by
  obtain ⟨m,hm⟩ := ((roof_limit hn hi).eventually (gt_mem_nhds ha)).exists
  let r := 1/((m:ℝ)+1)
  have hr0 : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (by simp)
  filter_upwards [(barrier_limit d x (-1) hr0 hr1).eventually (gt_mem_nhds hm),
    hy.eventually (Metric.ball_mem_nhds _ hr0)] with i hu he
  refine lt_of_le_of_lt ?_ hu
  have hp : P i ≠ 0 := fun e => by simpa [e] using d.positive i
  rw [potential_eq hp (hr i)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Multiset.sum_map_le_sum_map
  intro z hz
  have hs : |y i-x| ≤ 1*r := by rw [one_mul,←Real.dist_eq]; exact le_of_lt he
  apply log_le_log (rootPositive (hr i) (y i) _ hz)
  exact le_max_of_le_right (by change gap (y i) (z/2) ≤ _; linarith [gap_shift hs (z/2)])

end XXZ.Step70

