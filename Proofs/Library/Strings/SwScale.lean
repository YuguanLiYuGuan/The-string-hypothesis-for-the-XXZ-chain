import StringsIX.SwDecay
/-! The same conditioning bound suffices for a centered sum
and for a product of boundary terms. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter
open scoped Topology
set_option maxHeartbeats 1150000

theorem scaled_price {x : ℕ → ℝ} {ρ a C : ℝ} {j d : ℕ}
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (ha : 0 < a)
    (hx : ∀ n, 0 ≤ x n) (h : ∀ᶠ n in atTop, ∃ q : ℝ, a ≤ q*price ρ n ∧
      q*(x n)^(j+1) ≤ C*((n:ℝ)^j*(1+Real.log n)^d)) :
    Tendsto (fun n : ℕ => x n/n) atTop (𝓝 0) := by
  have hlim := (price_decay hr hr' d).const_mul (C/a)
  rw [mul_zero] at hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,h,hlim.eventually
    (gt_mem_nhds (pow_pos hε (j+1)))] with n hn hn' hu
  obtain ⟨q,hq,hq'⟩ := hn'
  have hnn : (0:ℝ)<n := by positivity
  have hp := price_pos hr n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (hx n) hnn.le)]
  have hle : (x n/(n:ℝ))^(j+1) ≤ C/a*(price ρ n*(1+Real.log n)^d/n) := by
    have he : a*(x n)^(j+1) ≤ C*((n:ℝ)^j*(1+Real.log n)^d)*price ρ n := by
      refine le_trans (mul_le_mul_of_nonneg_right hq (pow_nonneg (hx n) (j+1))) ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hq' hp.le
    rw [div_pow,pow_succ (n:ℝ),div_mul_div_comm,div_le_div_iff₀
      (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he hnn.le]
  exact lt_of_not_ge fun h' => (hle.trans_lt hu).not_ge (pow_le_pow_left₀ hε.le h' _)

#print axioms scaled_price
end XXZ.AnnalsGibbs.Gibbs.Bond
end
