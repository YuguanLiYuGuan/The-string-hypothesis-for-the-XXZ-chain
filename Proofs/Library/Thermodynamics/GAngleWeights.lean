import XXZ.PhaseFourGAngleJump

/-! Step 69 §3. Sum the weights of the repeated subtractions at a tie. -/
noncomputable section
open Set Real Filter Finset
open scoped Topology
namespace XXZ.Step70.Angles

theorem tsum_telescope {f g F : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hF : Tendsto F atTop (𝓝 0)) (he : ∀ n, f n = g n + (F (n+1) - F n)) :
    ∑' n, f n = (∑' n, g n) - F 0 := by
  apply tendsto_nhds_unique hf.hasSum.tendsto_sum_nat
  have ht := hg.hasSum.tendsto_sum_nat.add (hF.sub_const (F 0))
  rw [zero_sub, ← sub_eq_add_neg] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [he, sum_add_distrib, sum_range_sub]

def frac (v s n : ℕ) : ℝ := 1 / ((v:ℝ) + (n+1:ℝ)*s)

def squareSeries (v s : ℕ) : ℝ := ∑' n, (frac v s n)^2

theorem summable_square {v s : ℕ} (hs : 0 < s) : Summable (fun n => (frac v s n)^2) := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))).of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), frac, div_pow, one_pow, Nat.cast_add, Nat.cast_one]
  refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  exact (le_mul_of_one_le_right (by positivity) hs').trans (le_add_of_nonneg_left (by positivity))

private def rem (v s n : ℕ) : ℝ := (frac v s n)^2 + 2 * frac v s n / s

private theorem rem_limit {v s : ℕ} (hs : 0 < s) :
    Tendsto (rem v s) atTop (𝓝 0) := by
  have ht : Tendsto (frac v s) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (v:ℝ) + (n+1:ℝ)*s) atTop atTop := by
      refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
      have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
      exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
        ((le_mul_of_one_le_right (by positivity) hs').trans (le_add_of_nonneg_left (by positivity)))
    unfold frac
    simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp h
  unfold rem
  simpa using (ht.pow 2).add ((ht.const_mul 2).div_const s)

private theorem w_step {v s : ℕ} (hs : 0 < s) (n : ℕ) :
    w (v+(n+1)*s) s = 2 * (frac v s n)^2 + (rem v s (n+1) - rem v s n) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hv : (s:ℝ) ≤ ((v+(n+1)*s : ℕ):ℝ) := by
    exact_mod_cast (show s ≤ v + (n+1)*s by rw [Nat.add_mul,one_mul]; omega)
  rw [w, max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hs' hv))]
  unfold rem frac
  push_cast
  rw [show (v:ℝ) + (n+1+1)*s = v + (n+1)*s + s by ring]
  field_simp
  ring

private theorem w_start {v s : ℕ} (hv : 0 < v) (hvs : v ≤ s) :
    w v s = rem v s 0 - 1 / (s:ℝ)^2 := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hvs' : (v:ℝ) ≤ s := by exact_mod_cast hvs
  have hs' : 0 < (s:ℝ) := hv'.trans_le hvs'
  rw [w, max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le hv' hvs'))]
  simp only [rem,frac,Nat.cast_zero,zero_add,one_mul]
  field_simp
  ring

theorem sideSum_eq {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    sideSum u v = w u v + 2 * squareSeries v (u+v) - 1 / ((u:ℝ)+v)^2 := by
  have hs : 0 < u+v := by omega
  have ha := summable_sideWeight hu hv
  have hb : Summable (fun n => sideWeight u v (n+2)) := (summable_nat_add_iff 2).mpr ha
  have he := tsum_telescope hb ((summable_square (v := v) hs).mul_left 2) (rem_limit hs)
    (fun n => w_step hs n)
  rw [tsum_mul_left] at he
  unfold sideSum squareSeries
  rw [← ha.sum_add_tsum_nat_add 2, he, sum_range_succ, sum_range_one,
    sideWeight, sideWeight, zero_mul, add_zero, w_start hv (by omega), Nat.cast_add]
  ring

theorem jump_series {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    jump u v = 2 * ((u:ℝ)+v) * J (1 / ((u:ℝ)+v)) *
      (squareSeries u (u+v) + squareSeries v (u+v)) := by
  rw [jump, sideSum_eq hu hv, sideSum_eq hv hu, add_comm v u, add_comm (v:ℝ) _]
  have h := w_pair hu hv
  linear_combination (J (1 / ((u:ℝ)+v))*((u:ℝ)+v)) * h

end XXZ.Step70.Angles
