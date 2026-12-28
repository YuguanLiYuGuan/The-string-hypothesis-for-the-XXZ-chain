import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Central

/-! Step 69 (18) in the fixed-order regime of step 70 §1.1.
Only an exponential rate on an arbitrary fixed neighborhood is
required. The dimension loss is at most 2n+1. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace XXZ.Step70.Fusion.Band

variable {C r : ℝ} {N : ℕ}

theorem word_count (n : ℕ) :
    (2:ℝ)^(2*n) ≤ (2*n+1) * (n.centralBinom:ℝ) := by
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n

theorem exponential_rate (hr : 0≤r) (hr' : r<1) (hN : 0<N) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, N≤n → r^(2*n/N) ≤ exp ((-2*c)*n) := by
  obtain ⟨s,hs,hs'⟩ := exists_between hr'
  have hs₀ := hr.trans_lt hs
  let c := -log s/(2*N)
  have hc : 0 < c := div_pos (neg_pos.mpr (log_neg hs₀ hs')) (by positivity)
  refine ⟨c,hc,?_⟩
  intro n hn
  let k := 2*n/N
  have he : n ≤ N*k := by
    have hu := Nat.mod_add_div (2*n) N
    have ht := Nat.mod_lt (2*n) hN
    unfold k
    omega
  have hf : (n:ℝ) ≤ (N:ℝ)*k := by exact_mod_cast he
  refine (pow_le_pow_left₀ hr hs.le k).trans ?_
  rw [←exp_log hs₀,←exp_nat_mul]
  apply exp_le_exp.mpr
  have hg : log s = -2*c*N := by unfold c;field_simp
  rw [hg]
  exact (show (k:ℝ)*(-2*c*N) = -2*c*(N*k) by ring).trans_le
    (mul_le_mul_of_nonpos_left hf (by linarith))

theorem summable_factor (C : ℝ) {c : ℝ} (hc : 0<c) :
    Summable fun n : ℕ => C*(2*n+1)*exp (-c*n) := by
  have h₁ := (summable_pow_mul_exp_neg_nat_mul 1 hc).mul_left 2
  have h₂ := summable_pow_mul_exp_neg_nat_mul 0 hc
  refine ((h₁.add h₂).mul_left C).congr fun n => ?_
  simp only [pow_zero,pow_one,one_mul]
  ring

theorem absorb (hC : 0≤C) (hr : 0≤r) (hr' : r<1) (hN : 0<N) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      C * r^(2*n/N) * 2^(2*n) ≤ (n.centralBinom:ℝ) * exp (-c*n) := by
  obtain ⟨c,hc,he⟩ := exponential_rate hr hr' hN
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop N,
    (summable_factor C hc).tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn hh
  have hs := mul_le_mul_of_nonneg_right hh.le
    (show 0 ≤ (n.centralBinom:ℝ) * exp (-c*n) by positivity)
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (he n hn) hC)
    (word_count n) (by positivity) (by positivity))
  rw [one_mul] at hs
  refine le_trans (le_of_eq ?_) hs
  rw [show -2*c*(n:ℝ) = -c*n + -c*n by ring,exp_add]
  ring

theorem eventual_cost {c δ : ℝ} (hc : 0<c) (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, 2*exp (-(2*c)*n) ≤ δ * exp (-√(n:ℝ)) := by
  have hh : Tendsto (fun n : ℕ => 2*exp (-c*n)) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul,mul_zero] using
      (summable_pow_mul_exp_neg_nat_mul 0 hc).tendsto_atTop_zero.const_mul 2
  filter_upwards [hh.eventually (gt_mem_nhds hd),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (c^2)⁻¹)] with n hn hw
  have he : √(n:ℝ) ≤ c*n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have ht : (1:ℝ) ≤ c^2*n := (inv_le_iff_one_le_mul₀' (sq_pos_of_pos hc)).mp hw
    nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)]
  rw [show -(2*c)*n = -c*n + -c*n by ring,exp_add,←mul_assoc]
  exact mul_le_mul hn.le (exp_le_exp.mpr (by linarith)) (exp_pos _).le hd.le

end XXZ.Step70.Fusion.Band
end
