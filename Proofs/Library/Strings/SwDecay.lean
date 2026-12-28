import AnnalsGibbs.MedianBound
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed

/-! Any strict gain at each bisection absorbs every fixed power
of the truncation length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter
open scoped Topology
set_option maxHeartbeats 1250000

def price (ρ : ℝ) (n : ℕ) : ℝ := 1 + (2*ρ)^(Nat.clog 2 n)

theorem price_pos {ρ : ℝ} (hr : 0 ≤ ρ) (n : ℕ) : 0 < price ρ n := by
  unfold price
  positivity

theorem clog_tends : Tendsto (Nat.clog 2) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop (2^b : ℕ)] with n hn
  exact le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn)

theorem clog_bounds {n : ℕ} (hn : 1 < n) :
    1 + Real.log n ≤ 2 * (Nat.clog 2 n:ℝ) ∧ (2:ℝ)^Nat.clog 2 n ≤ 2*n := by
  have h : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
  constructor
  · have ho : (1:ℝ) ≤ (Nat.clog 2 n:ℝ) := by exact_mod_cast (show 1 ≤ Nat.clog 2 n from h)
    have hj : (n:ℝ) ≤ (2:ℝ)^Nat.clog 2 n := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hj
    rw [Real.log_pow] at hl
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · have hu : 2^Nat.clog 2 n ≤ 2*n := by
      have eq : 2^Nat.clog 2 n = 2 * (2^(Nat.clog 2 n-1)) := by
        conv => lhs; rw [← Nat.sub_add_cancel h,pow_succ']
      rw [eq]
      exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 hn).le
    exact_mod_cast hu

theorem price_decay {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1) (d : ℕ) :
    Tendsto (fun n : ℕ => price ρ n * (1+Real.log n)^d / (n:ℝ)) atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one d
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp clog_tends
  have h₂ := (tendsto_pow_const_mul_const_pow_of_lt_one d hr hr').comp clog_tends
  have h := (h₁.add h₂).const_mul (2 * (2:ℝ)^d)
  rw [add_zero,mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have := Real.log_nonneg (by exact_mod_cast hn.le : (1:ℝ) ≤ n)
    have := price_pos hr n
    positivity
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  obtain ⟨hb,hc⟩ := clog_bounds hn
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' := Real.log_nonneg (by exact_mod_cast hn.le : (1:ℝ) ≤ n)
  let k := Nat.clog 2 n
  have eq : price ρ n = (2:ℝ)^k * ((1/2:ℝ)^k+ρ^k) := by
    rw [mul_add,← mul_pow,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow]
    rfl
  rw [div_le_iff₀ nn,eq]
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1/2:ℝ)^k+ρ^k))
    (pow_le_pow_left₀ (by positivity) hb d) (by positivity) (by positivity))
  simp only [Function.comp_apply,k,mul_pow]
  exact le_of_eq (by ring)

#print axioms price_decay
end XXZ.AnnalsGibbs.Gibbs.Bond
end
