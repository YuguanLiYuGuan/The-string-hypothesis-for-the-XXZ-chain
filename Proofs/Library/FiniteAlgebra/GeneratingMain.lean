import XXZ.PhaseThreeGenerating
import Mathlib.Analysis.SpecificLimits.Normed

/-! Step 61 arithmetic §2, the dominant summand in (16).
The complex angle may vary with n, as long as it tends to zero. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.PhaseThreeCount

def genC (n s : ℕ) (t : ℕ → ℕ) (u : ℂ) := ∑ k ∈ range (n/s+1), (t k : ℂ) * u^k

namespace Main

def mode (s j : ℕ) (z : ℂ) := 2 + 2*Complex.cos ((z + j*(2*π:ℂ))/s)

theorem mode_zero (s : ℕ) (z : ℂ) : mode s 0 z = 2 + 2*Complex.cos (z/s) := by
  simp [mode]

theorem mode_origin (s : ℕ) : mode s 0 0 = 4 := by
  rw [mode_zero]
  norm_num

theorem mode_lt {s j : ℕ} (hj : 0 < j) (hjs : j < s) : ‖mode s j 0‖ < 4 := by
  have h : mode s j 0 = wave s j 0 := by simp [mode,wave,angle]
  rw [h,norm_wave,zero_div,cosh_zero]
  have hs : (0:ℝ) < s := by exact_mod_cast hj.trans hjs
  have ha : 0 < angle s 0 j := by unfold angle; positivity
  have hb : angle s 0 j < 2*π := by
    rw [angle,zero_add,div_lt_iff₀ hs,mul_comm (2*π)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hjs) (by positivity)
  have hc := Real.cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*π) < angle s 0 j) hb
  have hne : cos (angle s 0 j) ≠ 1 := mt hc.mp ha.ne'
  linarith [lt_of_le_of_ne (cos_le_one (angle s 0 j)) hne]

variable {s : ℕ} {θ : ℕ → ℂ}

theorem mode_limit (hθ : Tendsto θ atTop (𝓝 0)) {j : ℕ} (hjs : j < s) :
    Tendsto (fun n => (mode s j (θ n) / mode s 0 (θ n))^n)
      atTop (𝓝 (if j = 0 then 1 else 0)) := by
  have hc (k : ℕ) : Tendsto (fun n => mode s k (θ n)) atTop (𝓝 (mode s k 0)) :=
    ((show Continuous (mode s k) by unfold mode; fun_prop).tendsto 0).comp hθ
  have hnz : mode s 0 0 ≠ 0 := by rw [mode_origin]; norm_num
  by_cases h : j = 0
  · subst j
    rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hc 0).eventually_ne hnz] with n hn
    rw [div_self hn,one_pow]
  rw [ite_eq_right h]
  have hlt : ‖mode s j 0 / mode s 0 0‖ < 1 := by
    rw [norm_div,mode_origin,Complex.norm_ofNat,div_lt_one (by norm_num)]
    exact mode_lt (Nat.pos_of_ne_zero h) hjs
  obtain ⟨ρ,hl,hr⟩ := exists_between hlt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg _).trans hl.le) hr)
  filter_upwards [((hc j).div (hc 0) hnz).norm.eventually (gt_mem_nhds hl)] with n hn
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hn) _

theorem dominant (hs : 0 < s) (hθ : Tendsto θ atTop (𝓝 0)) (t : ℕ → ℕ → ℕ)
    (ht : ∀ᶠ n in atTop, Rows n s (t n)) :
    Tendsto (fun n => s * genC n s (t n) (2+2*Complex.cos (θ n)) /
      (2+2*Complex.cos (θ n/s))^n) atTop (𝓝 1) := by
  have h : Tendsto (fun n => ∑ j ∈ range s, (mode s j (θ n) / mode s 0 (θ n))^n)
      atTop (𝓝 (∑ j ∈ range s, if j = 0 then (1:ℂ) else 0)) :=
    tendsto_finsetSum _ fun j hj => mode_limit hθ (mem_range.mp hj)
  rw [sum_ite_eq', ite_eq_left (mem_range.mpr hs)] at h
  refine h.congr' ?_
  filter_upwards [ht] with n hn
  rw [genC,hn.average_complex hs]
  simp only [div_pow,mode_zero]
  simp only [mode,div_eq_mul_inv,sum_mul]

theorem normalizer (hs : 0 < s) (t : ℕ → ℕ → ℕ) (ht : ∀ᶠ n in atTop, Rows n s (t n)) :
    Tendsto (fun n => (s : ℂ) * genC n s (t n) 4 / 4^n) atTop (𝓝 1) := by
  simpa only [zero_div,Complex.cos_zero,mul_one,show (2:ℂ)+2 = 4 by norm_num]
    using dominant hs (tendsto_const_nhds (x := (0:ℂ))) t ht

theorem main_ratio (hs : 0 < s) (hθ : Tendsto θ atTop (𝓝 0)) (t : ℕ → ℕ → ℕ)
    (ht : ∀ᶠ n in atTop, Rows n s (t n)) :
    Tendsto (fun n => genC n s (t n) (2+2*Complex.cos (θ n)) / genC n s (t n) 4 /
      ((2+2*Complex.cos (θ n/s))/4)^n) atTop (𝓝 1) := by
  have h := (dominant hs hθ t ht).div (normalizer hs t ht) one_ne_zero
  rw [div_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply]
  rw [div_div_div_comm,mul_div_mul_left _ _ (show (s:ℂ) ≠ 0 by exact_mod_cast hs.ne'),div_pow]

end Main
end XXZ.PhaseThreeCount
