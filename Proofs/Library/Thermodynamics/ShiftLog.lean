import XXZ.PhaseFourThermal
import XXZ.PhaseThreeNearWeighted

/-! The perturbation cost uses separation from nearby roots of P,
not a lower bound on P itself. -/
noncomputable section
open Filter Real Set
open scoped Topology
namespace XXZ.Step70.Shift
open Arithmetic Arithmetic.Near Step37
variable {n : ℕ} {x y ε : ℝ}

open Polynomial

private theorem logarithm {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a-b ≤ ε*b) : log a ≤ ε + log b := by
  rw [←sub_le_iff_le_add,←log_div ha.ne' hb.ne']
  exact (log_le_sub_one_of_pos (div_pos ha hb)).trans
    (by rw [sub_le_iff_le_add,div_le_iff₀ hb];linarith)

private theorem one_side
    (h : ∀ z ∈ zeros n, |x-y| ≤ ε*‖(y:ℂ)-z‖) :
    log (value n x) ≤ log (value n y) + (M n:ℝ)*ε := by
  have he (a : ℝ) (z : ℂ) (hz : z ∈ zeros n) : 0 < ‖(a:ℂ)-z‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun ha => ?_)
    apply center_ne n a
    rw [ha]
    exact ((mem_roots (show polyC (xxzPoly n) ≠ 0 from fun h =>
      center_ne n 0 (by rw [h,eval_zero]))).mp hz)
  have hs : ((zeros n).map (fun z => log ‖(x:ℂ)-z‖)).sum ≤
      ((zeros n).map (fun z => ε + log ‖(y:ℂ)-z‖)).sum := by
    refine Multiset.sum_map_le_sum_map _ _ fun z hz => logarithm (he _ z hz) (he _ z hz) ?_
    have hu := norm_sub_norm_le ((x:ℂ)-z) ((y:ℂ)-z)
    rw [sub_sub_sub_cancel_right,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hu
    exact hu.trans (h z hz)
  rw [Multiset.sum_map_add,Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,
    show (zeros n).card = M n from (card_roots_polyC _).trans (xxzPoly_degree n)] at hs
  rw [log_value, log_value n y]
  linarith

theorem perturb (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (hs : |x-y| ≤ ε*r) (hl : ε ≤ 1/2)
    (h : ∀ z ∈ zeros n, r ≤ ‖(x:ℂ)-z‖) :
    |traceValue n (x/2) - traceValue n (y/2)| ≤ 16*ε := by
  have ha (z : ℂ) (hz : z ∈ zeros n) : |x-y| ≤ 2*ε*‖(y:ℂ)-z‖ := by
    have hu := norm_sub_norm_le ((x:ℂ)-z) ((y:ℂ)-z)
    rw [sub_sub_sub_cancel_right,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hu
    have hv : r ≤ 2*‖(y:ℂ)-z‖ := by nlinarith [h z hz]
    exact hs.trans (by nlinarith)
  have hb (z : ℂ) (hz : z ∈ zeros n) : |y-x| ≤ 2*ε*‖(x:ℂ)-z‖ := by
    rw [abs_sub_comm]
    exact hs.trans (by nlinarith [h z hz])
  have hc := one_side ha
  have hd := one_side hb
  rw [traceValue,traceValue,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),
    log_div (value_pos _ _).ne' (value_pos _ _).ne',
    log_div (value_pos _ _).ne' (value_pos _ _).ne',
    ←sub_div,abs_div,abs_of_pos (W_pos n hn),div_le_iff₀ (W_pos n hn)]
  have ht := mul_le_mul_of_nonneg_right (degree_le_W n hn) hε
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end XXZ.Step70.Shift

