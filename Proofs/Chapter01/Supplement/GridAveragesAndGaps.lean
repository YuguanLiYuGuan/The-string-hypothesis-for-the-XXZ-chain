import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
/-! The two arrays in the opening paragraph, with k = 1,...,L.
The upper array ends *beyond* 1. Use continuity on [0,2] instead of [0,1]. -/
open Set Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace XXZ.AnnalsFinal.Grid
set_option maxHeartbeats 600000

theorem average {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1/2) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, f (((k:ℝ)+1+a)/n)) / n) atTop
      (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 2) hf.continuousOn)
    (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (2/δ))] with n hn hn'
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn2 : 2 / (n:ℝ) < δ := (div_lt_iff₀ h).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn')
  let p := fun i : ℕ => (i:ℝ) / n
  have hi (i : ℕ) : IntervalIntegrable f volume (p i) (p (i+1)) := hf.intervalIntegrable _ _
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := n) (fun i _ => hi i)
  rw [show p 0 = 0 by simp [p], show p n = 1 by exact div_self h.ne'] at he
  rw [dist_eq_norm, ← he, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ ∑ _i ∈ range n, ε/2 * ((1:ℝ) / n) := by
      refine sum_le_sum fun i hmem => ?_
      let r := ((i:ℝ)+1+a)/n
      have hit : (i:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hmem)
      have hstep : p (i+1) - p i = 1/(n:ℝ) := by simp [p, ← sub_div]
      rw [show f r / n = ∫ _t in p i..p (i+1), f r by
            rw [intervalIntegral.integral_const, hstep, smul_eq_mul]; ring,
          ← intervalIntegral.integral_sub intervalIntegrable_const (hi i),
          ← abs_of_pos (one_div_pos.mpr h), ← hstep]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le (show p i ≤ p (i+1) by linarith [one_div_pos.mpr h])] at ht
      have hti := ht.1
      have hit' := ht.2
      unfold p at hti hit'
      push_cast at hit'
      have hr : r ∈ Icc (0:ℝ) 2 := ⟨by unfold r; positivity, (div_le_iff₀ h).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])⟩
      have ht' : t ∈ Icc (0:ℝ) 2 := ⟨by exact le_trans (by positivity) hti.le,
        hit'.trans ((div_le_iff₀ h).mpr (by linarith))⟩
      have hrt : dist r t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hit'.trans
          (div_le_div_of_nonneg_right (by linarith) h.le)))]
        exact (sub_le_sub_left hti.le r).trans_lt (by
          unfold r; rw [← sub_div]; exact (div_le_div_of_nonneg_right (by linarith) h.le).trans_lt hn2)
      exact le_of_lt (by simpa [dist_eq_norm] using hd r hr t ht' hrt)
    _ = ε/2 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    _ < ε := by linarith

theorem gap {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    1 / (2*(n:ℝ)) ≤ |((i:ℝ)+1)/n - ((j:ℝ)+1+1/2)/n| := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← sub_div, abs_div, abs_of_pos h, show 1 / (2*(n:ℝ)) = 1/2/n by ring]
  apply div_le_div_of_nonneg_right _ h.le
  rcases le_or_gt i j with hij|hij
  · have ht : (i:ℝ) ≤ j := by exact_mod_cast hij
    apply le_trans _ (neg_le_abs _); linarith
  · have ht : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hij
    apply le_trans _ (le_abs_self _); linarith

#print axioms average
#print axioms gap
end XXZ.AnnalsFinal.Grid
