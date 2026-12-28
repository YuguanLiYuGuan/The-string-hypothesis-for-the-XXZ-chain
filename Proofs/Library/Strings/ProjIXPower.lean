import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A continuous family of matrices, or elements of any normed
algebra, whose powers tend to zero at a single parameter value.
Take a contracting power once, without a choice of matrix norm. -/
noncomputable section
namespace XXZ.StringsIX.Projected
open Filter Finset
open scoped Topology
set_option maxHeartbeats 420000
variable {R α : Type} [NormedRing R] {l : Filter α} {b : R}

theorem joint_power {B : α → R} (hb : Tendsto B l (𝓝 b))
    (h0 : Tendsto (fun n : ℕ => b^n) atTop (𝓝 0))
    {N : α → ℕ} (hn : Tendsto N l atTop) :
    Tendsto (fun p => B p ^ N p) l (𝓝 0) := by
  have h := h0.norm
  rw [norm_zero] at h
  obtain ⟨k,hk,hlt⟩ := ((eventually_gt_atTop 0).and
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  have ht : Tendsto (fun p => N p / k) l atTop := by
    refine Tendsto.comp (g:=fun n => n/k) ?_ hn
    rw [Tendsto,map_div_atTop_eq_nat k hk]
  let M : ℝ := ∑ i ∈ range k, (‖b^i‖ + 1)
  have hm : ∀ᶠ p in l, ∀ i ∈ range k, ‖B p ^ i‖ ≤ ‖b^i‖ + 1 := by
    rw [eventually_all_finset]
    intro i _
    exact ((hb.pow i).norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun _ he => le_of_lt he
  have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp ht).mul_const M
  rw [zero_mul] at hh
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [hm,(hb.pow k).norm.eventually (gt_mem_nhds (show ‖b^k‖ < 1/2 from hlt)),
    hn.eventually (eventually_ge_atTop k)] with p hp hp' hp''
  have hq : 0 < N p / k := Nat.div_pos hp'' hk
  have hM : ‖B p ^ (N p % k)‖ ≤ M :=
    (hp _ (mem_range.mpr (Nat.mod_lt _ hk))).trans
      (single_le_sum (f:=fun i => ‖b^i‖+1) (fun _ _ => by positivity)
        (mem_range.mpr (Nat.mod_lt _ hk)))
  conv_lhs => rw [← Nat.div_add_mod (N p) k,pow_add,pow_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_pow_le' _ hq).trans
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hp') _)) hM
        (norm_nonneg _) (show 0 ≤ (1/2:ℝ) ^ (N p / k) by positivity))

variable [CompleteSpace R]

theorem invert_one (h : Tendsto (fun n : ℕ => b^n) atTop (𝓝 0)) :
    IsUnit (1-b) := by
  have hh := h.norm
  rw [norm_zero] at hh
  obtain ⟨k,hk⟩ := (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).exists
  have hi := isUnit_one_sub_of_norm_lt_one (show ‖b^k‖ < 1 from hk)
  have hc : Commute (1-b) (∑ i ∈ range k,b^i) :=
    (mul_neg_geom_sum b k).trans (geom_sum_mul_neg b k).symm
  rw [← mul_neg_geom_sum, hc.isUnit_mul_iff] at hi
  exact hi.1

#print axioms joint_power
#print axioms invert_one
end XXZ.StringsIX.Projected
end
