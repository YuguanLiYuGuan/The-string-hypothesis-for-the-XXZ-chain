import StringsIX.MuIXSmall
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}

theorem Fast.finite (h : Fast Z A d B) (hd : 0 < d) (ht : ‖t‖ ≤ 1/16)
    (hz : ∀ n, Real.exp (-d)^n ≤ ‖Z n t‖) (ha : ratios Z A 0 t = 0) (n : ℕ) :
    ‖ratios Z A n t‖ ≤ B * overhead d := by
  let q := Real.exp (-4*d)
  let x := B / Real.exp (-d)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < q := Real.exp_pos _
  have hx : 0 < x := div_pos h.pos (Real.exp_pos _)
  have hs (n : ℕ) : dist (ratios Z A n t) (ratios Z A (n+1) t) ≤ x * q^n := by
    rw [dist_comm,dist_eq_norm]
    exact ratio_bound (Real.exp_pos _) (hz _) (hz _) (h.spread hd ht n)

  have heq : B * overhead d = x/(1-q) := by unfold overhead x q; ring
  rw [heq]
  suffices ‖ratios Z A n t‖ ≤ x/(1-q)*(1-q^n) by
    exact this.trans (mul_le_of_le_one_right
      (div_nonneg hx.le (by linarith)) (sub_le_self _ (by positivity)))
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    have hm := hs n
    rw [dist_comm,dist_eq_norm] at hm
    rw [pow_succ]
    have hn := norm_sub_norm_le (ratios Z A (n+1) t) (ratios Z A n t)
    have he : x/(1-q)*(1-q) = x := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
    linarith [congrArg (fun u => u*q^n) he]

open Finset

theorem truncated {F : ℕ → ℕ → ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    {U : Set ℂ} {K : ℕ → ℝ} {m : ℕ → ℕ}
    (ho : IsOpen U) (hm : Tendsto m atTop atTop) (hs : Summable K) (hp : ∀ k, 0 ≤ K k)
    (hF : ∀ k n, DifferentiableOn ℂ (F k n) U)
    (hK : ∀ k n w, w ∈ U → ‖F k n w‖ ≤ K k)
    (hg : ∀ k w, w ∈ U → Tendsto (fun n => F k n w) atTop (𝓝 (g k w))) :
    (∀ n, DifferentiableOn ℂ (fun w => ∑ k ∈ range (m n), F k n w) U) ∧
    TendstoLocallyUniformlyOn (fun n w => ∑ k ∈ range (m n), F k n w)
      (fun w => ∑' k, g k w) atTop U := by
  have hd (n : ℕ) : DifferentiableOn ℂ (fun w => ∑ k ∈ range (m n), F k n w) U :=
    DifferentiableOn.fun_sum fun k _ => hF k n
  refine ⟨hd,(XXZ.StringsIX.locally_of_pointwise ho hd ?_ ?_).1⟩
  · intro w hw
    refine ⟨∑' k, K k,?_⟩
    filter_upwards [ho.mem_nhds hw] with v hv n
    exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hK i n v hv).trans
      (hs.sum_le_tsum _ fun _ _ => hp _))
  intro w hw
  let f (n k : ℕ) := if k < m n then F k n w else 0
  have ht (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 (g k w)) := by
    refine (hg k w hw).congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop k)] with n hn
    exact (ite_eq_left hn).symm
  have hb (n k : ℕ) : ‖f n k‖ ≤ K k := by
    unfold f
    split
    · exact hK _ _ _ hw
    simpa using hp k
  refine (tendsto_tsum_of_dominated_convergence (f:=f) hs ht
    (Eventually.of_forall hb)).congr fun n => ?_
  rw [tsum_eq_sum (f:=f n) (s:=range (m n)) (fun k hk => ite_eq_right (mt mem_range.mpr hk))]
  exact sum_congr rfl fun k hk => ite_eq_left (mem_range.mp hk)

#print axioms Fast.finite
#print axioms truncated
end XXZ.StringsIX.TraceLimit
end
