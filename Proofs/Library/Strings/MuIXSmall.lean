import StringsIX.TrIXConvergence

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}

def overhead (d : ℝ) := (Real.exp (-d))⁻¹ / (1-Real.exp (-4*d))

theorem Fast.small (h : Fast Z A d B) (hd : 0 < d) (ht : ‖t‖ ≤ 1/16)
    (hz : ∀ n, Real.exp (-d)^n ≤ ‖Z n t‖) (ha : ratios Z A 0 t = 0) :
    ‖value Z A t‖ ≤ B * overhead d := by
  let q := Real.exp (-4*d)
  let x := B / Real.exp (-d)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < q := Real.exp_pos _
  have hx : 0 < x := div_pos h.pos (Real.exp_pos _)
  have hs (n : ℕ) : dist (ratios Z A n t) (ratios Z A (n+1) t) ≤ x * q^n := by
    rw [dist_comm,dist_eq_norm]
    exact ratio_bound (Real.exp_pos _) (hz _) (hz _) (h.spread hd ht n)

  have hl := (h.point hd ht hz (by rw [ha,norm_zero];norm_num)).1
  refine le_of_tendsto hl.norm (Eventually.of_forall fun n => ?_)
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

#print axioms Fast.small
end XXZ.StringsIX.TraceLimit
end
