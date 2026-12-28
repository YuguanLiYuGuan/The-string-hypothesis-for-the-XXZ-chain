import StringsIX.TrIXSpread
import StringsIX.LocalUniform
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}

def value (Z A : ℕ → ℂ → ℂ) (t : ℂ) := limUnder atTop (fun n => ratios Z A n t)

def major (d B : ℝ) := 1 + B / Real.exp (-d) / (1-Real.exp (-4*d))

theorem Fast.point (h : Fast Z A d B) (hd : 0 < d) (ht : ‖t‖ ≤ 1/16)
    (hz : ∀ n, Real.exp (-d)^n ≤ ‖Z n t‖) (ha : ‖ratios Z A 0 t‖ ≤ 1) :
    Tendsto (fun n => ratios Z A n t) atTop (𝓝 (value Z A t)) ∧
    ∀ n, ‖ratios Z A n t‖ ≤ major d B := by
  let q := Real.exp (-4*d)
  let x := B / Real.exp (-d)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < q := Real.exp_pos _
  have hx : 0 < x := div_pos h.pos (Real.exp_pos _)
  have hs (n : ℕ) : dist (ratios Z A n t) (ratios Z A (n+1) t) ≤ x * q^n := by
    rw [dist_comm,dist_eq_norm]
    exact ratio_bound (Real.exp_pos _) (hz _) (hz _) (h.spread hd ht n)
  obtain ⟨a,hh⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f:=fun n => ratios Z A n t) q x hq hs)
  refine ⟨by unfold value;rw [hh.limUnder_eq];exact hh,fun n => ?_⟩
  suffices ‖ratios Z A n t‖ ≤ 1+x/(1-q)*(1-q^n) by
    exact this.trans (add_le_add le_rfl (mul_le_of_le_one_right
      (div_nonneg hx.le (by linarith)) (sub_le_self _ (by positivity))))
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have hm := hs n
    rw [dist_comm,dist_eq_norm] at hm
    rw [pow_succ]
    have hn := norm_sub_norm_le (ratios Z A (n+1) t) (ratios Z A n t)
    have he : x/(1-q)*(1-q) = x := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
    linarith [congrArg (fun u => u*q^n) he]

theorem Fast.limit (h : Fast Z A d B) (hd : 0 < d) (hr : r ≤ 1/16)
    (hz : ∀ t ∈ ball (0:ℂ) r, ∀ n, Real.exp (-d)^n ≤ ‖Z n t‖)
    (ha : ∀ t, ‖ratios Z A 0 t‖ ≤ 1)
    (hs : ∀ n, Differentiable ℂ (Z n)) (hg : ∀ n, Differentiable ℂ (A n)) :
    DifferentiableOn ℂ (value Z A) (ball 0 r) ∧
    ∀ t ∈ ball (0:ℂ) r, ‖value Z A t‖ ≤ major d B := by
  have hm (t : ℂ) (ht : t ∈ ball (0:ℂ) r) :=
    h.point hd ((mem_ball_zero_iff.mp ht).le.trans hr) (hz t ht) (ha t)
  have hh (n : ℕ) : DifferentiableOn ℂ (ratios Z A n) (ball 0 r) :=
    fun t ht => ((hg n t).div (hs n t)
      (norm_pos_iff.mp ((pow_pos (Real.exp_pos _) _).trans_le (hz t ht n)))).differentiableWithinAt
  refine ⟨(XXZ.StringsIX.locally_of_pointwise (F:=ratios Z A) (f:=value Z A)
    isOpen_ball hh ?_ (fun t ht => (hm t ht).1)).2,fun t ht =>
    le_of_tendsto (hm t ht).1.norm (Eventually.of_forall (hm t ht).2)⟩
  intro t ht
  refine ⟨major d B,?_⟩
  filter_upwards [isOpen_ball.mem_nhds ht] with u hu
  exact (hm u hu).2

#print axioms Fast.point
#print axioms Fast.limit
end XXZ.StringsIX.TraceLimit
end
