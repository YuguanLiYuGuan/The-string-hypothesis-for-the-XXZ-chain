import MiddleRatio
import PairHalf
import JointSeries
import JointAnalytic

/-! thermal/03_gibbs.tex:137–145. Continue the normalized physical
finite-chain insertions. Real exponential convergence and a small
complex growth exponent yield a common analytic neighbourhood for
all lengths. The proof does not require the observable to be diagonal. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Metric Gibbs Gibbs.Bond Gibbs.Centered Gibbs.Centered.Cluster Product
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

private theorem twice_bound {x y z : ℂ} {M : ℝ}
    (hx : ‖x - z‖ ≤ M) (hy : ‖y - z‖ ≤ M) :
    ‖x - y‖ ≤ 2*M := by
  rw [two_mul,← sub_sub_sub_cancel_right x y z]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

private theorem real_dist (w : ℝ × ℝ) (b z : ℝ) :
    dist ((w.1:ℂ),(w.2:ℂ)) ((b:ℂ),(z:ℂ)) = dist w (b,z) := by
  rw [Prod.dist_eq,Prod.dist_eq]
  simp [dist_eq_norm,← Complex.ofReal_sub]

theorem continue_bulk {b z r δ W : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hw : 0 ≤ W)
    {f : ℕ → Params → ℂ} {a : ℝ × ℝ → ℂ}
    (h : ∀ l : ℕ, ∀ n : ℕ, l ≤ n → n ≤ l+1 →
      DifferentiableOn ℂ (f n) (ball ((b:ℂ),(z:ℂ)) r) ∧
      (∀ v ∈ ball ((b:ℂ),(z:ℂ)) r, ‖f n v‖ ≤ W * Real.exp (δ*l)) ∧
      (∀ w ∈ ball (b,z) r, ‖f n (w.1,w.2) - a w‖ ≤ W * Real.exp (-3*(δ*l)))) :
    ∃ g : Params → ℂ, AnalyticOnNhd ℂ g (ball ((b:ℂ),(z:ℂ)) (r/34)) ∧
      (∀ v ∈ ball ((b:ℂ),(z:ℂ)) (r/34),
        Tendsto (fun n => f n v) atTop (𝓝 (g v)) ∧
        ‖g v‖ ≤ (2/(1-Real.exp (-2*δ)) + 1) * W ∧
        ∀ l : ℕ, ‖f l v - g v‖ ≤ 2 * W * Real.exp (-2*δ)^l / (1-Real.exp (-2*δ))) ∧
      ∀ w ∈ ball (b,z) (r/34), g (w.1,w.2) = a w := by
  let q := Real.exp (-2*δ)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb : r/34 ≤ r := by linarith
  have hstep (l : ℕ) (v : Params) (hv : v ∈ ball ((b:ℂ),(z:ℂ)) (r/34)) :
      ‖f (l+1) v - f l v‖ ≤ 2 * W * q^l := by
    obtain ⟨hd,hc,ha⟩ := h l l le_rfl (by omega)
    obtain ⟨hd',hc',ha'⟩ := h l (l+1) (by omega) le_rfl
    rw [show q^l = Real.exp (-2*(δ*l)) by
      unfold q; rw [← Real.exp_nat_mul]; congr 1; ring]
    refine pair_propagate (f := fun t => f (l+1) t - f l t) (by positivity)
      (by positivity) (hd'.sub hd) ?_ ?_ hv
    · intro u hu
      rw [mul_assoc,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hc' u hu) (hc u hu))
    · intro u hu
      rw [mul_assoc]
      exact twice_bound (ha' u hu) (ha u hu)
  obtain ⟨g,hg,ht⟩ := joint_series (by positivity : 0 < r/34) (f:=f)
    (by positivity : 0 ≤ 2 * W) hq.le hq'
    (fun n => (h n n le_rfl (by omega)).1.mono (ball_subset_ball hb)) hstep
  refine ⟨g,analytic_joint isOpen_ball hg,?_,?_⟩
  · intro v hv
    obtain ⟨hlim,hbd⟩ := ht v hv
    have h0 := (h 0 0 le_rfl (by omega)).2.1 v (ball_subset_ball hb hv)
    simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] at h0
    refine ⟨hlim,?_,?_⟩
    swap
    · intro l
      rw [← dist_eq_norm]
      exact dist_le_of_le_geometric_of_tendsto q (2*W) hq' (fun n => by
        rw [dist_comm,dist_eq_norm]; exact hstep n v hv) hlim l
    have h1 := norm_add_le (g v - f 0 v) (f 0 v)
    rw [sub_add_cancel] at h1
    refine h1.trans ((add_le_add hbd h0).trans (le_of_eq ?_))
    change 2 * W / (1-q) + W = (2 / (1-q) + 1) * W
    ring
  intro w hw'
  have hwc : ((w.1:ℂ),(w.2:ℂ)) ∈ ball ((b:ℂ),(z:ℂ)) (r/34) := by
    rw [mem_ball,real_dist]; exact hw'
  refine tendsto_nhds_unique (ht _ hwc).1 ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl : Tendsto (fun l : ℕ => W * Real.exp (-3*(δ*l))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,mul_assoc] using (Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop_of_neg
        (show -3*δ < 0 by linarith))).const_mul W
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => norm_nonneg _) (fun n => (h n n le_rfl (by omega)).2.2 w (ball_subset_ball hb hw'))

#print axioms continue_bulk
end XXZ.AnnalsGibbs.Original
end
