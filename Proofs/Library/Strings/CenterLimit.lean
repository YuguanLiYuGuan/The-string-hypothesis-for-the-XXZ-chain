import StringsIX.CenterPass
import Mathlib.Analysis.Normed.Group.Tannery
/-! Uniform estimates for the physical finite-volume insertion imply
continuity of the summed return coefficient at the moving chemical field. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 970000
variable {n : ℕ}

open Bond Filter
open scoped Topology Matrix.Norms.L2Operator

variable {c : Model} {b z Δ B C γ δ : ℝ} {r a : Bool}
  {Z : ℝ → ℕ → ℂ}

theorem continuous_mean (X : Physical n) :
    Continuous (fun w => mean (freeExponent b w Δ n) X) := by
  have hs := state_continuous (free_continuous (b:=fun _ : ℝ => b)
    (Δ:=fun _ : ℝ => Δ) continuous_const continuous_id continuous_const n)
    (fun w => free_self b w Δ n)
  have ht := hs.mul (continuous_const (y:=X))
  simp only [mean, Matrix.trace, Matrix.diag_apply]
  exact continuous_finsetSum _ fun i _ => ht.matrix_elem i i

theorem one_continuous {A : Translates} (hg : 0 < γ) (hc : 0 ≤ C)
    (hB : ∀ n k i, ‖A n k i‖ ≤ B)
    (he : ∀ᶠ w in 𝓝 z, OnePoint (freeExponent b w Δ) A (Z w) C γ)
    (k : ℕ) : ContinuousAt (fun w => Z w k) z := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let n (m : ℕ) := k+m+m+1
  let i (m : ℕ) : Fin (n m - k) := ⟨m,by unfold n; omega⟩
  -- First fix the padding. Its matrix norm is independent of the field.
  have pick (m : ℕ) (w : ℝ) (h : OnePoint (freeExponent b w Δ) A (Z w) C γ) :
      dist (mean (freeExponent b w Δ (n m)) (A (n m) k (i m))) (Z w k) ≤
      C^(k+2) * ‖A (n m) k (i m)‖ * Real.exp (-γ*m) := by
    rw [dist_eq_norm]
    exact h _ _ m _ le_rfl (by change m+m < n m-k; unfold n; omega)
  obtain ⟨m,hm⟩ := ((exp_decay (C^(k+2) * B) hg).eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  let F := fun w => mean (freeExponent b w Δ (n m)) (A (n m) k (i m))
  have ht : Tendsto F (𝓝 z) (𝓝 (F z)) := (continuous_mean _).continuousAt
  have hn (w) (h : OnePoint (freeExponent b w Δ) A (Z w) C γ) :
      dist (F w) (Z w k) < ε/3 := by
    apply lt_of_le_of_lt (pick m w h)
    refine lt_of_le_of_lt ?_ hm
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB _ _ _) (pow_nonneg hc _)) (Real.exp_pos _).le
  filter_upwards [he,(Metric.tendsto_nhds.mp ht) (ε/3) (by positivity)] with w hw hw'
  have h₁ := hn w hw
  have h₂ := hn z he.self_of_nhds
  rw [dist_comm] at h₁
  exact lt_of_le_of_lt (dist_triangle4 _ (F w) (F z) _) (by linarith)

structure Estimates (c : Model) (r a : Bool) (b z Δ B C γ δ : ℝ)
    (Z : ℝ → ℕ → ℂ) : Prop where
  hb : 0 ≤ B
  hd : 0 < δ
  hc : 1 ≤ C
  hg : 0 < γ
  localBounds : ∀ᶠ w in 𝓝 z, LocalReturns (freeExponent b w Δ) (c.localOps r a) B δ
  bulk : ∀ᶠ w in 𝓝 z, OnePoint (freeExponent b w Δ) (c.array r a) (Z w) C γ
  covariance : ∀ᶠ w in 𝓝 z, ∀ n, TwoPoint (freeExponent b w Δ n) C γ

theorem field_bound (b z Δ : ℝ) :
    ∃ J : ℝ, ∀ᶠ w in 𝓝 z, 16 * Bond.size b w Δ ≤ J := by
  have hc : Continuous (fun w => 16 * Bond.size b w Δ) := by unfold Bond.size; fun_prop
  exact ⟨16 * Bond.size b z Δ+1, (hc.continuousAt.eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h⟩

theorem Estimates.continuous (h : Estimates c r a b z Δ B C γ δ Z) :
    ContinuousAt (fun w => ∑' k, Z w k) z := by
  obtain ⟨J,hJ⟩ := field_bound b z Δ
  have hc : 0 ≤ C := zero_le_one.trans h.hc
  have hR := (h.localBounds.self_of_nhds).xxz h.hb hJ.self_of_nhds (c.array_inserted r a)
  have hs : Summable (fun k : ℕ => ((1+cutConstant J)*B)*Real.exp (-δ*k)) := by
    simp_rw [mul_comm (-δ),Real.exp_nat_mul]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.hd))).mul_left _
  refine tendsto_tsum_of_dominated_convergence (f:=Z) hs
    (one_continuous h.hg hc hR.bound h.bulk) ?_
  filter_upwards [h.localBounds,h.bulk,hJ] with w hr ho hj
  exact (hr.xxz h.hb hj (c.array_inserted r a)).bulk (free_self b w Δ) hc h.hg ho

#print axioms continuous_mean
#print axioms one_continuous
#print axioms Estimates.continuous
end XXZ.StringsIX.Resonance.Model
end
