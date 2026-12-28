import StringsIX.EndIXScale
import StringsIX.EndIXFactor

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

def nearCost (Δ b z : ℝ) (m : ℕ) :=
  2*cost Δ (1+pairBound 1 Δ) ‖(b:ℂ)‖ (columnWeight z m) / lower b z Δ

theorem estimate_at (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (b z : ℝ) (hR : 2 ≤ R) (hy : Good W (m+1) y)
    {ε : ℝ} (hε : 0 < ε) (h1 : ε < 1) (hV : ‖perturbation (d:=m+1) W y‖ ≤ ε) :
    dist (Chain.ratio (model W) z R (m+1) y b)
      (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ) ≤ nearCost Δ b z m * ε := by
  let v := columnWeight z m
  let F := fun a : ℂ => weighted b z Δ (interpolated W (m+1) y a) v R b
  let C := cost Δ (1+pairBound 1 Δ) ‖(b:ℂ)‖ v
  have hf (a : ℂ) (ha : a ∈ ball (0:ℂ) (1/ε)) : ‖F a‖ ≤ C := by
    rw [mem_ball,dist_zero_right,lt_div_iff₀ hε] at ha
    have hm : ‖a‖ * ‖perturbation (d:=m+1) W y‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hV (norm_nonneg _)).trans ha.le
    exact (scaled_insertion hW hw hΔ hy hm).weighted_le b z v hR le_rfl
  have hd : DifferentiableOn ℂ F (ball 0 (1/ε)) :=
    fun a _ => (interpolated_analytic W z b Δ y v R a).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) (1/ε) := mem_ball_self (by positivity)
  have ha : (1:ℂ) ∈ ball (0:ℂ) (1/ε) := by
    rw [mem_ball,dist_zero_right,norm_one,lt_div_iff₀ hε,one_mul]
    exact h1
  have hit : dist (F 1) (F 0) ≤ (C+C)/(1/ε)*dist (1:ℂ) 0 := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball hd ?_ ha
    intro a h
    rw [Metric.mem_closedBall]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hf _ h) (hf _ h0))
  have he : F 1 = weighted b z Δ (extra W (m+1) y) v R b := by
    simp [F,interpolated]
  have hg : F 0 = (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ) * relativeTrace W b z Δ R := by
    simp only [F,interpolated,zero_smul,add_zero,ratio_free,v,sum_field]
  rw [he,hg,dist_eq_norm,dist_zero_right,norm_one] at hit
  have hlow := relativeTrace_lower hW hw hΔ b z hR
  have hn := (lower_pos b z Δ).trans_le hlow
  rw [physical_ratio W b z Δ,dist_eq_norm,div_sub' (norm_pos_iff.mp hn),norm_div,
    mul_comm (relativeTrace W b z Δ R)]
  have hc : 0 ≤ C := cost_nonneg ..
  refine (div_le_div₀ (by positivity) hit (lower_pos b z Δ) hlow).trans_eq ?_
  unfold nearCost
  dsimp only [C,v]
  rw [one_div, div_inv_eq_mul]
  ring

#print axioms estimate_at
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
