import StringsIX.SeamIXBound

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

namespace Seam
variable {α : Fin d → ℂ} {A B U V : JointOp d} {P Q : ChainOp} {r s : ℝ}

theorem affine (T Y : Square (Edge d) ℂ) (Δ : ℝ) (a : ℂ) :
    mix (base d Δ + edgeOp T) (base d Δ + edgeOp Y) a =
      base d Δ + edgeOp (T+a • (Y-T)) := by
  rw [mix,add_sub_add_left_eq_sub,add_assoc]
  simp only [edgeOp,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    add_smul,mul_smul,sub_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.smul_sum]

theorem compare [NeZero d] (Δ b z : ℝ) (v : Fin d → ℂ) {T Y : Square (Edge d) ℂ}
    (hR : 2 ≤ R) {ε : ℝ} (hε : 0 < ε) (h1 : ε < 1) (hV : ‖Y-T‖ ≤ ε) :
    dist (weighted b z Δ (base d Δ+edgeOp Y) v R b)
      (weighted b z Δ (base d Δ+edgeOp T) v R b) ≤
      2*cost Δ (‖T‖+1) ‖(b:ℂ)‖ v * ε := by
  let F := fun a : ℂ => weighted b z Δ (mix (base d Δ+edgeOp T) (base d Δ+edgeOp Y) a) v R b
  let C := cost Δ (‖T‖+1) ‖(b:ℂ)‖ v
  have hf (a : ℂ) (ha : a ∈ ball (0:ℂ) (1/ε)) : ‖F a‖ ≤ C := by
    rw [mem_ball,dist_zero_right,lt_div_iff₀ hε] at ha
    have hm : ‖a‖ * ‖Y-T‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hV (norm_nonneg _)).trans ha.le
    have ht := insertion Δ (T+a • (Y-T))
    have hs : ‖T+a • (Y-T)‖ ≤ ‖T‖+1 :=
      (norm_add_le ..).trans (add_le_add le_rfl (by rw [norm_smul]; exact hm))
    have hx : BoundaryInsertion Δ (base d Δ+edgeOp (T+a • (Y-T))) (‖T‖+1) :=
      ⟨ht.locality,(norm_nonneg _).trans hs, fun n hn =>
        ⟨(ht.bound n hn).1,(ht.bound n hn).2.trans hs⟩⟩
    simp only [F,affine]
    exact hx.weighted_le b z v hR le_rfl
  have hd : DifferentiableOn ℂ F (ball 0 (1/ε)) :=
    fun a _ => (mix_analytic _ _ z b Δ v R a).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) (1/ε) := mem_ball_self (by positivity)
  have ha : (1:ℂ) ∈ ball (0:ℂ) (1/ε) := by
    rw [mem_ball,dist_zero_right,norm_one,lt_div_iff₀ hε,one_mul]
    exact h1
  have hit : dist (F 1) (F 0) ≤ (C+C)/(1/ε)*dist (1:ℂ) 0 := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball hd ?_ ha
    intro a h
    rw [Metric.mem_closedBall]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hf _ h) (hf _ h0))
  have he : F 1 = weighted b z Δ (base d Δ+edgeOp Y) v R b := by simp [F,mix]
  have hg : F 0 = weighted b z Δ (base d Δ+edgeOp T) v R b := by simp [F,mix]
  rw [he,hg,dist_zero_right,norm_one,one_div,div_inv_eq_mul,mul_one] at hit
  simpa only [two_mul] using hit

#print axioms affine
#print axioms compare
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
