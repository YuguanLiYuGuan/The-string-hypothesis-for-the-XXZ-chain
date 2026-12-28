import AFDDisc
import PhysicalBulk
import JointRealBulk
import StringsIX.VarIXCut
import JointSeries
import JointAnalytic

/-! Lemma 3.7, Step 1. Exponentially small expectations on a real
neighbourhood give a jointly analytic sum on a complex neighbourhood. -/
noncomputable section
namespace XXZ.AnnalsFinal.Field
open Filter Metric XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Gibbs.Centered Gibbs.Centered.Cluster Product
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 950000

private theorem sum_analytic {x : ℂ × ℂ} {r C q : ℝ} {F : ℕ → ℂ × ℂ → ℂ}
    (hr : 0 < r) (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (hd : ∀ k, DifferentiableOn ℂ (F k) (ball x r))
    (hb : ∀ k, ∀ v ∈ ball x r, ‖F k v‖ ≤ C * q^k) :
    AnalyticAt ℂ (fun v => ∑' k, F k v) x := by
  let f (n : ℕ) (v : ℂ × ℂ) := ∑ k ∈ Finset.range n, F k v
  have df : ∀ n, DifferentiableOn ℂ (f n) (ball x r) := by
    intro n
    exact DifferentiableOn.fun_sum fun k _ => hd k
  have bf : ∀ n v, v ∈ ball x r → ‖f (n+1) v - f n v‖ ≤ C * q^n := by
    intro n v hv
    simpa only [f, Finset.sum_range_succ, add_sub_cancel_left] using hb n v hv
  obtain ⟨g,hg,ht⟩ := joint_series hr hC hq hq1 df bf
  refine (analytic_joint isOpen_ball hg x (mem_ball_self hr)).congr ?_
  filter_upwards [ball_mem_nhds x hr] with v hv
  have hs : Summable (fun n => F n v) :=
    .of_norm_bounded ((summable_geometric_of_lt_one hq hq1).mul_left C) (fun n => hb n v hv)
  exact tendsto_nhds_unique (ht v hv).1 hs.hasSum.tendsto_sum_nat

variable {b z Δ B δ : ℝ} {X : (k : ℕ) → Physical (k+1)}

private theorem real_bound (hB : 0 < B)
    (h : ∀ᶠ w : ℝ × ℝ in 𝓝 (b,z), LocalReturns (freeExponent w.1 w.2 Δ) X B δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ w : ℝ × ℝ in 𝓝 (b,z), ∀ k : ℕ,
      ‖bulkMean (freeExponent w.1 w.2 Δ) (translates false X) k‖ ≤ D * Real.exp (-δ*k) := by
  let J := 16 * Bond.size b z Δ + 1
  have hj : 16 * Bond.size b z Δ < J := by unfold J; linarith
  have ht : Continuous (fun w : ℝ × ℝ => 16 * Bond.size w.1 w.2 Δ) := by
    unfold Bond.size Bond.pairBound
    fun_prop
  have hp := cutConstant_pos J
  obtain ⟨C,γ,hC,hγ,h₁⟩ := gibbs_real_one_point b z Δ
  refine ⟨(1+cutConstant J)*B,by positivity,?_⟩
  filter_upwards [h, (ht.tendsto (b,z)).eventually (gt_mem_nhds hj),h₁] with w hw hu hw' k
  have huv : 16 * Bond.size w.1 w.2 Δ < J := hu
  have ha := hw.translates (free_self w.1 w.2 Δ) hB.le hp (xxz_cut huv.le) false
  exact ha.bulk (free_self w.1 w.2 Δ) (by linarith : 0 ≤ C) hγ (hw' false X) k

theorem analytic_local_joint (hB : 0 < B) (hd : 0 < δ)
    (h : ∀ᶠ w : ℝ × ℝ in 𝓝 (b,z), LocalReturns (freeExponent w.1 w.2 Δ) X B δ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ =>
      ∑' k, bulkMean (freeExponent w.1 w.2 Δ) (translates false X) k) (b,z) := by
  obtain ⟨D,hD,ha⟩ := real_bound hB h
  obtain ⟨r,hr,hra⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨M,R,_,_,hM,hR,_,_,hg⟩ := gibbs_bulk_holomorphic b z Δ
  have hM' : 0 < M := by linarith
  choose F dg eg bg using hg X
  let C := M*B+D
  have hC : 0 ≤ C := by unfold C; positivity
  have hm : 0 < min r R := lt_min hr hR
  have df : ∀ k, DifferentiableOn ℂ (F k) (ball ((b:ℂ),(z:ℂ)) (min r R)) :=
    fun k => (dg k).differentiableOn.mono (ball_subset_ball (min_le_right _ _))
  have bf : ∀ k : ℕ, ∀ v ∈ ball ((b:ℂ),(z:ℂ)) (min r R), ‖F k v‖ ≤ C * M^k := by
    intro k v hv
    apply (bg k _ (ball_subset_ball (min_le_right _ _) hv)).1.trans
    calc
      _ ≤ M^(k+1) * B := mul_le_mul_of_nonneg_left (h.self_of_nhds.bound k) (by positivity)
      _ = M*B * M^k := by rw [pow_succ]; ring
      _ ≤ C * M^k := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity)
  have af : ∀ k : ℕ, ∀ w ∈ ball (b,z) (min r R), ‖F k (w.1,w.2)‖ ≤ C * Real.exp (-δ*k) := by
    intro k w hw
    rw [eg k w (ball_subset_ball (min_le_right _ _) hw)]
    apply (hra (ball_subset_ball (min_le_left _ _) hw) k).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  obtain ⟨ρ,hρ,hρ',hh⟩ := shrink hC hM' hd hm df bf af
  have ht := sum_analytic hρ hC (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith : -(δ/2) < 0))
    (fun k => (df k).mono (ball_subset_ball hρ')) hh
  have he : AnalyticAt ℝ (fun w : ℝ × ℝ => ((w.1:ℂ),(w.2:ℂ))) (b,z) :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).analyticAt _
  refine (ht.restrictScalars.comp_of_eq he rfl).congr ?_
  filter_upwards [ball_mem_nhds (b,z) hR] with w hw
  exact tsum_congr fun k => eg k w hw

#print axioms analytic_local_joint
end XXZ.AnnalsFinal.Field
end
