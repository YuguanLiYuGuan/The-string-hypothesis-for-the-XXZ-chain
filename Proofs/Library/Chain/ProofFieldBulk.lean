import ProofFieldDisc
import PhysicalBulk
import JointRealBulk
import StringsIX.VarIXCut

/-! Holomorphic summation in the field using the actual bulk Gibbs expectations. -/
noncomputable section
namespace XXZ.Annals55.Field
open Filter Metric XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Gibbs.Centered Gibbs.Centered.Cluster Product
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {b z Δ B δ : ℝ} {X : (k : ℕ) → Physical (k+1)}

private theorem diameter (hB : 0 < B)
    (h : ∀ᶠ w in 𝓝 z, LocalReturns (freeExponent b w Δ) X B δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ w in 𝓝 z, ∀ k : ℕ,
      ‖bulkMean (freeExponent b w Δ) (translates false X) k‖ ≤ D * Real.exp (-δ*k) := by
  let J := 16 * Bond.size b z Δ + 1
  have hj : 16 * Bond.size b z Δ < J := by unfold J; linarith
  have ht : Continuous (fun w : ℝ => 16 * Bond.size b w Δ) := by
    unfold Bond.size
    fun_prop
  have hp := cutConstant_pos J
  refine ⟨(1+cutConstant J)*B,by positivity,?_⟩
  filter_upwards [h, (ht.tendsto z).eventually (gt_mem_nhds hj)] with w hw hu k
  have huv : 16 * Bond.size b w Δ < J := hu
  have ha := hw.translates (free_self b w Δ) hB.le hp (xxz_cut huv.le) false
  obtain ⟨C,γ,hC,hγ,h₁⟩ := gibbs_real_one_point b w Δ
  exact ha.bulk (free_self b w Δ) (by linarith : 0 ≤ C) hγ (h₁.self_of_nhds false X) k

private theorem along {K : Type} [MetricSpace K] {u v a : K} {r R : ℝ}
    (hr : r ≤ R) (hv : v ∈ ball u r) : (a,v) ∈ ball (a,u) R := by
  rw [mem_ball,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  exact lt_of_lt_of_le hv hr

theorem analytic_local_field (hB : 0 < B) (hd : 0 < δ)
    (h : ∀ᶠ w in 𝓝 z, LocalReturns (freeExponent b w Δ) X B δ) :
    AnalyticAt ℝ (fun w : ℝ =>
      ∑' k, bulkMean (freeExponent b w Δ) (translates false X) k) z := by
  obtain ⟨D,hD,ha⟩ := diameter hB h
  obtain ⟨r,hr,hra⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨M,R,_,_,hM,hR,_,_,hg⟩ := gibbs_bulk_holomorphic b z Δ
  have hM' : 0 < M := by linarith
  choose g dg eg bg using hg X
  let F (k : ℕ) (v : ℂ) := g k ((b:ℂ),v)
  let C := M*B+D
  have hC : 0 ≤ C := by unfold C; positivity
  have hm : 0 < min r R := lt_min hr hR
  have df : ∀ k, DifferentiableOn ℂ (F k) (ball (z:ℂ) (min r R)) := by
    intro k
    exact (dg k).differentiableOn.comp
      (show DifferentiableOn ℂ (fun v : ℂ => ((b:ℂ),v)) (ball (z:ℂ) (min r R)) by fun_prop)
      (fun _ hv => along (min_le_right _ _) hv)
  have bf : ∀ k : ℕ, ∀ v ∈ ball (z:ℂ) (min r R), ‖F k v‖ ≤ C * M^k := by
    intro k v hv
    apply (bg k _ (along (a:=(b:ℂ)) (min_le_right _ _) hv)).1.trans
    calc
      _ ≤ M^(k+1) * B := mul_le_mul_of_nonneg_left (h.self_of_nhds.bound k) (by positivity)
      _ = M*B * M^k := by rw [pow_succ]; ring
      _ ≤ C * M^k := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity)
  have ef (k : ℕ) (w : ℝ) (hw : w ∈ ball z (min r R)) :
      F k w = bulkMean (freeExponent b w Δ) (translates false X) k :=
    eg k (b,w) (along (min_le_right _ _) hw)
  have af : ∀ k : ℕ, ∀ w ∈ ball z (min r R), ‖F k w‖ ≤ C * Real.exp (-δ*k) := by
    intro k w hw
    rw [ef k w hw]
    apply (hra (ball_subset_ball (min_le_left _ _) hw) k).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  obtain ⟨ρ,hρ,hρ',hh⟩ := shrink hC hM' hd hm df bf af
  have hs : DifferentiableOn ℂ (fun v => ∑' k, F k v) (ball (z:ℂ) ρ) :=
    Complex.differentiableOn_tsum_of_summable_norm (F:=F)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith : -(δ/2) < 0))).mul_left C)
      (fun k => (df k).mono (ball_subset_ball hρ')) isOpen_ball hh
  have ht := hs.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  refine (ht.restrictScalars.comp (Complex.ofRealCLM.analyticAt _)).congr ?_
  filter_upwards [ball_mem_nhds z hm] with w hw
  exact tsum_congr fun k => ef k w hw

#print axioms analytic_local_field
end XXZ.Annals55.Field
end
