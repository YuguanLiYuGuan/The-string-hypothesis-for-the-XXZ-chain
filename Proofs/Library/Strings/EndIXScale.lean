import StringsIX.ImpxIXPhysical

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

def interpolated (W : Q.Weights) (d : ℕ) (y a : ℂ) : JointOp d :=
  ordinary W d + a • (extra W d y - ordinary W d)

theorem interpolated_analytic (W : Q.Weights) (z b Δ : ℝ) (y : ℂ)
    (v : Fin d → ℂ) (R : ℕ) (a : ℂ) :
    AnalyticAt ℂ (fun u => weighted b z Δ (interpolated W d y u) v R b) a := by
  simp only [weighted_ratio]
  apply AnalyticAt.div_const
  have ha : AnalyticAt ℂ (fun u : ℂ => (b:ℂ) • interpolated W d y u R) a := by
    simp only [interpolated,Pi.add_apply,Pi.smul_apply]
    have h₁ : AnalyticAt ℂ (fun _ : ℂ => extra W d y R - ordinary W d R) a := analyticAt_const
    have h₂ : AnalyticAt ℂ (fun _ : ℂ => ordinary W d R) a := analyticAt_const
    have h₃ : AnalyticAt ℂ (fun _ : ℂ => (b:ℂ)) a := analyticAt_const
    have h₄ : AnalyticAt ℂ (fun u : ℂ => u) a := analyticAt_id
    exact h₃.smul (h₂.add (h₄.smul h₁))
  have hc := (NormedSpace.exp_analytic _).comp ha
  simp only [partitionC,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
  refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_
  exact ((Matrix.entryLinearMap ℂ ℂ i i).toContinuousLinearMap.analyticAt _).comp hc

theorem scaled_insertion [NeZero d] (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hy : Good W d y) {a : ℂ}
    (hs : ‖a‖ * ‖perturbation (d:=d) W y‖ ≤ 1) :
    BoundaryInsertion Δ (interpolated W d y a) (1 + pairBound 1 Δ) := by
  have he (R : ℕ) (hR : 2 ≤ R) :
      interpolated W d y a R - base d Δ R = a • edgeOp (perturbation W y) R + close d Δ R := by
    have h := extra_base hW hw hΔ hy hR
    rw [← ordinary_base hW hw hΔ d hR] at h
    have h' : extra W d y R - ordinary W d R = edgeOp (perturbation W y) R := by
      rw [eq_add_of_sub_eq h]
      abel
    simp only [interpolated,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,h']
    rw [← ordinary_base hW hw hΔ d hR]
    abel
  refine ⟨(((local_edgeOp (perturbation W y)).smul a).add (local_close d Δ)).congr ?_,
    add_nonneg zero_le_one (pairBound_nonneg 1 Δ),fun R hR => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with R hR
    exact (he R hR).symm
  rw [he R hR]
  refine ⟨⟨by decide,fun i _ hi hj => ((edgeOp_comm _ _ i hi hj).smul_left a).add_left
    (close_comm d Δ i hi hj)⟩,(norm_add_le _ _).trans (add_le_add ?_ (close_norm Δ R))⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hR
  rw [norm_smul,edgeOp_eq,local_norm]
  exact hs

#print axioms interpolated_analytic
#print axioms scaled_insertion
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
