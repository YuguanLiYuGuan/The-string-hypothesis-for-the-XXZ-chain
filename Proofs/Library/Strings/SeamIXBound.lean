import StringsIX.SeamIXCharge
import StringsIX.EndIXScale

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

theorem actual_norm [NeZero d] (Y : Square (Edge d) ℂ) (R : ℕ) :
    ‖edgeOp Y (R+2)‖ = ‖Y‖ := by
  have he : edgeOp Y (R+2) = (extend (Spins R) Y).submatrix
      (splitSites R d) (splitSites R d) := by
    ext x u
    simp only [edgeOp,Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,
      eval_basisOp,smul_eq_mul,Matrix.submatrix_apply,extend,Matrix.blockDiagonal_apply]
    change _ = if segment x=segment u then
      Y (ends (Fin.last (R+1)) 0 x) (ends (Fin.last (R+1)) 0 u) else 0
    by_cases h : ∀ k ∈ interior R, x.1 k = u.1 k <;>
      simp [h,Matrix.single_apply,ite_and,mul_ite,← agree_iff]
  rw [he,norm_rename,norm_extend]

theorem insertion [NeZero d] (Δ : ℝ) (Y : Square (Edge d) ℂ) :
    BoundaryInsertion Δ (base d Δ + edgeOp Y) ‖Y‖ := by
  refine ⟨by simpa using local_edgeOp Y,norm_nonneg _,fun R hR => ?_⟩
  rw [Pi.add_apply,add_sub_cancel_left]
  refine ⟨⟨by decide,fun i _ hi hj => edgeOp_comm _ _ i hi hj⟩,?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hR
  exact (actual_norm Y n).le

def mix (A B : JointOp d) (u : ℂ) := A + u • (B-A)

theorem mix_analytic (A B : JointOp d) (z b Δ : ℝ)
    (v : Fin d → ℂ) (R : ℕ) (a : ℂ) :
    AnalyticAt ℂ (fun u => weighted b z Δ (mix A B u) v R b) a := by
  simp only [weighted_ratio]
  apply AnalyticAt.div_const
  have ha : AnalyticAt ℂ (fun u : ℂ => (b:ℂ) • mix A B u R) a := by
    simp only [mix,Pi.add_apply,Pi.smul_apply]
    have h₁ : AnalyticAt ℂ (fun _ : ℂ => B R - A R) a := analyticAt_const
    have h₂ : AnalyticAt ℂ (fun _ : ℂ => A R) a := analyticAt_const
    have h₃ : AnalyticAt ℂ (fun _ : ℂ => (b:ℂ)) a := analyticAt_const
    have h₄ : AnalyticAt ℂ (fun u : ℂ => u) a := analyticAt_id
    exact h₃.smul (h₂.add (h₄.smul h₁))
  have hc := (NormedSpace.exp_analytic _).comp ha
  simp only [partitionC,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
  refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_
  exact ((Matrix.entryLinearMap ℂ ℂ i i).toContinuousLinearMap.analyticAt _).comp hc

#print axioms actual_norm
#print axioms insertion
#print axioms mix_analytic
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
