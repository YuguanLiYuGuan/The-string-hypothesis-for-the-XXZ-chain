import AnnalsGibbs.OpEqUnitary
import AnnalsGibbs.OpBasisPhysical

/-! The common orthonormal eigenbasis and real TQ solutions at zero
site shifts. The physical interpretation of the boundary ratios
requires sinh(i a) ≠ 0. -/
noncomputable section
open Matrix Complex Filter WithLp
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ} {l : List (Fin L)}

theorem open_basis_TQ (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (a g h : ℝ) :
    ∃ (B : OrthonormalBasis (Sector L M) ℂ (EuclideanSpace ℂ (Sector L M)))
      (τ : Sector L M → ℂ → ℂ), ∀ i,
      (∀ u, transfer M l (I * (a:ℂ)) 0 (ratio a g) (ratio a h) u *ᵥ (B i).ofLp =
        τ i u • (B i).ofLp) ∧
      (∀ u, AnalyticAt ℂ (τ i) u) ∧
      ∃ c, (Q.openEnds L M sinh cosh (τ i) (I * (a:ℂ)) g h).RealSolution c := by
  obtain ⟨B,τ,hτ⟩ := orthonormal_basis M hl hall
    (show conj (I * (a:ℂ)) = -(I * (a:ℂ)) by simp) (ratio_conj a g) (ratio_conj a h)
  refine ⟨B,τ,fun i => ?_⟩
  have hw : (B i).ofLp ≠ 0 := (ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero i)
  have hv := fun u => hτ u i
  refine ⟨hv,analytic_joint_eigenvalue hw hv ?_,physical_open hl hall a g h hw hv⟩
  intro u j k
  exact analytic_transfer_joint (η := fun _ : ℂ => I * (a:ℂ)) (θ := fun _ => 0)
    (p := fun _ => ratio a g) (q := fun _ => ratio a h) analyticAt_const
    (fun _ => analyticAt_const) analyticAt_const analyticAt_const analyticAt_id M l j k

#print axioms open_basis_TQ
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
