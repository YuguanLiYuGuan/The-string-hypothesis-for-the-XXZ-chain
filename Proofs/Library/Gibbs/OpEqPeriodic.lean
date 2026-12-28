import AnnalsGibbs.OpEqUnitary
import AnnalsGibbs.FactorPhysical

/-! Apply the same continuation argument to the periodic chain.
The adjoint now contributes the inverse twist. -/
noncomputable section
open Matrix Complex Filter WithLp
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
variable {L : ℕ} {l : List (Fin L)}

theorem periodic_commute (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (η : ℂ) (θ : Fin L → ℂ) (z u v : ℂ) :
    Commute (transfer M l η θ z u) (transfer M l η θ z v) := by
  let T := fun (p : Parameters L) => transfer M l p.1 p.2.1 p.2.2
  obtain ⟨x,hx⟩ := common_open M hl hall
  refine Open.commute_by_continuation T (x:=x) (matrix_analytic l) ?_ (η,θ,z) u v
  filter_upwards [hx] with p hp
  obtain ⟨B,hB⟩ := hp
  refine ⟨B,fun i => ?_⟩
  obtain ⟨τ,_,hτ,_⟩ := hB i
  exact ⟨τ,hτ⟩

theorem periodic_orthonormal_basis (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (t φ : ℝ) :
    ∃ (B : OrthonormalBasis (Sector L M) ℂ (EuclideanSpace ℂ (Sector L M)))
      (τ : Sector L M → ℂ → ℂ),
      ∀ u i, transfer M l (I * (t:ℂ)) 0 (twist φ) u *ᵥ (B i).ofLp =
        τ i u • (B i).ofLp := by
  apply Open.joint_adjoint_basis _ (periodic_commute M hl hall (I * (t:ℂ)) 0 (twist φ))
  intro u
  refine ⟨conj u - I * (t:ℂ),(twist φ)⁻¹,?_⟩
  have h := adjoint hl M t φ (conj u - I * (t:ℂ))
  simpa using h

theorem periodic_basis_TQ (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (t φ : ℝ) :
    ∃ (B : OrthonormalBasis (Sector L M) ℂ (EuclideanSpace ℂ (Sector L M)))
      (τ : Sector L M → ℂ → ℂ), ∀ i,
      (∀ u, transfer M l (I * (t:ℂ)) 0 (twist φ) u *ᵥ (B i).ofLp = τ i u • (B i).ofLp) ∧
      (∀ u, AnalyticAt ℂ (τ i) u) ∧
      ∃ c, (Q.periodic L M sinh cosh (τ i) (I * (t:ℂ)) (twist φ)).RealSolution c := by
  obtain ⟨B,τ,hτ⟩ := periodic_orthonormal_basis M hl hall t φ
  refine ⟨B,τ,fun i => ?_⟩
  have hw : (B i).ofLp ≠ 0 := (ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero i)
  have hv := fun u => hτ u i
  refine ⟨hv,Open.analytic_joint_eigenvalue hw hv ?_,physical_periodic hl hall t φ hw hv⟩
  intro u j k
  exact analytic_transfer_joint (η := fun _ : ℂ => I * (t:ℂ)) (θ := fun _ => 0)
    (z := fun _ => twist φ) analyticAt_const (fun _ => analyticAt_const)
    analyticAt_const analyticAt_id M l j k

#print axioms periodic_commute
#print axioms periodic_orthonormal_basis
#print axioms periodic_basis_TQ
end XXZ.AnnalsGibbs.Q.Generic.ABA
