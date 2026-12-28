import AnnalsGibbs.OpEqSpin
import AnnalsGibbs.OpEqResult
import AnnalsGibbs.OpEqPeriodic

/-! Joint eigenvectors in the actual Gibbs coordinates. Reindex the
full transfer matrices by bit strings and apply them to the zero
extensions used by the sector projection. -/
noncomputable section
open Matrix Complex WithLp
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
open Gibbs Gibbs.Bond
variable {L : ℕ} {l : List (Fin L)}

namespace Open

theorem open_gibbs_basis (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (a g h : ℝ) :
    ∃ (B : SectorBasis (Sector L M) L M) (τ : Sector L M → ℂ → ℂ),
      sector L M = ∑ i, ket (liftVector (B i)) ∧
      ∀ i, ‖liftVector (B i)‖ = 1 ∧
        (∀ u, spinMatrix (tau l (I * (a:ℂ)) 0 (ratio a g) (ratio a h) u) *ᵥ
          (liftVector (B i)).ofLp = τ i u • (liftVector (B i)).ofLp) ∧
        (∀ u, AnalyticAt ℂ (τ i) u) ∧
        ∃ c, (Q.openEnds L M sinh cosh (τ i) (I * (a:ℂ)) g h).RealSolution c := by
  obtain ⟨B,τ,hB⟩ := open_basis_TQ M hl hall a g h
  refine ⟨spinBasis B,τ,basis_projection _,fun i => ⟨lift_unit _ _,?_,(hB i).2⟩⟩
  intro u
  rw [spinBasis,OrthonormalBasis.map_apply]
  exact lift_eigenvalue _
    (fun N => transfer N l (I * (a:ℂ)) 0 (ratio a g) (ratio a h) u)
    (fun _ => restrict _ _ _ _ _ _) ((hB i).1 u)

#print axioms open_gibbs_basis
end Open

theorem periodic_gibbs_basis (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (a φ : ℝ) :
    ∃ (B : SectorBasis (Sector L M) L M) (τ : Sector L M → ℂ → ℂ),
      sector L M = ∑ i, ket (liftVector (B i)) ∧
      ∀ i, ‖liftVector (B i)‖ = 1 ∧
        (∀ u, spinMatrix ((U l (I * (a:ℂ)) 0 u).A + twist φ • (U l (I * (a:ℂ)) 0 u).D) *ᵥ
          (liftVector (B i)).ofLp = τ i u • (liftVector (B i)).ofLp) ∧
        (∀ u, AnalyticAt ℂ (τ i) u) ∧
        ∃ c, (Q.periodic L M sinh cosh (τ i) (I * (a:ℂ)) (twist φ)).RealSolution c := by
  obtain ⟨B,τ,hB⟩ := periodic_basis_TQ M hl hall a φ
  refine ⟨spinBasis B,τ,basis_projection _,fun i => ⟨lift_unit _ _,?_,(hB i).2⟩⟩
  intro u
  rw [spinBasis,OrthonormalBasis.map_apply]
  exact lift_eigenvalue _
    (fun N => transfer N l (I * (a:ℂ)) 0 (twist φ) u)
    (fun N => restrict N _ _ _ _ _) ((hB i).1 u)

#print axioms periodic_gibbs_basis
end XXZ.AnnalsGibbs.Q.Generic.ABA
