import AnnalsGibbs.EReadVII

/-! The open-chain transfer matrices use sites in increasing order, with
fields p at site 0 and g at site L-1. On a normalized eigenvector the
real part of the energy expectation is the real eigenvalue. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Matrix Complex Gibbs.Bond Gibbs Step33.WallCount

def OpenEigen (a p g : ℝ) (L : ℕ) (w : EuclideanSpace ℂ (Bits L)) : Prop :=
  ∀ u : ℂ, ∃ z : ℂ, spinMatrix
    (Open.tau (List.finRange L) (I * (a:ℂ)) 0 (Open.ratio a p) (Open.ratio a g) u) *ᵥ
      w.ofLp = z • w.ofLp

theorem open_eigen_basis (a p g : ℝ) (L M : ℕ) :
    ∃ B : SectorBasis (Sector L M) L M, ∀ i, OpenEigen a p g L (liftVector (B i)) := by
  obtain ⟨B,τ,_,hB⟩ := Open.open_gibbs_basis M (List.nodup_finRange L)
    (fun i => List.mem_finRange i) a p g
  exact ⟨B,fun i u => ⟨τ i u,(hB i).2.1 u⟩⟩

def meanEnergy (a p g : ℝ) {L : ℕ} (w : EuclideanSpace ℂ (Bits L)) : ℝ :=
  (star w.ofLp ⬝ᵥ reduced (Real.cos a) p g 0 false L *ᵥ w.ofLp).re

theorem meanEnergy_eq {a p g : ℝ} {L : ℕ} {w : EuclideanSpace ℂ (Bits L)}
    (hw : ‖w‖ = 1) {E : ℝ}
    (he : reduced (Real.cos a) p g 0 false L *ᵥ w.ofLp = (E:ℂ) • w.ofLp) :
    meanEnergy a p g w = E := by
  have hu : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hw]
    simp
  rw [meanEnergy, he, dotProduct_smul, hu, smul_eq_mul, mul_one, Complex.ofReal_re]

#print axioms open_eigen_basis
#print axioms meanEnergy_eq
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
