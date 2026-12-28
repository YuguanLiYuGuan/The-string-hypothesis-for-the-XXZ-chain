import StringsIX.BoundaryCompare
import StringsIX.BoundaryResonance
import StringsIX.BoundaryThermal
import StringsIX.BoundaryDiagonal
import AnnalsGibbs.ThermalEnergy

/-! §5 at fixed particle number. Transfer the absolute first moment at
one boundary to diagonal elements in an arbitrary energy basis at another.
Both measures are the actual finite Gibbs probabilities. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open AnnalsGibbs.Inversion.Reorder Matrix Finset WithLp
open Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1300000

variable {I J : Type} [Fintype I] [Fintype J] {n m : ℕ}

variable [Nonempty I] [Nonempty J]
theorem gibbs_domination (x : SectorBasis I n m) (y : SectorBasis J n m)
    (e : I → ℝ) (f : J → ℝ) (b Δ gl gr φ gl' gr' φ' C : ℝ) (r r' : Bool)
    (h : bound b 0 Δ gl gr ≤ C) (h' : bound b 0 Δ gl' gr' ≤ C)
    (he : ∀ i, reduced Δ gl gr φ r n *ᵥ vec x i = (e i : ℂ) • vec x i)
    (hf : ∀ j, reduced Δ gl' gr' φ' r' n *ᵥ vec y j = (f j : ℂ) • vec y j)
    : ((cost C:ℂ) • rho (boltzmann (fun k => -b*f k)) (vec y) -
      rho (boltzmann (fun k => -b*e k)) (vec x)).PosSemidef := by
  have ht := compare_ends b 0 Δ gl gr φ gl' gr' φ' r r' h h'
    (basis_projection x) (fun i => sector_gibbs_action b 0 Δ gl gr φ r x i _ (he i)) (lift_unit x)
    (basis_projection y) (fun j => sector_gibbs_action b 0 Δ gl' gr' φ' r' y j _ (hf j)) (lift_unit y)
  simp only [zero_mul,add_zero] at ht
  exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ht)

open Filter AnnalsGibbs.Inversion
open scoped Topology
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, Nonempty (ι L)]
def thermal (b : ℝ) (e : ∀ L, ι L → ℝ) : Prob.Weights ι where
  p L := boltzmann (fun i => -b*e L i)
  pos _ := boltzmann_nonneg _
  total := Eventually.of_forall fun _ => sum_boltzmann _

#print axioms gibbs_domination
#print axioms thermal
end XXZ.StringsIX.Boundary
end
