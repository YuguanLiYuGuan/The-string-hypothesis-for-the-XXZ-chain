import StringsIX.BoundaryCompare
import StringsIX.BoundaryState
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

abbrev vec (x : SectorBasis I n m) (i : I) := ofLp (liftVector (x i))

theorem orth (x : SectorBasis I n m) (i j : I) :
    star (vec x i) ⬝ᵥ vec x j = if i=j then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp x.orthonormal) i j
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
  rw [← h,dotProduct,dotProduct,← Fintype.sum_subtype_add_sum_subtype
    (fun w : Bits n => Bethe.numberDown w = m)]
  rw [add_comm,Finset.sum_eq_zero (fun j _ => by simp [vec,liftVector,j.property]),zero_add]
  exact sum_congr rfl fun j _ => by simp [vec,liftVector,j.property]

theorem expansion (x : SectorBasis I n m) (y : SectorBasis J n m) (i : I) :
    (∑ j, (star (vec y j) ⬝ᵥ vec x i) • vec y j) = vec x i := by
  have h := congrArg (fun A => A *ᵥ vec x i) ((basis_projection y).symm.trans (basis_projection x))
  simp only [sum_mulVec,ket,rank_one] at h
  change (∑ j, (star (vec y j) ⬝ᵥ vec x i) • vec y j) =
    ∑ k, (star (vec x k) ⬝ᵥ vec x i) • vec x k at h
  simpa only [orth,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,ite_true] using h

def cost (C : ℝ) := (((Real.exp (uniformCost C/2))^2)^2)^2

variable [Nonempty I] [Nonempty J]
theorem transfer_mean (x : SectorBasis I n m) (y : SectorBasis J n m)
    (e : I → ℝ) (f : J → ℝ) (b Δ gl gr φ gl' gr' φ' C : ℝ) (r r' : Bool)
    (h : bound b 0 Δ gl gr ≤ C) (h' : bound b 0 Δ gl' gr' ≤ C)
    (he : ∀ i, reduced Δ gl gr φ r n *ᵥ vec x i = (e i : ℂ) • vec x i)
    (hf : ∀ j, reduced Δ gl' gr' φ' r' n *ᵥ vec y j = (f j : ℂ) • vec y j)
    (A : Product.Physical n) (d : J → ℂ) (ha : ∀ j, A *ᵥ vec y j = d j • vec y j) :
    ∑ i, boltzmann (fun k => -b * e k) i * ‖star (vec x i) ⬝ᵥ (A *ᵥ vec x i)‖ ≤
      cost C * ∑ j, boltzmann (fun k => -b * f k) j * ‖d j‖ := by
  have ht := compare_ends b 0 Δ gl gr φ gl' gr' φ' r r' h h'
    (basis_projection x) (fun i => sector_gibbs_action b 0 Δ gl gr φ r x i _ (he i)) (lift_unit x)
    (basis_projection y) (fun j => sector_gibbs_action b 0 Δ gl' gr' φ' r' y j _ (hf j)) (lift_unit y)
  simp only [zero_mul,add_zero] at ht
  have hc : ((cost C:ℂ) • rho (boltzmann (fun k => -b*f k)) (vec y) -
      rho (boltzmann (fun k => -b*e k)) (vec x)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ht)
  have hp : ∀ i, 0 ≤ boltzmann (fun k => -b*e k) i :=
    fun i => div_nonneg (Real.exp_pos _).le (sum_weight_pos _).le
  exact diagonal_bound hp (expansion x y) ha (sector_weights (orth y) hc)

#print axioms orth
#print axioms expansion
#print axioms transfer_mean
end XXZ.StringsIX.Boundary
end
