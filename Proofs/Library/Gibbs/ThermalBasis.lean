import AnnalsGibbs.GibbsSector
import AnnalsGibbs.BondModel

/-! From a sector orthonormal basis to the projection used in the
conditional Gibbs inequality. Mathlib v4.36.0 (Apache 2.0):
OrthonormalBasis.sum_inner_mul_inner and EuclideanSpace.inner_single_left/right. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass WithLp
open Inversion.Reorder
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {n m : ℕ} {I : Type} [Fintype I]

abbrev SectorWords (n m : ℕ) := {w : Bits n // Bethe.numberDown w = m}

abbrev SectorBasis (I : Type) [Fintype I] (n m : ℕ) :=
  OrthonormalBasis I ℂ (EuclideanSpace ℂ (SectorWords n m))

def liftVector (v : EuclideanSpace ℂ (SectorWords n m)) : Inversion.Reorder.State n :=
  toLp 2 fun w => if h : Bethe.numberDown w = m then v ⟨w,h⟩ else 0

theorem lift_norm (v : EuclideanSpace ℂ (SectorWords n m)) :
    ‖liftVector v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w : Bits n => Bethe.numberDown w = m)]
  rw [add_comm, Finset.sum_eq_zero (fun j _ => by simp [liftVector, j.property]),zero_add]
  exact sum_congr rfl fun j _ => by simp [liftVector, j.property]

theorem lift_unit (e : SectorBasis I n m) (i : I) : ‖liftVector (e i)‖ = 1 := by
  rw [lift_norm, e.norm_eq_one]

theorem basis_projection (e : SectorBasis I n m) :
    sector n m = ∑ i, ket (liftVector (e i)) := by
  ext x y
  by_cases hx : Bethe.numberDown x = m
  · by_cases hy : Bethe.numberDown y = m
    · have h := e.sum_inner_mul_inner (EuclideanSpace.single ⟨x,hx⟩ 1)
        (EuclideanSpace.single ⟨y,hy⟩ 1)
      simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
        map_one, one_mul, PiLp.single_apply, Subtype.mk.injEq] at h
      simp only [sector,diagonal_apply,Matrix.sum_apply,ket,vecMulVec_apply,
        Pi.star_apply,Complex.star_def,liftVector,ofLp_toLp,dite_eq_left hx,dite_eq_left hy]
      simpa [eq_comm,hx] using h.symm
    · have h : x ≠ y := by rintro rfl; contradiction
      simp [sector,h, Matrix.sum_apply,ket,vecMulVec_apply,Pi.star_apply,liftVector,hy]
  · simp [sector, Matrix.sum_apply,ket,vecMulVec_apply,liftVector,hx,diagonal_apply]

#print axioms lift_norm
#print axioms lift_unit
#print axioms basis_projection
end XXZ.AnnalsGibbs.Gibbs.Bond
end
