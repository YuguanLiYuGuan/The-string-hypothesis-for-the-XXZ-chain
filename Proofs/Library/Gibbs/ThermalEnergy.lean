import AnnalsGibbs.ThermalBasis
import AnnalsGibbs.BondSector

/-! The dimensionless energy does not depend on the choice of J.
When conditioning on one spin sector, the field produces a common
scalar shift z(m-L/2), which cancels from the normalized weights. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset WithLp Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 900000

variable {n m : ℕ} {I : Type} [Fintype I]
def reduced (Δ gL gR φ : ℝ) (periodic : Bool) (n : ℕ) :=
  dimensionless 1 0 gL gR Δ φ periodic n

theorem reduced_eq (J h hL hR Δ φ : ℝ) (periodic : Bool) (hJ : J ≠ 0) (n : ℕ) :
    dimensionless J h hL hR Δ φ periodic n = reduced Δ (hL/J) (hR/J) φ periodic n := by
  have e := exponent_eq J h hL hR (-1) 0 Δ φ periodic hJ n
  have f := exponent_eq 1 0 (hL/J) (hR/J) (-1) 0 Δ φ periodic one_ne_zero n
  simp only [neg_neg, one_smul, zero_smul, add_zero, div_one] at e f
  exact e.symm.trans f

theorem sector_gibbs_action (b z Δ gL gR φ : ℝ) (periodic : Bool)
    (basis : SectorBasis I n m) (i : I) (E : ℝ)
    (he : reduced Δ gL gR φ periodic n *ᵥ ofLp (liftVector (basis i)) =
      (E:ℂ) • ofLp (liftVector (basis i))) :
    exponent b z Δ gL gR φ periodic n *ᵥ ofLp (liftVector (basis i)) =
      ((-b*E + z*((m:ℝ)-n/2):ℝ):ℂ) • ofLp (liftVector (basis i)) := by
  have h := exponent_eq 1 0 gL gR b 0 Δ φ periodic one_ne_zero n
  simp only [div_one,zero_smul,add_zero] at h
  apply field_shift (i:=i) (x:=fun j => liftVector (basis j)) (basis_projection basis)
  rw [h,smul_mulVec,show dimensionless 1 0 gL gR Δ φ periodic n =
    reduced Δ gL gR φ periodic n by rfl,he,Complex.ofReal_mul,← smul_eq_mul,smul_assoc]
  rfl

#print axioms reduced_eq
#print axioms sector_gibbs_action
end XXZ.AnnalsGibbs.Gibbs.Bond
end
