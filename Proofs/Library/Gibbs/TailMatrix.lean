import AnnalsGibbs.GibbsCenter
import AnnalsGibbs.GibbsLocality

/-! Taking the normalized trace over a block is a sum over matrix units. Both
Gibbs partition functions cancel from the resulting conjugations.
Mathlib: CFC.sqrt_mul_self and CStarRing.norm_self_mul_star. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 1100000
variable {n l d k : ℕ} {H : Product.State}

theorem unitBlock_le (r : Bool) (l d k : ℕ) (i j : Bits d) :
    ‖unitBlock r l d k i j‖ ≤ 1 := by
  let U := unitBlock r l d k i j
  have eq : U * star U * U = U := by
    simp [U,unitBlock, Matrix.star_eq_conjTranspose, join_adjoint, join_mul,
      Matrix.single_mul_single_same]
  let X := U * star U
  have hh : star X = X := by simp [X]
  have hp : X * star X = X := by rw [hh]; unfold X; rw [← mul_assoc,eq]
  have hn : ‖X * star X‖ = ‖X‖ * ‖X‖ := CStarRing.norm_self_mul_star
  rw [hp] at hn
  have h1 : ‖X‖ ≤ 1 := by nlinarith
  unfold X at h1
  rw [CStarRing.norm_self_mul_star] at h1
  change ‖U‖ ≤ 1
  nlinarith

theorem proportional (hh : IsSelfAdjoint (H n)) :
    root H n = (↑(Real.sqrt (partition (H n))⁻¹) : ℂ) • half (H n) := by
  let a := Real.sqrt (partition (H n))⁻¹
  have he : IsSelfAdjoint ((2:ℝ)⁻¹ • H n) := by
    simp [IsSelfAdjoint,star_smul,hh.star_eq]
  have h0 : 0 ≤ (a:ℂ) • half (H n) :=
    (he.exp_nonneg.posSemidef.smul (real_nonneg (Real.sqrt_nonneg _))).nonneg
  have hh' : half (H n) = (half (H n))ᴴ := he.exp_nonneg.posSemidef.isHermitian.eq.symm
  have hsq : half (H n) * half (H n) = NormedSpace.exp (H n) := by
    nth_rw 2 [hh']
    exact half_sq hh
  have ha : a*a = (partition (H n))⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr (partition_pos hh).le)
  apply Eq.trans _ (CFC.sqrt_mul_self _ h0)
  unfold root state normalized
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,ha,Complex.ofReal_inv,hsq]
  rfl

def insertTerm (K U : Physical n) :=
  let F := conjugate K U (2:ℝ)⁻¹
  F * Fᴴ

theorem transport_unit (hh : IsSelfAdjoint (H n)) (U : Physical n) :
    (root H n)⁻¹ * U * root H n = conjugate (H n) U (2:ℝ)⁻¹ := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (root_unit hh)
  apply (root_unit hh).mul_left_cancel
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h,one_mul]
  change U * root H n = root H n * (half (-(H n)) * U * half (H n))
  rw [proportional hh, smul_mul_assoc,mul_smul_comm,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,half_inv,one_mul]

theorem transport_product (hh : IsSelfAdjoint (H n)) (U : Physical n) :
    (root H n)⁻¹ * (U * (root H n * (root H n)ᴴ) * Uᴴ) * (root H n)⁻¹ =
      insertTerm (H n) U := by
  have hs : (root H n)ᴴ = root H n := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  simp only [insertTerm,← transport_unit hh,conjTranspose_mul,conjTranspose_nonsing_inv,hs,
    Matrix.mul_assoc]

def replacement (r : Bool) (l d k : ℕ) (K : Physical (l+d+k)) :=
  (1 : Physical (l+d+k)) - ((2:ℂ)^d)⁻¹ • ∑ i, ∑ j, insertTerm K (unitBlock r l d k i j)

theorem centred_eq (r : Bool) (l d k : ℕ) (hh : IsSelfAdjoint (H (l+d+k))) :
    let S := root H (l+d+k)
    let X := replaced (root H) r l d k
    S⁻¹ * (S * Sᴴ - X * Xᴴ) * S⁻¹ = replacement r l d k (H (l+d+k)) := by
  dsimp only
  have hs : (root H (l+d+k))ᴴ = root H (l+d+k) :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp (root_unit hh)
  rw [replaced_eq, Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc _ (root H _),
    Matrix.nonsing_inv_mul _ hi,one_mul,hs,Matrix.mul_nonsing_inv _ hi]
  have prod := transport_product hh
  rw [hs] at prod
  simp only [replacement,replaceBlock,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,
    prod]

#print axioms centred_eq
#print axioms transport_product
#print axioms transport_unit
#print axioms proportional
#print axioms unitBlock_le
end XXZ.AnnalsGibbs.Gibbs
end
