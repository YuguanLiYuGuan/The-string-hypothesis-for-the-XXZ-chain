import AnnalsGibbs.TailCluster

/-! Use the similarity by the Gibbs square root on both observables.
The pairing with one such transformed observable vanishes on every
matrix fixed by the corresponding normalized trace over the block. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}

def shifted (H : Product.State) (r : Bool) (d n : ℕ) (i : Site d n) :=
  (root H n)⁻¹ * centred H r d n i * root H n

theorem centred_star (H : Product.State) (r : Bool) (i : Site d n) :
    (centred H r d n i)ᴴ = centred H r d n i := by
  have hs : (root H n)ᴴ = root H n := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  simp only [centred,conjTranspose_mul,conjTranspose_sub,conjTranspose_conjTranspose,
    conjTranspose_nonsing_inv,hs,Matrix.mul_assoc]

theorem shifted_state (hh : IsSelfAdjoint (H n)) (r : Bool) (i : Site d n) :
    state (H n) * shifted H r d n i =
      state (H n) - interval (root H) r d n i * (interval (root H) r d n i)ᴴ := by
  have hs : (root H n)ᴴ = root H n := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp (root_unit hh)
  rw [← root_eq _ hh,hs,shifted,centred,hs,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Matrix.mul_assoc (root H n) (root H n),Matrix.mul_nonsing_inv _ hi,mul_one,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hi,one_mul,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hi,mul_one]

theorem simultaneous (hh : IsSelfAdjoint (H n)) (r : Bool) (i j : Site d n) :
    (state (H n) * ((centred H r d n i)ᴴ * centred H r d n j)).trace =
    (state (H n) * shifted H r d n i * shifted H r d n j).trace := by
  have hs : (root H n)ᴴ = root H n := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp (root_unit hh)
  rw [centred_star,← root_eq _ hh,hs,shifted,shifted]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (root H n) (root H n) (root H n)⁻¹,
    Matrix.mul_nonsing_inv _ hi,mul_one,Matrix.mul_assoc _ (root H n) (root H n)⁻¹,
    Matrix.mul_nonsing_inv _ hi,mul_one,trace_mul_comm _ (root H n)]
  simp only [Matrix.mul_assoc]

def oneSide (r : Bool) (l d k : ℕ) (K : Physical (l+d+k)) :=
  (1 : Physical (l+d+k)) - ((2:ℂ)^d)⁻¹ • ∑ i, ∑ j,
    conjugate ((2:ℝ) • K) (unitBlock r l d k i j) (2:ℝ)⁻¹ * (unitBlock r l d k i j)ᴴ

theorem pull_back (K V : Physical n) :
    state K * conjugate ((2:ℝ) • K) V (2:ℝ)⁻¹ = V * state K := by
  have h2 : (2:ℝ)⁻¹ • ((2:ℝ) • K) = K := inv_smul_smul₀ (by norm_num) _
  have h : NormedSpace.exp K * NormedSpace.exp (-K) = 1 := by
    have hi := half_inv ((2:ℝ) • K)
    rwa [half,half,smul_neg,h2] at hi
  rw [state,normalized,conjugate,smul_neg,h2,smul_mul_assoc,mul_smul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,h,one_mul]

theorem oneSide_state (r : Bool) (K : Physical (l+d+k)) :
    state K * oneSide r l d k K = state K - replaceBlock r l d k (state K) := by
  simp only [oneSide, replaceBlock, Matrix.mul_sub,mul_one,mul_smul_comm,Finset.mul_sum]
  simp only [← Matrix.mul_assoc,pull_back]

#print axioms centred_star
#print axioms shifted_state
#print axioms simultaneous
#print axioms pull_back
#print axioms oneSide_state

end XXZ.AnnalsGibbs.Gibbs.Bond
end
