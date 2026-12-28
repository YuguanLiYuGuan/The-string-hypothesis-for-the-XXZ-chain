import AnnalsGibbs.GibbsLocality

/-! Particle number. If an insertion changes the charge by a fixed real
amount, imaginary-time conjugation by a commuting exponent preserves the
change. Multiplication by the adjoint cancels it. Commute.exp_right and
Commute.smul_right are from mathlib4 v4.36.0 (Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n : ℕ} {N K U : Physical n} {a : ℝ}

theorem conjugate_charge (hk : Commute N K)
    (hu : N * U - U * N = (a:ℂ) • U) (u : ℝ) :
    N * conjugate K U u - conjugate K U u * N = (a:ℂ) • conjugate K U u := by
  have hl := (hk.neg_right.smul_right u).exp_right
  have hr := (hk.smul_right u).exp_right
  have h := congrArg (fun X : Physical n =>
    NormedSpace.exp (u • (-K)) * X * NormedSpace.exp (u • K)) hu
  simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.mul_assoc] at h
  unfold conjugate
  rw [← Matrix.mul_assoc N, ← Matrix.mul_assoc N, hl.eq,
    Matrix.mul_assoc _ (NormedSpace.exp (u • K)) N, ← hr.eq]
  simp only [Matrix.mul_assoc]
  exact h

theorem charge_mul_adjoint_commute (hn : IsSelfAdjoint N)
    (hu : N * U - U * N = (a:ℂ) • U) : Commute N (U * Uᴴ) := by
  have hN : Nᴴ = N := hn
  have hu' := congrArg Matrix.conjTranspose hu
  simp only [conjTranspose_sub, conjTranspose_mul, hN, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal] at hu'
  have he : (N * U - U * N) * Uᴴ = U * (Uᴴ * N - N * Uᴴ) := by
    rw [hu, hu', smul_mul_assoc, mul_smul_comm]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc U N, sub_left_inj,
    Matrix.mul_assoc N, ← Matrix.mul_assoc U] at he
  exact he

theorem conjugate_mul_adjoint_commute (hn : IsSelfAdjoint N) (hk : Commute N K)
    (hu : N * U - U * N = (a:ℂ) • U) (u : ℝ) :
    Commute N (conjugate K U u * (conjugate K U u)ᴴ) :=
  charge_mul_adjoint_commute hn (conjugate_charge hk hu u)

#print axioms conjugate_charge
#print axioms charge_mul_adjoint_commute
#print axioms conjugate_mul_adjoint_commute
end XXZ.AnnalsGibbs.Gibbs
end
