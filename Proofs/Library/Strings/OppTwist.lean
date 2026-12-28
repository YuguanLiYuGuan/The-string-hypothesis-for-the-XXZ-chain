import StringsIX.OppIXOpenPair
import StringsIX.NodeShiftIXPair
import AnnalsGibbs.PVIIISpectrum

/-! Antisymmetric spectral displacement in the twisted trace.
The denominator and twist weights are held fixed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Product.ScalarQuotient Product.PassNorm
open Complex Matrix Finset Filter WithLp
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1050000
variable {M L : ℕ}


def twistPass (M L : ℕ) (η u G z : ℂ) (φ : ℝ) : Product.Physical L :=
  (Q.twist φ ^ M)⁻¹ • ((G^L)⁻¹ • (T L M η (u+η+z/4) φ * T L M η (u-z/4) φ))

def twistW (M : ℕ) (φ : ℝ) (i : DoubleIndex M M) :=
  (Q.twist φ ^ M)⁻¹ * (Twisted.weight φ M i.1 * Twisted.weight φ M i.2)

theorem periodic_expansion (M L : ℕ) (η u G z : ℂ) (φ : ℝ) :
    twistPass M L η u G z φ =
      ∑ i, twistW M φ i • Opp.pair M L η u G z 1 i i := by
  simp only [twistPass,Twisted.T,tauWeight,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,Finset.smul_sum,Fintype.sum_prod_type,
    twistW,Opp.pair,smul_smul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

theorem periodic_normalized (M L : ℕ) (α φ : ℝ) (u z : ℂ) :
    twistPass M L (anisotropy α) u (Spin.scalar M (anisotropy α) u) z φ =
      (edge α φ L u 0 * edge α φ L u (M+1))⁻¹ •
        (fused α φ L (u+z/4) 1 M * fused α φ L (u-z/4) 0 M) := by
  rw [← coordinates,twistPass,Twisted.fused,Twisted.fused,Ends.u_succ,Ends.u_zero,Ends.u_zero,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_smul,smul_smul,add_right_comm u (z/4)]
  simp only [Nat.one_add,Nat.zero_add,edge,Ends.u_zero,pow_zero,inv_one,one_mul,
    Spin.scalar,Spin.S,mul_pow]
  congr 1
  have hn := pow_ne_zero (M+1) (twist_ne φ)
  simp only [Ends.u,mul_inv,inv_inv]
  field_simp

#print axioms periodic_expansion
#print axioms periodic_normalized
end XXZ.StringsIX.Resonance.Opp
end
