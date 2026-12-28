import StringsIX.ThermoPress
import StringsIX.VarIXTrace
import AnnalsGibbs.GibbsDynamics
import AnnalsGibbs.BondModel
import AnnalsGibbs.CovBond

/-! Temperature derivative of the *physical* spin trace.
The generator has the sign in the exponent (minus the Hamiltonian). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond.Energy
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {b z Δ C γ : ℝ} {L : ℕ}

def bonds (Δ : ℝ) (L : ℕ) := freeExponent 1 0 Δ L

theorem bonds_eq : bonds Δ L = ∑ i ∈ range (L-1), pair 1 Δ 0 L i (i+1) := by
  rw [bonds, free_sum, field_sum, zero_smul, zero_add]

theorem free_split (b z Δ : ℝ) (L : ℕ) :
    freeExponent b z Δ L = z • centeredNumber L + b • bonds Δ L := by
  rw [free_sum,field_sum,bonds_eq,Finset.smul_sum]
  simp only [pair,one_smul]

theorem commutes (z Δ : ℝ) (L : ℕ) : Commute (z • centeredNumber L) (bonds Δ L) := by
  rw [centeredNumber,← totalSz_eq]
  exact ((totalSz_cutExponent 1 0 Δ L 0).neg_left).smul_left _

theorem exp_derivative (b z Δ : ℝ) (L : ℕ) :
    HasDerivAt (fun x => NormedSpace.exp (freeExponent x z Δ L))
      (NormedSpace.exp (freeExponent b z Δ L) * bonds Δ L) b := by
  have h (x : ℝ) : NormedSpace.exp (freeExponent x z Δ L) =
      NormedSpace.exp (z • centeredNumber L) * NormedSpace.exp (x • bonds Δ L) := by
    rw [free_split,Matrix.exp_add_of_commute _ _ ((commutes z Δ L).smul_right x)]
  simp only [h,mul_assoc]
  exact (hasDerivAt_exp_smul_const (bonds Δ L) b).const_mul _

theorem trace_derivative (b z Δ : ℝ) (L : ℕ) :
    HasDerivAt (fun x => partition (freeExponent x z Δ L))
      (NormedSpace.exp (freeExponent b z Δ L) * bonds Δ L).trace.re b := by
  let f := Complex.reCLM.comp (Matrix.traceLinearMap (Bits L) ℝ ℂ).toContinuousLinearMap
  exact f.hasFDerivAt.comp_hasDerivAt b (exp_derivative b z Δ L)

theorem free_derivative (b z Δ : ℝ) (L : ℕ) :
    HasDerivAt (fun x => freeLog x z Δ L / L)
      ((mean (freeExponent b z Δ L) (bonds Δ L)).re / L) b := by
  have hp := partition_pos (free_self b z Δ L)
  have h := ((trace_derivative b z Δ L).log hp.ne').div_const (L : ℝ)
  unfold freeLog mean state normalized
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,← Complex.ofReal_inv,Complex.re_ofReal_mul,
      mul_comm,← div_eq_mul_inv]
  exact h

#print axioms free_derivative
end XXZ.AnnalsGibbs.Gibbs.Bond.Energy
end
