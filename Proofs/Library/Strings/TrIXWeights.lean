import StringsIX.TrIXTrace
import StringsIX.CumulIXPeriod

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}

open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid

theorem real_transport (b z Δ ε x : ℝ) (n : ℕ) (A : Physical n) :
    mean (freeExponent b z Δ n) (NormedSpace.exp ((ε*(x:ℂ)) • Energy.bonds Δ n) * A) =
      (partition (freeExponent b z Δ n) : ℂ)⁻¹ *
      (NormedSpace.exp (freeExponent (b+ε*x) z Δ n) * A).trace := by
  have hs : ((ε:ℂ)*(x:ℂ)) • Energy.bonds Δ n = (ε*x:ℝ) • Energy.bonds Δ n := by
    rw [← Complex.ofReal_mul]
    exact Complex.coe_smul _ _
  unfold mean state Gibbs.normalized
  rw [hs,Matrix.smul_mul,trace_smul,smul_eq_mul,←mul_assoc,
    free_split,free_split,add_smul,←add_assoc,Matrix.exp_add_of_commute
      (z • centeredNumber n + b • Energy.bonds Δ n) _
      (((commutes z Δ n).add_left ((Commute.refl _).smul_left b)).smul_right (ε*x))]
  rfl

theorem part_real (b z Δ ε x : ℝ) (n : ℕ) :
    part b z Δ ε n x = (Real.exp (freeLog (b+ε*x) z Δ n - freeLog b z Δ n) : ℂ) := by
  rw [part,numerator,real_transport,Pi.one_apply,mul_one,Cumulant.trace_real (free_self ..),
    freeLog,freeLog,Real.exp_sub,Real.exp_log (partition_pos (free_self ..)),
    Real.exp_log (partition_pos (free_self ..)),Complex.ofReal_div,div_eq_mul_inv,mul_comm]

theorem num_real (b z Δ ε x : ℝ) (P : ChainOp) (n : ℕ) :
    numerator b z Δ ε P n x = mean (freeExponent (b+ε*x) z Δ n) (P n) * part b z Δ ε n x := by
  rw [numerator,real_transport,part,numerator,real_transport,Pi.one_apply,mul_one,
    Cumulant.trace_real (free_self ..)]
  unfold mean state Gibbs.normalized
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul]
  have h : (partition (freeExponent (b+ε*x) z Δ n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (partition_pos (free_self ..)).ne'
  unfold partition at *
  field_simp

#print axioms real_transport
#print axioms part_real
#print axioms num_real
end XXZ.StringsIX.TraceLimit
end
