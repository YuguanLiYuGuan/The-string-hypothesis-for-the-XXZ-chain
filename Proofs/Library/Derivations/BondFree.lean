import AFOBondMargins
import ProofPressureTrace
import AnnalsGibbs.ClaudeTBATayP2

/-! Identify the independent-bond expression on an open interval with
the free Gibbs mean on the real axis. The scalar shift from the bonds and
the normalizing power from the product law cancel in the quotient. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Matrix
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {N R k d l : ℕ}
open Bethe XXZ.AnnalsGibbs.Distinct.ColumnTrace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid

open Gibbs

theorem product_trace_insert (z : ℝ) (X Y : Product.Physical R)
    (hc : Commute (z • centeredNumber R) Y) :
    expected z (X * NormedSpace.exp Y) =
      Matrix.trace (NormedSpace.exp (z • centeredNumber R + Y) * X) /
        (spinSum z : ℂ) ^ R := by
  rw [Matrix.exp_add_of_commute _ _ hc,hc.exp.eq,Matrix.mul_assoc,
    Matrix.trace_mul_comm (NormedSpace.exp Y),Matrix.mul_assoc,← charge_eq,Grid.gibbs_diag]
  simp only [expected,law_entry,Matrix.trace,diag_apply,diagonal_mul,Finset.sum_div]
  exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _

theorem raw_insert (z Δ b : ℝ) (X : Product.Physical R) (U : Finset (Fin R))
    (h : IsSelfAdjoint (Pressure.raw z Δ U b)) :
    mean z Δ X U (fun _ => (b:ℂ) * scale Δ) = Centered.mean (Pressure.raw z Δ U b) X := by
  have hc : Commute (z • centeredNumber R) (Pressure.bonds b Δ U) := by
    rw [centeredNumber, ← totalSz_eq]
    exact (Commute.sum_right _ _ _ fun i _ =>
      totalSz_pair b Δ 0 i.isLt (finRotate R i).isLt).neg_left.smul_left z
  have hy : H Δ U (fun _ => (b:ℂ) * scale Δ) =
      (((b * (U.card:ℝ) * Δ:ℝ):ℂ) • (1 : Product.Physical R)) + Pressure.bonds b Δ U := by
    rw [H,← Finset.smul_sum]
    exact Pressure.scaled_part b Δ U
  have hg := ((Commute.one_right (z • centeredNumber R)).smul_right
    ((b * (U.card:ℝ) * Δ:ℝ):ℂ)).add_right hc
  have hn := pow_ne_zero R (Complex.ofReal_ne_zero.mpr (spinSum_pos z).ne')
  rw [mean,Z,evaluate,hy,product_trace_insert z _ _ hg,Pressure.product_trace z _ hg,
    div_div_div_cancel_right₀ hn,add_left_comm,← Pressure.raw,exp_scalar,smul_mul_assoc,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),trace_real h,
    Centered.mean,state,Gibbs.normalized,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,
    div_eq_inv_mul,Gibbs.partition]

theorem core_free (z Δ b : ℝ) (X : Product.Physical R) (hr : 0 < R) :
    mean z Δ X (core R R) (fun _ => (b:ℂ) * scale Δ) = Centered.mean (freeExponent b z Δ R) X := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have he : core (m+1) (m+1) = Pressure.interval m := by
    ext i
    simp only [core,Pressure.interval,mem_filter,mem_erase,mem_univ,true_and,and_true,
      ne_eq,Fin.ext_iff,Fin.val_last]
    omega
  rw [he,raw_insert z Δ b X _ (by rw [Pressure.interval_raw]; exact free_self ..),
    Pressure.interval_raw]

theorem core_free_derivative (z Δ : ℝ) (X : Product.Physical R) (hr : 0 < R) (k : ℕ) :
    iteratedDeriv k (fun b : ℝ => Centered.mean (freeExponent b z Δ R) X) 0 =
    iteratedDeriv k (fun b : ℂ => mean z Δ X (core R R) (fun _ => b * (scale Δ : ℂ))) 0 := by
  have ha : AnalyticAt ℂ (fun b : ℂ => mean z Δ X (core R R) (fun _ => b * (scale Δ : ℂ))) 0 := by
    let w := fun _ : Fin R => (scale Δ : ℂ)
    have hb : AnalyticAt ℂ (fun b : ℂ => b • w) 0 := analyticAt_id.smul analyticAt_const
    have hc : AnalyticAt ℂ (mean z Δ X (core R R)) ((fun b : ℂ => b • w) 0) := by
      simp only [zero_smul]
      exact analytic_mean ..
    exact AnalyticAt.comp (f:=fun b : ℂ => b • w) (x:=0) hc hb
  rw [← TBA.Taylor.iteratedDeriv_real k ha.contDiffAt]
  exact congrArg (fun f : ℝ → ℂ => iteratedDeriv k f 0)
    (funext fun b => (core_free z Δ b X hr).symm)

#print axioms core_free_derivative
end XXZ.StringsIX.FiniteDifference.Bonds
end
