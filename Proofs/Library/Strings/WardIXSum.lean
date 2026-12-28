import StringsIX.WardIXScalar
import StringsIX.WardIXDiagonal

noncomputable section
namespace XXZ.StringsIX.EndSpin
open Complex Matrix Finset
open Filter hiding join
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Product
open XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Centered Centered.Cluster
open scoped Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n k : ℕ} {b z Δ : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonal_bound {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (x : ι → ℝ) (D X : Matrix ι ι ℂ) (hd : IsSelfAdjoint D) :
    let w := fun i => c * Real.exp (x i)
    2*t*‖(diagR w * ad D X).trace‖ ≤
      t^2*(diagR w * ad D (ad D (diagR x))).trace.re +
      ((diagR w * (Xᴴ * X)).trace.re + (diagR w * (X * Xᴴ)).trace.re) := by
  intro w
  rw [adj_trace,spectral _ _ _ hd,←estimates]
  let f := fun i j => ((w i:ℂ)-w j) * D i j * X j i
  have he : ‖∑ i, ∑ j, f i j‖ ≤ ∑ i, ∑ j, ‖f i j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le ..)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*t)).trans ?_
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term hc ht (x i) (x j) _ _

#print axioms diagonal_bound
end XXZ.StringsIX.EndSpin
end
