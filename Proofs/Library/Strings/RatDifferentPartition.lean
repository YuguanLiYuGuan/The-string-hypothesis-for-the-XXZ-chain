import StringsIX.RatDifferentTrace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Trace

/-! At b=0 the ordinary spins carry an arbitrary real diagonal
charge Q; the added d-dimensional factor carries k-(d-1)/2.
Cancel the ordinary partition function before taking the limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Partition
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Z (w : ι → ℝ) : ℂ :=
  Matrix.trace (NormedSpace.exp (Matrix.diagonal (fun i => (w i:ℂ))))

theorem sum (w : ι → ℝ) : Z w = ((∑ i, Real.exp (w i):ℝ):ℂ) := by
  rw [Z,Matrix.exp_diagonal,Matrix.trace_diagonal,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.coe_exp,← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp]

theorem nonzero [Nonempty ι] (w : ι → ℝ) : Z w ≠ 0 := by
  rw [sum]
  exact ofReal_ne_zero.mpr (Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

def ratio (Q : ι → ℝ) (z : ℝ) (d : ℕ) :=
  Z (fun p : ι × Fin d => z*(Q p.1 + (p.2.val-((d:ℝ)-1)/2))) /
    Z (fun i => z*Q i)

theorem ratio_eq [Nonempty ι] (Q : ι → ℝ) (z : ℝ) (d : ℕ) :
    ratio Q z d = (trace z d:ℂ) := by
  rw [ratio,div_eq_iff (nonzero _),sum,sum,trace,←Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [Fintype.sum_prod_type,mul_comm,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun k => Real.exp (z*(k-((d:ℝ)-1)/2))),Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_add,Real.exp_add]

theorem limit (Q : ∀ R : ℕ, (Fin R → Bool) → ℝ) (z : ℝ) (d : ℕ)
    (h : Tendsto (fun R => ratio (Q R) z d) atTop (𝓝 a)) :
    a = (trace z d:ℂ) := by
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (Eventually.of_forall fun R => (ratio_eq (Q R) z d).symm))

end Partition

#print axioms XXZ.AnnalsGibbs.Distinct.Partition.sum
#print axioms XXZ.AnnalsGibbs.Distinct.Partition.nonzero
#print axioms XXZ.AnnalsGibbs.Distinct.Partition.ratio_eq
#print axioms XXZ.AnnalsGibbs.Distinct.Partition.limit
end XXZ.AnnalsGibbs.Distinct
end
