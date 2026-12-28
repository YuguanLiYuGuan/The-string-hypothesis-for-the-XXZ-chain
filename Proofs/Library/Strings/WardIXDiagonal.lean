import StringsIX.SeamIXFactor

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

def ad (X Y : Matrix ι ι ℂ) := X*Y-Y*X
def diagR (u : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => (u i:ℂ)

theorem adj_trace (w : ι → ℝ) (D X : Matrix ι ι ℂ) :
    (diagR w * ad D X).trace =
      ∑ i, ∑ j, ((w i:ℂ)-w j) * D i j * X j i := by
  rw [ad,Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle (diagR w) X D,
    ←trace_sub,←Matrix.sub_mul]
  rw [trace]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,diagR,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem spectral (w x : ι → ℝ) (D : Matrix ι ι ℂ) (hd : IsSelfAdjoint D) :
    (diagR w * ad D (ad D (diagR x))).trace.re =
      ∑ i, ∑ j, (w i-w j)*(x i-x j)*‖D i j‖^2 := by
  rw [adj_trace]
  have e : Dᴴ = D := hd
  simp only [Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hs : D j i = star (D i j) := by exact congrArg (fun T : Matrix ι ι ℂ => T j i) e.symm
  rw [ad,Matrix.sub_apply,diagR,Matrix.mul_diagonal,Matrix.diagonal_mul,hs]
  rw [show ((w i:ℂ)-w j)*D i j*(star (D i j)*(x i:ℂ)-(x j:ℂ)*star (D i j)) =
    (((w i-w j)*(x i-x j):ℝ):ℂ)*(D i j*star (D i j)) by push_cast; ring]
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_mul,Complex.ofReal_re]

theorem estimates (w : ι → ℝ) (X : Matrix ι ι ℂ) :
    ∑ i, ∑ j, (w i+w j)*‖X j i‖^2 =
      (diagR w * (Xᴴ * X)).trace.re + (diagR w * (X * Xᴴ)).trace.re := by
  have h (a : ℂ) : a * star a = (‖a‖^2:ℝ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [add_mul,Finset.sum_add_distrib]
  congr 1
  · simp only [trace,diag_apply,diagR,Matrix.diagonal_mul]
    simp only [Matrix.mul_apply,conjTranspose_apply,
      mul_comm (star _),h,Finset.mul_sum,← Complex.ofReal_mul,Complex.re_sum,Complex.ofReal_re]
  · rw [Finset.sum_comm]
    simp only [trace,diag_apply,diagR,Matrix.diagonal_mul]
    simp only [Matrix.mul_apply,conjTranspose_apply,
      h,Finset.mul_sum,← Complex.ofReal_mul,Complex.re_sum,Complex.ofReal_re]

#print axioms adj_trace
#print axioms spectral
#print axioms estimates
end XXZ.StringsIX.EndSpin
end
