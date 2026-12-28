/- Port of this project's lean/XXZ/BethePairedInterpolation.lean with BethePairedPolynomial to Lean 4.36. -/
import XXZ.FcSiteInterpolation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Topology.Instances.Matrix

noncomputable section
open Complex Filter Matrix
open scoped Topology
namespace XXZ.Bethe

/-- Coefficients of a transfer eigenvalue polynomial in the crossing variable. -/
def evalTransferCoeffs {L : ℕ} (c : Fin (L+1) → ℂ) (x : ℂ) : ℂ :=
  ∑ j, x^j.val * c j

private theorem evalTransferCoeffs_sum {L : ℕ} (c : Fin (L+1) → ℂ) (x : ℂ) :
    (∑ j, x^j.val * c j) = evalTransferCoeffs c x := rfl

/-- The anchor is row zero. For each site the subtraction of its two quadratic
equations gives a linear equation on the difference of the coefficients. -/
private def siteDifferenceMatrix {L : ℕ} (x : Fin (L+1) → ℂ) (v a b : Fin L → ℂ) :
    Matrix (Fin (L+1)) (Fin (L+1)) ℂ :=
  fun i j => Fin.cases ((x 0)^j.val) (fun k => a k*(x k.succ)^j.val + b k*(v k)^j.val) i

private theorem limit_matrix_invertible {L : ℕ} (x : Fin (L+1) → ℂ) (v a : Fin L → ℂ)
    (hx : Function.Injective x) (ha : ∀ i, a i≠0) : (siteDifferenceMatrix x v a 0).det≠0 := by
  let d : Fin (L+1) → ℂ := Fin.cases 1 a
  have mat : siteDifferenceMatrix x v a 0 = diagonal d * vandermonde x := by
    ext i j
    rw [diagonal_mul,vandermonde_apply]
    cases i using Fin.cases <;> simp [d,siteDifferenceMatrix]
  rw [mat,det_mul,det_diagonal]
  apply mul_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hx)
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases i using Fin.cases <;> simp [d,ha]

private theorem difference_in_kernel {L : ℕ} (p q : Fin (L+1) → ℂ)
    (x : Fin (L+1) → ℂ) (v : Fin L → ℂ)
    (anchor : evalTransferCoeffs p (x 0)=evalTransferCoeffs q (x 0))
    (products : ∀ i, evalTransferCoeffs p (v i)*evalTransferCoeffs p (x i.succ) =
      evalTransferCoeffs q (v i)*evalTransferCoeffs q (x i.succ)) :
    (siteDifferenceMatrix x v (fun i => evalTransferCoeffs p (v i))
      (fun i => evalTransferCoeffs q (x i.succ))).mulVec (p-q)=0 := by
  funext i
  change (∑ j, _ * (p j-q j))=0
  cases i using Fin.cases with
  | zero =>
    simpa only [siteDifferenceMatrix,Fin.cases_zero,mul_sub,Finset.sum_sub_distrib,
      evalTransferCoeffs_sum,sub_eq_zero] using anchor
  | succ i =>
    simp only [siteDifferenceMatrix,Fin.cases_succ,add_mul,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,evalTransferCoeffs_sum]
    linear_combination products i

/-- Local uniqueness at the paired lattice does not require eigenvalue branches
to be differentiable. At the fused point the linear system for their
difference is a Vandermonde matrix with nonzero row factors. -/
theorem eventually_unique_paired_site_eigenvalue {T : Type*} {f : Filter T} {L : ℕ}
    (x : T → Fin (L+1) → ℂ) (v : T → Fin L → ℂ)
    (p q : T → Fin (L+1) → ℂ) (x₀ : Fin (L+1) → ℂ) (v₀ a₀ : Fin L → ℂ)
    (sites : ∀ j, Tendsto (fun s => x s j) f (𝓝 (x₀ j)))
    (centers : ∀ j, Tendsto (fun s => v s j) f (𝓝 (v₀ j)))
    (distinct : Function.Injective x₀) (nonzero : ∀ i, a₀ i≠0)
    (high : ∀ i, Tendsto (fun s => evalTransferCoeffs (p s) (v s i)) f (𝓝 (a₀ i)))
    (low : ∀ i : Fin L, Tendsto (fun s => evalTransferCoeffs (q s) (x s i.succ)) f (𝓝 0))
    (anchor : ∀ᶠ s in f, evalTransferCoeffs (p s) (x s 0) = evalTransferCoeffs (q s) (x s 0))
    (products : ∀ᶠ s in f, ∀ i, evalTransferCoeffs (p s) (v s i)*evalTransferCoeffs (p s) (x s i.succ) =
      evalTransferCoeffs (q s) (v s i)*evalTransferCoeffs (q s) (x s i.succ)) :
    ∀ᶠ s in f, p s=q s := by
  let H := fun s => siteDifferenceMatrix (x s) (v s) (fun i => evalTransferCoeffs (p s) (v s i))
    (fun i => evalTransferCoeffs (q s) (x s i.succ))
  have ht : Tendsto H f (𝓝 (siteDifferenceMatrix x₀ v₀ a₀ 0)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    cases i using Fin.cases with
    | zero => exact (sites 0).pow j.val
    | succ i =>
      change Tendsto (fun s => _ * _ + _ * _) f (𝓝 (a₀ i*(x₀ i.succ)^j.val+0*(v₀ i)^j.val))
      exact ((high i).mul ((sites i.succ).pow j.val)).add ((low i).mul ((centers i).pow j.val))
  have nd := limit_matrix_invertible x₀ v₀ a₀ distinct nonzero
  have good : ∀ᶠ s in f, (H s).det≠0 := (continuous_id.matrix_det.continuousAt.tendsto.comp ht).eventually_ne nd
  filter_upwards [good,anchor,products] with s hs ha he
  exact sub_eq_zero.mp (eq_zero_of_mulVec_eq_zero hs (difference_in_kernel (p s) (q s) (x s) (v s) ha he))

open Polynomial
theorem evalTransferCoeffs_of_polynomial {L : ℕ} (P : ℂ[X]) (hd : P.natDegree≤L) (x : ℂ) :
    evalTransferCoeffs (fun i : Fin (L+1) => P.coeff i.val) x=P.eval x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),←Fin.sum_univ_eq_sum_range]
  simp [evalTransferCoeffs,mul_comm]
end XXZ.Bethe
