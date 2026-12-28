import XXZ.PhaseThreeDyadic
import XXZ.PhaseThreeProduct
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Step 61, fixed real specialization, §3. The only instances needed
for the compressed Hamiltonian are symmetric **real** matrices. -/
noncomputable section
open Filter Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem golden_thompson_real (A B : Matrix ι ι ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (exp (A+B)).trace ≤ (exp A * exp B).trace := by
  have hl := (product_limit A B).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide))
  have hc : Continuous (Matrix.trace : Matrix ι ι ℝ → ℝ) := continuous_id.matrix_trace
  refine le_of_tendsto (hc.continuousAt.tendsto.comp hl) (Eventually.of_forall fun k => ?_)
  let r := ((↑(2^k : ℕ) : ℝ))⁻¹
  have hs (X : Matrix ι ι ℝ) (h : Xᵀ = X) : (exp (r • X))ᵀ = exp (r • X) := by
    rw [← Matrix.exp_transpose,transpose_smul,h]
  have he (X : Matrix ι ι ℝ) : exp (r • X)^(2^k) = exp X := by
    apply (Matrix.exp_nsmul (2^k) (r • X)).symm.trans
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    have hn : ((2^k:ℕ):ℝ) ≠ 0 := by positivity
    rw [show ((2^k:ℕ):ℝ)*r = 1 from mul_inv_cancel₀ hn,one_smul]
  exact ((trace_dyadic k).2 _ _ (hs A hA) (hs B hB)).trans_eq (by rw [he,he])

end XXZ.Step61
