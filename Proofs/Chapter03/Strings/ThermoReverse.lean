import StringsIX.ThermoPress
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Spin reversal proves evenness of the limiting pressure by acting
on the original free finite chain. End perturbations are treated separately. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

def reverseWord (n : ℕ) : Bits n ≃ Bits n where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def revAlg (n : ℕ) : Physical n ≃ₐ[ℝ] Physical n :=
  Matrix.reindexAlgEquiv ℝ ℂ (reverseWord n)

theorem revE (n i : ℕ) (a b : Bool) : revAlg n (E n i a b) = E n i (!a) (!b) := by
  ext x y
  change (∏ k, (if k.val=i then (Matrix.single a b (1:ℂ)) else 1) (!(x k)) (!(y k))) =
    ∏ k, (if k.val=i then (Matrix.single (!a) (!b) (1:ℂ)) else 1) (x k) (y k)
  refine prod_congr rfl fun k _ => ?_
  split <;> simp [Matrix.single_apply,Matrix.one_apply]

theorem revSz (n i : ℕ) : revAlg n (Sz n i) = -Sz n i := by
  simp [Sz,map_smul,revE,← smul_neg]

theorem revPair (n i j : ℕ) (b Δ : ℝ) : revAlg n (pair b Δ 0 n i j) = pair b Δ 0 n i j := by
  simp only [pair,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,star_one,one_smul,
    map_smul,map_add,map_sub,map_mul,revE,revSz,map_one,neg_mul_neg,Bool.not_false,Bool.not_true]
  rw [add_comm (E n i true false * _)]

theorem revFree (n : ℕ) (b z Δ : ℝ) :
    revAlg n (freeExponent b z Δ n) = freeExponent b (-z) Δ n := by
  unfold freeExponent cutExponent
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [masked,field,map_smul,revSz,apply_ite (revAlg n),revPair]

theorem revLog (n : ℕ) (b z Δ : ℝ) : freeLog b (-z) Δ n = freeLog b z Δ n := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have hc : Continuous (revAlg n) :=
    (revAlg n).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [freeLog,freeLog,partition,partition,← revFree,← NormedSpace.map_exp (revAlg n) hc]
  congr 2
  exact Equiv.sum_comp (reverseWord n).symm
    (fun x => NormedSpace.exp (freeExponent b z Δ n) x x)

theorem pressure_even (b Δ z : ℝ) : pressure b Δ (-z) = pressure b Δ z := by
  apply tendsto_nhds_unique (free_pressure b Δ (-z))
  simp only [revLog]
  exact free_pressure b Δ z

#print axioms revFree
#print axioms revLog
#print axioms pressure_even
end XXZ.AnnalsGibbs.Gibbs.Bond
end
