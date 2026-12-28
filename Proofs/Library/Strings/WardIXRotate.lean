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


open Unitary

theorem transport (K : Physical n) (h : IsSelfAdjoint K) :
    ∃ (U : Physical n ≃⋆ₐ[ℂ] Physical n) (x : Bits n → ℝ) (c : ℝ), 0 < c ∧
    U K = diagR x ∧ ∀ X : Physical n,
      mean K X = (diagR (fun i => c * Real.exp (x i)) * U X).trace := by
  let g : IsHermitian K := h
  let V := star g.eigenvectorUnitary
  let U := Unitary.conjStarAlgAut ℂ (Physical n) V
  let x : Bits n → ℝ := g.eigenvalues
  have ht (X : Physical n) : (U X).trace = X.trace := by
    rw [show U X = (V:Physical n) * X * star (V:Physical n) from rfl,trace_mul_cycle,
      coe_star_mul_self,Matrix.one_mul]
  have hd : U K = diagR x := g.conjStarAlgAut_star_eigenvectorUnitary
  let c := (partition K)⁻¹
  refine ⟨U,x,c,inv_pos.mpr (partition_pos h),hd,fun X => ?_⟩
  have hs : U (state K) = diagR (fun i => c * Real.exp (x i)) := by
    let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
    have he : U (NormedSpace.exp K) = NormedSpace.exp (diagR x) := by
      have hh : Continuous U.toAlgEquiv :=
        U.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
      change U.toAlgEquiv _ = _
      rw [NormedSpace.map_exp _ hh]
      exact congrArg NormedSpace.exp hd
    rw [state,Gibbs.normalized,map_smul,he,diagR,Matrix.exp_diagonal]
    ext i j
    by_cases hij : i=j <;>
      simp [diagR,hij,Complex.ofReal_exp,c,partition,Pi.coe_exp,← Complex.exp_eq_exp_ℂ,Matrix.diagonal_apply]
  rw [mean,← ht (state K * X),map_mul,hs]

#print axioms transport
end XXZ.StringsIX.EndSpin
end
