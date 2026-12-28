import StringsIX.CoreLocal
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Spatial reflection of the free finite Gibbs state, including a
nonzero tilt. The endpoint return means in the two passes coincide.
Matrix.reindexAlgEquiv and Matrix.reindexStarAlgEquiv from mathlib. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

def reflect (n : ℕ) : Physical n ≃ₐ[ℝ] Physical n :=
  Matrix.reindexAlgEquiv ℝ ℂ (words (order true n)).symm

theorem reflect_norm {n : ℕ} (A : Physical n) : ‖reflect n A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (Matrix.reindexStarAlgEquiv ℂ ℂ (words (order true n)).symm) A

theorem reflect_E {n i : ℕ} (hi : i < n) (a b : Bool) :
    reflect n (E n i a b) = E n (n-1-i) a b := by
  ext x y
  change (∏ k : Fin n, (if k.val = i then Matrix.single a b (1:ℂ) else 1)
      (x (Fin.rev k)) (y (Fin.rev k))) = _
  rw [E,tensor,Matrix.of_apply,← Equiv.prod_comp (Fin.revPerm (n:=n))
    (fun k => (if k.val = n-1-i then Matrix.single a b (1:ℂ) else 1) (x k) (y k))]
  apply prod_congr rfl
  intro k _
  have h : k.val = i ↔ (Fin.revPerm k).val = n-1-i := by
    simp only [Fin.revPerm_apply,Fin.val_rev]
    omega
  simp only [h,Fin.revPerm_apply]

theorem reflect_Sz {n i : ℕ} (hi : i < n) : reflect n (Sz n i) = Sz n (n-1-i) := by
  simp only [Sz,map_smul,map_sub,reflect_E hi]

theorem symmetric_pair (n : ℕ) {i j : ℕ} (h : i ≠ j) (b Δ : ℝ) :
    pair b Δ 0 n i j = pair b Δ 0 n j i := by
  simp only [pair,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,star_one,one_smul]
  rw [(E_commute h false true true false).eq,(E_commute h true false false true).eq,
    (Sz_away h).Sz_comm.eq,add_comm (E n j true false * _)]

theorem reflect_pair {n i : ℕ} (hi : i < n-1) (b Δ : ℝ) :
    reflect n (pair b Δ 0 n i (i+1)) = pair b Δ 0 n (n-1-1-i) (n-1-1-i+1) := by
  rw [symmetric_pair n (i:=n-1-1-i) (j:=n-1-1-i+1) (by omega)]
  have h₁ : i < n := by omega
  have h₂ : i+1 < n := by omega
  simp only [pair,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,star_one,one_smul,
    map_smul,map_add,map_sub,map_mul,reflect_E h₁,reflect_E h₂,reflect_Sz h₁,reflect_Sz h₂,map_one]
  rw [show n-1-1-i+1 = n-1-i by omega, show n-1-1-i = n-1-(i+1) by omega]

theorem reflect_free (n : ℕ) (b z Δ : ℝ) :
    reflect n (freeExponent b z Δ n) = freeExponent b z Δ n := by
  rw [free_sum,map_add,map_sum,map_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← sum_range_reflect (fun i => field z n i) n]
    exact sum_congr rfl fun i hi => by
      rw [field,field,map_smul,reflect_Sz (mem_range.mp hi)]
  rw [← sum_range_reflect (fun i => pair b Δ 0 n i (i+1)) (n-1)]
  exact sum_congr rfl fun i hi => reflect_pair (mem_range.mp hi) b Δ

theorem reflect_trace {n : ℕ} (A : Physical n) :
    (reflect n A).trace = A.trace :=
  Equiv.sum_comp (words (order true n)) (fun x => A x x)

theorem reflect_mean {n : ℕ} (b z Δ : ℝ) (A : Physical n) :
    Centered.mean (freeExponent b z Δ n) (reflect n A) =
    Centered.mean (freeExponent b z Δ n) A := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have hc : Continuous (reflect n) :=
    (reflect n).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have he : reflect n (NormedSpace.exp (freeExponent b z Δ n)) =
      NormedSpace.exp (freeExponent b z Δ n) := by
    rw [NormedSpace.map_exp _ hc,reflect_free]
  have hs : reflect n (state (freeExponent b z Δ n)) = state (freeExponent b z Δ n) := by
    have sc (a : ℂ) (X : Physical n) : reflect n (a • X) = a • reflect n X := rfl
    rw [state,normalized,sc,he]
  rw [Centered.mean,Centered.mean,← reflect_trace (state _ * A),map_mul,hs]

#print axioms reflect_mean
end XXZ.AnnalsGibbs.Gibbs.Bond
end
