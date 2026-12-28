import StringsIX.ReturnIXSpin
import StringsIX.CoreMirror

/-! Spin reversal for the free finite-volume Gibbs state. The field
changes sign, while each nearest-neighbor XXZ interaction stays fixed.
In particular the partition functions at z and -z agree. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open XXZ.StringsIX.Resonance.Model
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 590000
variable {n : ℕ}

theorem invert_involutive (n : ℕ) : Function.Involutive (invertBits (n:=n)) := by
  intro x
  funext k
  simp only [invertBits,Bool.not_not]

def invertPerm (n : ℕ) : Equiv.Perm (Bits n) :=
  ⟨invertBits,invertBits,invert_involutive n,invert_involutive n⟩

def reversal (n : ℕ) : Physical n ≃ₐ[ℝ] Physical n :=
  Matrix.reindexAlgEquiv ℝ ℂ (invertPerm n)

theorem reversal_entry (A : Physical n) (x y : Bits n) :
    reversal n A x y = A (invertBits x) (invertBits y) := rfl

theorem reversal_norm (A : Physical n) : ‖reversal n A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (Matrix.reindexStarAlgEquiv ℂ ℂ (invertPerm n)) A

theorem reversal_trace (A : Physical n) : (reversal n A).trace = A.trace :=
  Equiv.sum_comp (invertPerm n) (fun x => A x x)

theorem reversal_twice (A : Physical n) : reversal n (reversal n A) = A := by
  ext x y
  rw [reversal_entry,reversal_entry,invert_involutive n x,invert_involutive n y]

private theorem single_spin (a b x y : Bool) :
    Matrix.single a b (1:ℂ) (!x) (!y) = Matrix.single (!a) (!b) (1:ℂ) x y := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp [Matrix.single_apply]

theorem reversal_E (n i : ℕ) (a b : Bool) :
    reversal n (E n i a b) = E n i (!a) (!b) := by
  ext x y
  simp only [reversal_entry,E,tensor,Matrix.of_apply,invertBits]
  refine prod_congr rfl fun k _ => ?_
  by_cases h : k.val = i
  · rw [ite_eq_left h,ite_eq_left h,single_spin]
  simp [h,Matrix.one_apply]

theorem reversal_Sz (n i : ℕ) : reversal n (Sz n i) = -Sz n i := by
  simp only [Sz,map_smul,map_sub,reversal_E,Bool.not_false,Bool.not_true,
    ←smul_neg,neg_sub]

theorem reversal_field (n i : ℕ) (z : ℝ) :
    reversal n (field z n i) = field (-z) n i := by
  rw [field,field,map_smul,reversal_Sz,smul_neg,neg_smul,neg_neg,neg_neg]

theorem reversal_pair (n i j : ℕ) (b Δ : ℝ) :
    reversal n (pair b Δ 0 n i j) = pair b Δ 0 n i j := by
  simp only [pair,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,star_one,one_smul,
    map_smul,map_add,map_sub,map_mul,reversal_E,reversal_Sz,map_one,Bool.not_false,
    Bool.not_true,neg_mul_neg]
  rw [add_comm (E n i true false * _)]

theorem reversal_free (n : ℕ) (b z Δ : ℝ) :
    reversal n (freeExponent b z Δ n) = freeExponent b (-z) Δ n := by
  rw [free_sum,free_sum,map_add,map_sum,map_sum]
  simp only [reversal_field,reversal_pair]

theorem reversal_exp (n : ℕ) (b z Δ : ℝ) :
    reversal n (NormedSpace.exp (freeExponent b z Δ n)) =
      NormedSpace.exp (freeExponent b (-z) Δ n) := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have hc : Continuous (reversal n) :=
    (reversal n).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [NormedSpace.map_exp _ hc,reversal_free]

theorem reversal_partition (n : ℕ) (b z Δ : ℝ) :
    (NormedSpace.exp (freeExponent b z Δ n)).trace =
      (NormedSpace.exp (freeExponent b (-z) Δ n)).trace := by
  rw [← reversal_exp n b z Δ,reversal_trace]

theorem reversal_state (n : ℕ) (b z Δ : ℝ) :
    reversal n (state (freeExponent b z Δ n)) = state (freeExponent b (-z) Δ n) := by
  have sc (a : ℂ) (X : Physical n) : reversal n (a • X) = a • reversal n X := rfl
  rw [state,state,normalized,normalized,sc,reversal_partition n b z Δ,reversal_exp]

theorem reversal_mean (b z Δ : ℝ) (A : Physical n) :
    Centered.mean (freeExponent b z Δ n) A =
      Centered.mean (freeExponent b (-z) Δ n) (reversal n A) := by
  rw [Centered.mean,Centered.mean,← reversal_trace (state (freeExponent b z Δ n) * A),
    map_mul,reversal_state]

#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.reversal_pair
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.reversal_free
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.reversal_partition
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.reversal_state
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.reversal_mean
end XXZ.AnnalsGibbs.Gibbs.Bond
end
