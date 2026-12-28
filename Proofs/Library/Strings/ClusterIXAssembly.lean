import StringsIX.ClusterIXFlow
import StringsIX.ClusterIXUnits

/-! Recover the tensor product law for charge-preserving spin matrices
by summing over unrestricted intermediate records. The transfer
operator on an empty stretch is exactly a power of the diagonal sum. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
open Bethe

theorem Preserves.identity (n : ℕ) : Preserves (1:Physical n) := by
  intro x y h
  by_cases e : x = y
  · rw [e]
  exact (h (Matrix.one_apply_ne e)).elim

theorem Preserves.unit {x y : Bits d} (h : numberDown x = numberDown y) :
    Preserves (basis x y) := by
  intro u v huv
  by_cases hu : x=u
  · subst u
    by_cases hv : y=v
    · subst v
      exact h
    exact (huv (by simp [basis,hv])).elim
  exact (huv (by simp [basis,hu])).elim

theorem Preserves.tensor {X : Physical p} {Y : Physical q} (hX : Preserves X)
    (hY : Preserves Y) : Preserves (join false X Y) := by
  intro x y h
  change X (first false p q x) (first false p q y) * Y (last false p q x) (last false p q y) ≠ 0 at h
  have hf := hX _ _ (mul_ne_zero_iff.mp h).1
  have hl := hY _ _ (mul_ne_zero_iff.mp h).2
  have hs : spinSum x = spinSum y := by
    rw [spinSum_join false,spinSum_join false,spinSum_count,spinSum_count,spinSum_count,
      spinSum_count,hf,hl]
  rw [spinSum_count,spinSum_count,sub_right_inj] at hs
  exact_mod_cast hs

theorem sum_pieces {A : Type*} [AddCommMonoid A] (f : Bits (p+q) → A) :
    ∑ x, f x = ∑ x : Bits p, ∑ y : Bits q, f ((pieces false p q).symm (x,y)) := by
  rw [← Equiv.sum_comp (pieces false p q).symm,Fintype.sum_prod_type]

namespace Flow
variable (U : Flow E G)

def operator (X : Physical d) : E →L[ℂ] E := assemble U.block X

theorem operator_basis (x y : Bits d) : U.operator (basis x y) = U.block x y := by
  unfold operator assemble
  rw [Finset.sum_eq_single x,Finset.sum_eq_single y]
  · simp [basis]
  · intro v _ hv
    simp [basis,Ne.symm hv]
  · simp
  · intro u _ hu
    simp [basis,Ne.symm hu]
  · simp

theorem operator_identity (d : ℕ) : U.operator (1:Physical d) = U.transfer ^ d := by
  have hs (n : ℕ) : U.operator (1:Physical n) = ∑ x : Bits n, U.block x x := by
    simp [operator,assemble,Matrix.one_apply,ite_smul]
  have ht : (∑ x : Bits 1, U.block x x) = U.transfer := by
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
    refine sum_congr rfl fun x _ => ?_
    rw [block,word_cons,word_nil,mul_one]
    rfl
  rw [hs]
  induction d with
  | zero =>
    rw [Fintype.sum_unique,pow_zero]
    ext v
    rw [block,word_nil]
    exact U.retract _
  | succ d ih =>
    rw [sum_pieces (p:=d) (q:=1),pow_succ,←ih,←ht,Finset.sum_mul]
    apply sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun y _ => U.block_cut x x y y rfl

theorem operator_tensor {X : Physical p} (hX : Preserves X) (Y : Physical q) :
    U.operator (join false X Y) = U.operator X * U.operator Y := by
  unfold operator assemble
  conv => rhs; simp only [Finset.sum_mul]; simp only [Finset.mul_sum]
  rw [sum_pieces (p:=p) (q:=q)]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [sum_pieces (p:=p) (q:=q)]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [joined_entry]
  by_cases h : X x y = 0
  · rw [h,zero_mul,zero_smul,zero_smul,zero_mul]
  rw [U.block_cut x y u v (hX _ _ h),smul_mul_assoc,mul_smul_comm,smul_smul]

end Flow

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Preserves.identity
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Preserves.unit
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Preserves.tensor
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.sum_pieces
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.operator_basis
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.operator_identity
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.operator_tensor
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
