import StringsIX.RatTransfer
import StringsIX.RatScalar

/-! The upper-index recurrence is applied to a common eigenvector
before any commutation would be needed. See PVIIIEigen for the same
order of multiplication at hyperbolic weights. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (EndSpace)
open Step61.Site.Fusion.Spin.Pass (Bits)
open Product.ScalarQuotient
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open WithLp
variable {φ : ℝ} {L : ℕ} {τ : ℂ → ℂ} {v : ℂ} {x : State L}

def fused (φ : ℝ) (L : ℕ) (v : ℂ) (i m : ℕ) :=
  (Q.twist φ ^ (i+m))⁻¹ • T L m ((grid 1).u v i) φ

def Eigen (φ : ℝ) (x : State L) (τ : ℂ → ℂ) : Prop :=
  ∀ u, op (T L 1 u φ) x = τ u • x

theorem initial (φ : ℝ) (L : ℕ) (v : ℂ) (i : ℕ) :
    fused φ L v i 0 = edge φ L v i • (1 : Product.Physical L) ∧
    lower φ L v i • fused φ L v i 1 =
      edge φ L v i • T L 1 ((grid 1).u v i) φ := by
  constructor
  · rw [fused,trivial_trace,edge,smul_smul,Nat.add_zero]
  · rw [fused,smul_smul,lower,edge,pow_succ]
    congr 1
    have hn := twist_ne φ
    field_simp

theorem step (φ : ℝ) (L : ℕ) (v : ℂ) (i m : ℕ) :
    lower φ L v (i+m+1) • fused φ L v i (m+2) =
      fused φ L v i (m+1) * T L 1 ((grid 1).u v (i+m+1)) φ -
        upper L v (i+m+1) • fused φ L v i m := by
  have hu (k : ℕ) : (grid 1).u v (i+m+k) =
      (grid 1).u v i + ((m+k:ℕ):ℂ)*I := by unfold Ends.u; rw [eta]; push_cast; ring
  rw [eq_sub_iff_add_eq,fused,fused,fused,smul_mul_assoc,lower,upper,hu 1,hu 2,
    fusion,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  have hn := twist_ne φ
  rw [← Nat.add_assoc,← Nat.add_assoc,pow_succ _ (i+m+1),pow_succ _ (i+m)]
  congr 2 <;> field_simp

theorem fused_eigen (hv : v.re ≠ 0) (hx : Eigen φ x τ) (i m : ℕ) :
    op (fused φ L v i m) x = spec φ L τ v i (m+1) • x := by
  unfold spec
  have hi := initial φ L v i
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [hi.1,value_one]
    simp only [op,map_smul,map_one,smul_apply]
    rfl
  | one =>
    have hn := lower_ne φ hv L i
    apply smul_right_injective _ hn
    dsimp only
    rw [← smul_apply,show lower φ L v i • op (fused φ L v i 1) =
      edge φ L v i • op (T L 1 ((grid 1).u v i) φ) by simp only [op,← map_smul,hi.2],
      smul_apply,hx,value_step,value_one,value_zero,Nat.add_zero,Function.comp_apply,
      mul_zero,sub_zero,smul_smul,smul_smul,mul_div_cancel₀ _ hn,mul_comm]
  | more m ih ih' =>
    have hn := lower_ne φ hv L (i+m+1)
    have h : lower φ L v (i+m+1) • op (fused φ L v i (m+2)) =
        op (fused φ L v i (m+1)) * op (T L 1 ((grid 1).u v (i+m+1)) φ) -
          upper L v (i+m+1) • op (fused φ L v i m) := by
      simp only [op,← map_smul,step,map_sub,map_mul]
    apply smul_right_injective _ hn
    dsimp only
    rw [value_step,← smul_apply,h,_root_.sub_apply,mul_apply_eq_comp,
      smul_apply,hx,map_smul,ih',ih,smul_smul,smul_smul,← sub_smul,
      Function.comp_apply,← Nat.add_assoc,smul_smul,mul_div_cancel₀ _ hn]



#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.initial
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.step
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.fused_eigen
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
end
