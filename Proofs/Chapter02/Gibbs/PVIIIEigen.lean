import AnnalsGibbs.PVIIIMatrix
import AnnalsGibbs.PVIIIScalar

/-! The twist factor z^(-i-m) is retained under translation of the
spectral grid. Initial matrices and all higher levels use the same pass. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000
open WithLp

variable {α φ : ℝ} {L : ℕ} {τ : ℂ → ℂ} {v : ℂ} {x : State L}

def fused (α φ : ℝ) (L : ℕ) (v : ℂ) (i m : ℕ) :=
  (Q.twist φ ^ (i+m))⁻¹ • T L m (grid α).η ((grid α).u v i) φ

def Eigen (α φ : ℝ) (x : State L) (τ : ℂ → ℂ) : Prop :=
  ∀ u, op (T L 1 (grid α).η u φ) x = τ u • x

theorem basic (L : ℕ) (η v : ℂ) (φ : ℝ) :
    T L 1 η v φ = spinMatrix ((U (chain L) η 0 v).A + Q.twist φ • (U (chain L) η 0 v).D) := by
  have hr : (List.ofFn ((1 : Equiv.Perm (Fin L)) : Fin L → Fin L)).reverse = chain L :=
    congrArg List.reverse (List.ofFn_id _)
  rw [T,tauWeight,← Equiv.sum_comp finTwoEquiv.symm]
  simp only [row_one,hr,Fintype.sum_bool,spin_add,spin_smul]
  have hz : weight φ 1 (finTwoEquiv.symm false) = 1 := pow_zero _
  have ht : weight φ 1 (finTwoEquiv.symm true) = Q.twist φ := pow_one _
  rw [hz,ht,one_smul,add_comm]
  rfl

theorem initial (α φ : ℝ) (L : ℕ) (v : ℂ) (i : ℕ) :
    fused α φ L v i 0 = edge α φ L v i • (1 : Product.Physical L) ∧
    lower α φ L v i • fused α φ L v i 1 =
      edge α φ L v i • T L 1 (grid α).η ((grid α).u v i) φ := by
  constructor
  · rw [fused,T,tauWeight,Fin.sum_univ_one,row_zero,edge]
    simp [weight,smul_smul]
  · rw [fused,smul_smul,lower,edge,pow_succ]
    congr 1
    have hn := twist_ne φ
    field_simp

theorem step (α φ : ℝ) (L : ℕ) (v : ℂ) (i m : ℕ) :
    lower α φ L v (i+m+1) • fused α φ L v i (m+2) =
      fused α φ L v i (m+1) * T L 1 (grid α).η ((grid α).u v (i+m+1)) φ -
        upper α L v (i+m+1) • fused α φ L v i m := by
  have hu (k : ℕ) : (grid α).u v (i+m+k) =
      (grid α).u v i + ((m+k:ℕ):ℂ)*(grid α).η := by unfold Ends.u; push_cast; ring
  rw [eq_sub_iff_add_eq,fused,fused,fused,smul_mul_assoc,lower,upper,hu 1,hu 2,
    fusion,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  have hn := twist_ne φ
  rw [← Nat.add_assoc,← Nat.add_assoc,pow_succ _ (i+m+1),pow_succ _ (i+m)]
  congr 2 <;> field_simp

theorem fused_eigen (hv : v.re ≠ 0) (hx : Eigen α φ x τ) (i m : ℕ) :
    op (fused α φ L v i m) x = spec α φ L τ v i (m+1) • x := by
  unfold spec
  have hi := initial α φ L v i
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [hi.1,value_one]
    simp only [op,map_smul,map_one,smul_apply]
    rfl
  | one =>
    have hn := lower_ne α φ hv L i
    apply smul_right_injective _ hn
    dsimp only
    rw [← smul_apply,show lower α φ L v i • op (fused α φ L v i 1) =
      edge α φ L v i • op (T L 1 (grid α).η ((grid α).u v i) φ) by simp only [op,← map_smul,hi.2],
      smul_apply,hx,value_step,value_one,value_zero,Nat.add_zero,Function.comp_apply,
      mul_zero,sub_zero,smul_smul,smul_smul,mul_div_cancel₀ _ hn,mul_comm]
  | more m ih ih' =>
    have hn := lower_ne α φ hv L (i+m+1)
    have h : lower α φ L v (i+m+1) • op (fused α φ L v i (m+2)) =
        op (fused α φ L v i (m+1)) * op (T L 1 (grid α).η ((grid α).u v (i+m+1)) φ) -
          upper α L v (i+m+1) • op (fused α φ L v i m) := by
      simp only [op,← map_smul,step,map_sub,map_mul]
    apply smul_right_injective _ hn
    dsimp only
    rw [value_step,← smul_apply,h,_root_.sub_apply,mul_apply_eq_comp,
      smul_apply,hx,map_smul,ih',ih,smul_smul,smul_smul,← sub_smul,
      Function.comp_apply,← Nat.add_assoc,smul_smul,mul_div_cancel₀ _ hn]

#print axioms basic
#print axioms initial
#print axioms step
#print axioms fused_eigen
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
