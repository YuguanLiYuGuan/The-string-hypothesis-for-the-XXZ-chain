import StringsIX.PerMatrix

/-! The twist factor z^(-i-m) is retained under translation of the
spectral grid. Initial matrices and all higher levels use the same pass. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig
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

theorem initial (α φ : ℝ) (L : ℕ) (v : ℂ) (i : ℕ) :
    fused α φ L v i 0 = edge α φ L v i • (1 : Product.Physical L) ∧
    lower α φ L v i • fused α φ L v i 1 =
      edge α φ L v i • T L 1 (grid α).η ((grid α).u v i) φ := by
  constructor
  · rw [fused,Trig.zero,edge]
    simp [smul_smul]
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

theorem fused_eigen (hv : Real.sin v.re ≠ 0) (hx : Eigen α φ x τ) (i m : ℕ) :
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

def pMatrix (L m : ℕ) (η v : ℂ) (φ : ℝ) :=
  (Q.twist φ ^ m)⁻¹ • (((Product.Sine.trigG m η v)^L)⁻¹ •
    (T L m η (v+η) φ * T L m η v φ))

theorem normalized (α φ : ℝ) (L m : ℕ) (v : ℂ) :
    pMatrix L m (anisotropy α) v φ =
      (edge α φ L v 0 * edge α φ L v (m+1))⁻¹ •
        (fused α φ L v 1 m * fused α φ L v 0 m) := by
  rw [← coordinates,pMatrix,fused,fused,Ends.u_succ,Ends.u_zero,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_smul,smul_smul]
  simp only [Nat.one_add,Nat.zero_add,edge,Ends.u_zero,pow_zero,inv_one,one_mul,
    Product.Sine.trigG,mul_pow]
  congr 1
  have hn := pow_ne_zero (m+1) (twist_ne φ)
  simp only [Ends.u,mul_inv,inv_inv]
  field_simp

theorem p_eigen (hv : Real.sin v.re ≠ 0) (hx : Eigen α φ x τ) (m : ℕ) :
    op (pMatrix L m (anisotropy α) v φ) x = P α φ L (m+1) τ v • x := by
  have ha := fused_eigen hv hx 1 m
  have hb := fused_eigen hv hx 0 m
  unfold op at ha hb
  rw [normalized,op,map_smul,map_mul,smul_apply,mul_apply_eq_comp,hb,map_smul,
    ha,smul_smul,smul_smul,P,div_eq_inv_mul,mul_assoc]

theorem pMatrix_mul_I (L m : ℕ) (η v : ℂ) (φ : ℝ) :
    pMatrix L m (η*I) (v*I) φ = Twisted.pMatrix L m η v φ := by
  rw [pMatrix,Twisted.pMatrix,← add_mul,T_mul_I,T_mul_I,Product.Sine.trigG_mul_I,
    smul_mul_assoc,mul_smul_comm,smul_smul (I^L) (I^L),← mul_pow,I_mul_I]
  congr 1
  have hn : (-1:ℂ)^L ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [neg_eq_neg_one_mul (Step61.Site.Fusion.Spin.scalar _ _ _),mul_pow,mul_inv,
    smul_smul,mul_right_comm,inv_mul_cancel₀ hn,one_mul]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.initial
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.step
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.fused_eigen
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.normalized
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.p_eigen
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.pMatrix_mul_I
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig
end
