import AnnalsGibbs.PVIIIEigen
import AnnalsGibbs.PVIIIControl

/-! On a common eigenline the same finite sums give the eigenvalues
of the matrices with equal auxiliary dimensions and of the shorter
matrix. The formulas extend to zero samples by scalar recursion. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open WithLp
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable {α φ : ℝ} {L m : ℕ} {τ : ℂ → ℂ} {v : ℂ} {x : State L}

theorem coordinates (α : ℝ) : (grid α).η = anisotropy α := mul_comm _ _

theorem normalized (α φ : ℝ) (L m : ℕ) (v : ℂ) :
    pMatrix L m (anisotropy α) v φ =
      (edge α φ L v 0 * edge α φ L v (m+1))⁻¹ •
        (fused α φ L v 1 m * fused α φ L v 0 m) := by
  rw [← coordinates,pMatrix,fused,fused,Ends.u_succ,Ends.u_zero,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_smul,smul_smul]
  simp only [Nat.one_add,Nat.zero_add,edge,Ends.u_zero,pow_zero,inv_one,one_mul,
    Step61.Site.Fusion.Spin.scalar,Step61.Site.Fusion.Spin.S,mul_pow]
  congr 1
  have hn := pow_ne_zero (m+1) (twist_ne φ)
  simp only [Ends.u,mul_inv,inv_inv]
  field_simp

theorem p_eigen (hv : v.re ≠ 0) (hx : Eigen α φ x τ) (m : ℕ) :
    op (pMatrix L m (anisotropy α) v φ) x = P α φ L (m+1) τ v • x := by
  have ha := fused_eigen hv hx 1 m
  have hb := fused_eigen hv hx 0 m
  unfold op at ha hb
  rw [normalized,op,map_smul,map_mul,smul_apply,mul_apply_eq_comp,hb,map_smul,
    ha,smul_smul,smul_smul,P,div_eq_inv_mul,mul_assoc]

def short (φ : ℝ) (M : ℕ) (i : Fin (M+1)) :=
  (Q.twist φ ^ (1+M))⁻¹ * weight φ M i

theorem norm_short (φ : ℝ) (M : ℕ) (i : Fin (M+1)) : ‖short φ M i‖ = 1 := by
  simp [short,weight,norm_pow,norm_twist]

def shortMatrix (α φ : ℝ) (L M : ℕ) (v : ℂ) :=
  ∑ i, short φ M i • lastPass M (anisotropy α) v (1 : Equiv.Perm (Fin L)) i i

theorem short_eigen (hv : v.re ≠ 0) (hx : Eigen α φ x τ) (M : ℕ) :
    op (shortMatrix α φ L M v) x = X α φ L M τ v • x := by
  have hs : shortMatrix α φ L M v = (edge α φ L v 0)⁻¹ • fused α φ L v 1 M := by
    rw [shortMatrix,← coordinates,fused,Ends.u_succ,Ends.u_zero]
    simp only [T,tauWeight,edge,Ends.u_zero,pow_zero,inv_one,one_mul,smul_sum,
      short,lastPass,smul_smul]
    exact sum_congr rfl fun _ _ => by congr 1; ring
  have he := fused_eigen hv hx 1 M
  unfold op at he
  rw [hs,op,map_smul,smul_apply,he,smul_smul,X,div_eq_inv_mul]

#print axioms normalized
#print axioms p_eigen
#print axioms norm_short
#print axioms short_eigen
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
