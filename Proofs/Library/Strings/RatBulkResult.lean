import StringsIX.RatBulkLocal
import StringsIX.RatBulkDual

/-! Lemma 5.1, the coefficient at b = z = 0. Throughout this file z
denotes the complex spectral variable ζ, not the source. -/
noncomputable section
namespace XXZ.AnnalsGibbs.BulkTrace
open Complex Matrix Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {M n : ℕ} {η v χ z : ℂ}

open Product.ScalarQuotient
open Step61.Site.Fusion.Spin.Pass (Bits combined)

theorem shifted_deriv (hp : Interior M η) (hg : scalar M η (base M η z) ≠ 0)
    (a b : Bool) (q : Fin (M+1) × Fin (M+1)) :
    HasDerivAt (fun t => (scalar M η (base M η z))⁻¹ *
      shifted M η (base M η z) t (pack M η 1) a b q)
      (pack M η (part (insertion M η (base M η z)) a b) q) 0 := by
  have h (t : ℂ) : (scalar M η (base M η z))⁻¹ *
      shifted M η (base M η z) t (pack M η 1) a b q =
      kernel M η (base M η z) t (q.1,a) (q.2.rev,b) * wt M η q.2.rev.val :=
    congrFun (kernel_pack hp (base M η z) t a b) q
  have hd := kernel_deriv one_ne_zero hg (q.1,a) (q.2.rev,b)
  have he : derivative M η 1 z = insertion M η (base M η z) :=
    (insertion_matrix one_ne_zero hg).symm
  rw [he] at hd
  simp only [h]
  exact hd.mul_const _

/-- Contraction with e* in the tensor product of the original
auxiliary spaces. The pack map sends A to (A_{i,j.rev} w_{j.rev}). -/
def contract (η : ℂ) (F : Pairs M M) : ℂ :=
  (∑ i : Fin (M+1), F (i,i.rev) / wt M η i.val) / (M+1:ℂ)

theorem contract_pack (hp : Interior M η) (A : EndSpace M) :
    contract η (pack M η A) = A.trace / (M+1:ℂ) := by
  rw [contract,Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,Fin.rev_rev,Matrix.diag]
  exact mul_div_cancel_right₀ _ (wt_ne_interior hp (show i.val ≤ M by omega))

def dot (M : ℕ) (η v : ℂ) (a b : Bool) : Pairs M M := fun q =>
  deriv (fun t => (scalar M η v)⁻¹ * shifted M η v t (pack M η 1) a b q) 0

def tensor (n M : ℕ) (η v : ℂ) : Product.Physical (n+1) :=
  Matrix.of fun x y => contract η (((scalar M η v)^n)⁻¹ •
    (combined M M η v (Fin.tail x : Bits n) (Fin.tail y) *ᵥ dot M η v (x 0) (y 0)))

theorem tensor_eq (hp : Interior M η) (n : ℕ) (v : ℂ) :
    tensor n M η v = observable n η v (insertion M η v) := by
  have hd (a b : Bool) : dot M η v a b = pack M η (part (insertion M η v) a b) :=
    funext (insertion_pack hp v a b)
  ext x y
  rw [tensor,observable,Matrix.of_apply,Matrix.of_apply,hd,combined_pack_interior hp,
    ← map_smul,contract_pack hp,Product.action]

theorem trace_log (hχ : χ ≠ 0) (hg : scalar M η (base M η z) ≠ 0) :
    (insertion M η (base M η z)).trace / (2*(M+1:ℂ)) =
      logDeriv (fun ζ => (mat M η χ ζ).det) z / (2*(M+1:ℂ)) - logDeriv (g M η χ) z / 2 := by
  rw [←mean_eq hg _ 0,mean_value hg,log_formula hχ hg,value]

theorem det_log_trace (hχ : χ ≠ 0) (hg : scalar M η (base M η z) ≠ 0) :
    logDeriv (fun ζ => (mat M η χ ζ).det) z =
      (entryDeriv (mat M η χ) z * (mat M η χ z)⁻¹).trace := by
  have hn : (M+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  apply (div_left_inj₀ (mul_ne_zero two_ne_zero hn)).mp
  have hh := (trace_log hχ hg).symm
  refine sub_left_inj.mp (hh.trans ?_)
  rw [insertion_matrix hχ hg,trace_sub,trace_smul,smul_eq_mul,trace_one]
  simp only [Spin.State,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  push_cast
  field_simp

theorem d_zero (hχ : χ ≠ 0) (hg : scalar M η (base M η z) ≠ 0) :
    Tendsto (fun n => mean n η (base M η z) (insertion M η (base M η z))) atTop
      (𝓝 (logDeriv (fun ζ => (mat M η χ ζ).det) z / (2*(M+1:ℂ)) -
        logDeriv (g M η χ) z / 2)) := by
  rw [← trace_log hχ hg]
  exact mean_limit hg _

theorem d_zero_tensor (hp : Interior M η) (hχ : χ ≠ 0) (hg : scalar M η (base M η z) ≠ 0) :
    Tendsto (fun n => (tensor n M η (base M η z)).trace / (2:ℂ)^(n+1)) atTop
      (𝓝 (logDeriv (fun ζ => (mat M η χ ζ).det) z / (2*(M+1:ℂ)) -
        logDeriv (g M η χ) z / 2)) := by
  simp only [tensor_eq hp]
  exact d_zero hχ hg

theorem d_zero_basis (hχ : χ ≠ 0) (hg : scalar M η (base M η z) ≠ 0)
    {U : Local M} (hU : IsUnit U) :
    Tendsto (fun n => mean n η (base M η z) (insertion M η (base M η z))) atTop
      (𝓝 (logDeriv (fun ζ => (U * mat M η χ ζ * U⁻¹).det) z / (2*(M+1:ℂ)) -
        logDeriv (g M η χ) z / 2)) := by
  simp only [Matrix.det_conj hU]
  exact d_zero hχ hg

theorem scalar_off (M : ℕ) (hη : η.re = 0) (hz : z.re ≠ 0) :
    scalar M η (base M η z) ≠ 0 := by
  have hv : (base M η z).re ≠ 0 := by simp [base,hη,hz]
  exact mul_ne_zero (sinh_off (by simp [hη,hv])) (sinh_off hv)

theorem d_zero_plane (M : ℕ) (hη : η.re = 0) (hz : z.re ≠ 0) (φ : ℝ) :
    let χ := Complex.exp (I*φ/2)
    let v := base M η z
    Tendsto (fun n => mean n η v (insertion M η v)) atTop
      (𝓝 (logDeriv (fun ζ => (mat M η χ ζ).det) z / (2*(M+1:ℂ)) -
        logDeriv (g M η χ) z / 2)) :=
  d_zero (Complex.exp_ne_zero _) (scalar_off M hη hz)

#print axioms XXZ.AnnalsGibbs.BulkTrace.contract_pack
#print axioms XXZ.AnnalsGibbs.BulkTrace.tensor_eq
#print axioms XXZ.AnnalsGibbs.BulkTrace.d_zero_tensor
#print axioms XXZ.AnnalsGibbs.BulkTrace.shifted_deriv
#print axioms XXZ.AnnalsGibbs.BulkTrace.d_zero_basis
#print axioms XXZ.AnnalsGibbs.BulkTrace.trace_log
#print axioms XXZ.AnnalsGibbs.BulkTrace.det_log_trace
#print axioms XXZ.AnnalsGibbs.BulkTrace.d_zero
#print axioms XXZ.AnnalsGibbs.BulkTrace.scalar_off
#print axioms XXZ.AnnalsGibbs.BulkTrace.d_zero_plane
end XXZ.AnnalsGibbs.BulkTrace
end
