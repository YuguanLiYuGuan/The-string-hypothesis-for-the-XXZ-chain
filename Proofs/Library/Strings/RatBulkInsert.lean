import StringsIX.RatBulkTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The local insertion in Lemma 5.1. Differentiate the two factors at
opposite shifts of λ/4. The off-diagonal weights do not depend on λ.
The diagonal contributions to the trace cancel in reflected pairs. -/
noncomputable section
namespace XXZ.AnnalsGibbs.BulkTrace
open Complex Matrix Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {M n : ℕ} {η v χ z : ℂ}

/-- The normalized local product applied to the auxiliary identity,
in the coordinates after duality on the second auxiliary space. -/
def kernel (M : ℕ) (η v t : ℂ) : Local M :=
  (scalar M η v)⁻¹ • (L M η (v+t/4+η) * (-L M η (-(v-t/4)-M*η)))

def insertion (M : ℕ) (η v : ℂ) : Local M :=
  Matrix.of fun q r => deriv (fun t => kernel M η v t q r) 0

theorem opposite_ne (q : Spin.State M) : opposite q ≠ q := by
  obtain ⟨k,b⟩ := q
  cases b <;> simp [opposite]

theorem kernel_diag (η v t : ℂ) (q : Spin.State M) :
    kernel M η v t q q = (scalar M η v)⁻¹ *
      (sinh (v+η+(M-depth q:ℕ)*η+t/4) * sinh (v+depth q*η-t/4)
      + p η (depth q) * (-L M η (-v-M*η)) (opposite q) q) := by
  have hd : (-L M η (-(v-t/4)-M*η)) q q = sinh (v+depth q*η-t/4) := by
    simp only [Matrix.neg_apply,L,Matrix.of_apply,ite_true,mul_one,opposite_ne,
      ite_false,mul_zero,add_zero,S,Nat.cast_sub (depth_le q),←sinh_neg]
    congr 1
    ring
  have he : (-L M η (-(v-t/4)-M*η)) (opposite q) q = (-L M η (-v-M*η)) (opposite q) q := by
    simp [L,opposite_ne]
  rw [kernel,Matrix.smul_apply,smul_eq_mul]
  change _ * (L M η (v+t/4+η) *ᵥ fun r => (-L M η (-(v-t/4)-M*η)) r q) q = _
  rw [L_apply,hd,he,S,show v+t/4+η+(M-depth q:ℕ)*η = v+η+(M-depth q:ℕ)*η+t/4 by ring]

theorem split_deriv (a b : ℂ) :
    HasDerivAt (fun t : ℂ => sinh (a+t/4)*sinh (b-t/4)) (sinh (b-a)/4) 0 := by
  have h := (hasDerivAt_id' (0 : ℂ)).div_const 4
  convert ((h.const_add a).csinh.mul (h.const_sub b).csinh) using 1
  simp only [zero_div,add_zero,sub_zero,sinh_sub]
  ring

def term (M : ℕ) (η : ℂ) (k : ℕ) : ℂ :=
  sinh ((2*k-(M+1:ℂ))*η)

theorem insertion_diag (η v : ℂ) (q : Spin.State M) :
    insertion M η v q q = (scalar M η v)⁻¹ * (term M η (depth q)/4) := by
  have h := split_deriv (v+η+(M-depth q:ℕ)*η) (v+depth q*η)
  rw [show v+depth q*η-(v+η+(M-depth q:ℕ)*η) = (2*depth q-(M+1:ℂ))*η by
    rw [Nat.cast_sub (depth_le q)];ring] at h
  simp only [insertion,Matrix.of_apply,kernel_diag]
  exact ((h.add_const _).const_mul _).deriv

theorem interior_sum (M : ℕ) (η : ℂ) :
    (∑ k : Fin M, term M η (k.val+1)) = 0 := by
  have h (k : Fin M) : term M η (k.rev.val+1) = -term M η (k.val+1) := by
    rw [term,term,←sinh_neg,Fin.val_rev]
    congr 1
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega)]
    push_cast
    ring
  have he := Equiv.sum_comp (Fin.revPerm (n:=M)) (fun k => term M η (k.val+1))
  simp only [Fin.revPerm_apply,h,Finset.sum_neg_distrib] at he
  linear_combination -he / 2

theorem terms_sum (M : ℕ) (η : ℂ) :
    (∑ q : Spin.State M, term M η (depth q)) = -2 * sinh ((M+1:ℂ)*η) := by
  have he := Equiv.sum_comp (Fin.revPerm (n:=M+1)) (fun k => term M η k.val)
  simp only [Fin.revPerm_apply,Fin.val_rev,Nat.add_sub_add_right] at he
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,depth,ite_true,Bool.false_eq_true,
    ite_false,Finset.sum_add_distrib,he]
  have h₀ : term M η 0 = -sinh ((M+1:ℂ)*η) := by
    rw [term,←sinh_neg]
    congr 1
    push_cast
    ring
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_succ,Fin.val_zero,h₀,interior_sum]
  ring

theorem insertion_trace (M : ℕ) (η v : ℂ) :
    (insertion M η v).trace = -sinh ((M+1:ℂ)*η) / (2*scalar M η v) := by
  simp only [Matrix.trace,Matrix.diag,insertion_diag,← Finset.mul_sum,
    ← Finset.sum_div,terms_sum]
  ring

def value (M : ℕ) (η v : ℂ) := -sinh ((M+1:ℂ)*η) / (4*(M+1:ℂ)*scalar M η v)

theorem mean_value (hg : scalar M η v ≠ 0) (n : ℕ) :
    mean n η v (insertion M η v) = value M η v := by
  rw [mean_eq hg,insertion_trace,value]
  have hn : (M+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  field_simp
  ring

theorem value_limit (hg : scalar M η v ≠ 0) :
    Tendsto (fun n => mean n η v (insertion M η v)) atTop (𝓝 (value M η v)) := by
  simp only [mean_value hg]
  exact tendsto_const_nhds

#print axioms XXZ.AnnalsGibbs.BulkTrace.kernel_diag
#print axioms XXZ.AnnalsGibbs.BulkTrace.split_deriv
#print axioms XXZ.AnnalsGibbs.BulkTrace.insertion_diag
#print axioms XXZ.AnnalsGibbs.BulkTrace.terms_sum
#print axioms XXZ.AnnalsGibbs.BulkTrace.insertion_trace
#print axioms XXZ.AnnalsGibbs.BulkTrace.mean_value
#print axioms XXZ.AnnalsGibbs.BulkTrace.value_limit
end XXZ.AnnalsGibbs.BulkTrace
end
