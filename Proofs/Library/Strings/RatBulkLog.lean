import StringsIX.RatBulkDet
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The derivative is taken with respect to ζ. The two arguments v and
v + Dη both have derivative 1/2. χ is constant. -/
noncomputable section
namespace XXZ.AnnalsGibbs.BulkTrace
open Complex Matrix Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {M n : ℕ} {η v χ z : ℂ}

def base (M : ℕ) (η ζ : ℂ) := (ζ-(M+1:ℂ)*η)/2
def upper (M : ℕ) (η χ ζ : ℂ) := S η (base M η ζ) (M+1) / χ
def lower (M : ℕ) (η χ ζ : ℂ) := sinh (base M η ζ) / χ
def g (M : ℕ) (η χ ζ : ℂ) := scalar M η (base M η ζ) / χ^2
def mat (M : ℕ) (η χ ζ : ℂ) := χ⁻¹ • L M η (base M η ζ+η)

theorem g_mul (M : ℕ) (η χ : ℂ) : g M η χ = upper M η χ * lower M η χ := by
  funext ζ
  rw [g,Spin.scalar,Pi.mul_apply,upper,lower,div_mul_div_comm,sq]

theorem base_deriv (M : ℕ) (η z : ℂ) : HasDerivAt (base M η) (1/2) z :=
  ((hasDerivAt_id' z).sub_const _).div_const _

theorem upper_deriv (M : ℕ) (η χ z : ℂ) :
    HasDerivAt (upper M η χ) (cosh (base M η z+((M+1:ℕ):ℂ)*η) * (1/2)/χ) z :=
  ((base_deriv M η z).add_const _).csinh.div_const _

theorem lower_deriv (M : ℕ) (η χ z : ℂ) :
    HasDerivAt (lower M η χ) (cosh (base M η z) * (1/2)/χ) z :=
  (base_deriv M η z).csinh.div_const _

theorem g_diff (M : ℕ) (η χ z : ℂ) : DifferentiableAt ℂ (g M η χ) z := by
  rw [g_mul]
  exact (upper_deriv M η χ z).differentiableAt.mul (lower_deriv M η χ z).differentiableAt

theorem g_ne (hχ : χ ≠ 0) (hg : scalar M η (base M η z) ≠ 0) :
    g M η χ z ≠ 0 := div_ne_zero hg (pow_ne_zero _ hχ)

theorem scaled_det (M : ℕ) (η χ z : ℂ) :
    (mat M η χ z).det = upper M η χ z ^ 2 * g M η χ z ^ M :=
  det_div M η (base M η z) χ

theorem det_log (h : g M η χ z ≠ 0) :
    logDeriv (fun ζ => (mat M η χ ζ).det) z =
      2 * logDeriv (upper M η χ) z + M * logDeriv (g M η χ) z := by
  have hu : upper M η χ z ≠ 0 := by
    rw [g_mul,Pi.mul_apply] at h
    exact left_ne_zero_of_mul h
  have hd := (upper_deriv M η χ z).differentiableAt
  have hd' := g_diff M η χ z
  simp only [scaled_det]
  rw [logDeriv_fun_mul (f:=fun ζ => upper M η χ ζ ^ 2) (g:=fun ζ => g M η χ ζ ^ M)
    z (pow_ne_zero 2 hu) (pow_ne_zero M h) (hd.fun_pow 2) (hd'.fun_pow M),
    logDeriv_fun_pow hd,logDeriv_fun_pow hd']
  norm_num

theorem g_log (h : g M η χ z ≠ 0) :
    logDeriv (g M η χ) z =
      logDeriv (upper M η χ) z + logDeriv (lower M η χ) z := by
  rw [g_mul,Pi.mul_apply] at h
  rw [g_mul,logDeriv_mul z (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    (upper_deriv M η χ z).differentiableAt (lower_deriv M η χ z).differentiableAt]

theorem shift_log (hχ : χ ≠ 0) (hg : scalar M η (base M η z) ≠ 0) :
    logDeriv (upper M η χ) z - logDeriv (lower M η χ) z =
      -sinh ((M+1:ℂ)*η)/(2*scalar M η (base M η z)) := by
  rw [logDeriv_apply,logDeriv_apply,(upper_deriv M η χ z).deriv,(lower_deriv M η χ z).deriv,
    upper,lower,Spin.scalar,S,Nat.cast_add,Nat.cast_one]
  rw [Spin.scalar,S,Nat.cast_add,Nat.cast_one] at hg
  have h₁ := left_ne_zero_of_mul hg
  have h₂ := right_ne_zero_of_mul hg
  have eq := sinh_sub (base M η z) (base M η z+(M+1:ℂ)*η)
  rw [show base M η z-(base M η z+(M+1:ℂ)*η) = -((M+1:ℂ)*η) by ring,sinh_neg] at eq
  rw [eq]
  field_simp

theorem log_formula (hχ : χ ≠ 0) (hg : scalar M η (base M η z) ≠ 0) :
    logDeriv (fun ζ => (mat M η χ ζ).det) z / (2*(M+1:ℂ)) - logDeriv (g M η χ) z / 2 =
      -sinh ((M+1:ℂ)*η)/(4*(M+1:ℂ)*scalar M η (base M η z)) := by
  have hn : (M+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  rw [det_log (g_ne hχ hg),g_log (g_ne hχ hg)]
  calc
    _ = (logDeriv (upper M η χ) z - logDeriv (lower M η χ) z)/(2*(M+1:ℂ)) := by
        field_simp; ring
    _ = _ := by rw [shift_log hχ hg]; field_simp; ring

#print axioms XXZ.AnnalsGibbs.BulkTrace.scaled_det
#print axioms XXZ.AnnalsGibbs.BulkTrace.det_log
#print axioms XXZ.AnnalsGibbs.BulkTrace.g_log
#print axioms XXZ.AnnalsGibbs.BulkTrace.shift_log
#print axioms XXZ.AnnalsGibbs.BulkTrace.log_formula
end XXZ.AnnalsGibbs.BulkTrace
end
