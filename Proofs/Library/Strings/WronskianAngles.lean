import StringsIX.WronskianNormalize
import StringsIX.TerminalPeriod
import Mathlib.Tactic.FieldSimp

/-! Specializing the period sign and excluding simultaneous zeros away
from the imaginary axis, with the two conventions of Lemma 2.1. -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open Complex Terminal
open scoped Real
variable {p s : ℕ} {P R A B : ℂ → ℂ} {η u c : ℂ}
set_option maxHeartbeats 650000

theorem phase (p : ℕ) (hs : 0 < s) :
    exp (s * angle p s) = (-1 : ℂ)^p := by
  have h : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [show (s:ℂ)*angle p s = (p:ℂ)*(π*I) by unfold angle; field_simp,
    exp_nat_mul,exp_pi_mul_I]

theorem sign_sq (p : ℕ) (hs : 0 < s) :
    exp (s * angle p s)^2 = 1 := by
  rw [phase p hs,← pow_mul,mul_comm p,pow_mul]
  simp

theorem sh (hu : u.re ≠ 0) : sinh u ≠ 0 := by
  intro he
  have k := exp_sinh u
  rw [he,mul_zero,sub_eq_zero] at k
  apply_fun (‖·‖) at k
  rw [norm_exp,norm_one,Real.exp_eq_one_iff,two_mul,add_re] at k
  rw [← two_mul] at k
  exact mul_ne_zero two_ne_zero hu k

theorem twice (hu : u.re ≠ 0) : sinh (2*u) ≠ 0 := by
  apply sh
  rw [two_mul,add_re,← two_mul]
  exact mul_ne_zero two_ne_zero hu

theorem adjacent (h : W P R A B η u ≠ 0) :
    R (2*u-η) ≠ 0 ∨ R (2*u+η) ≠ 0 := by
  by_contra! k
  exact h (by rw [W,k.1,k.2,mul_zero,mul_zero,sub_self])

#print axioms phase
#print axioms adjacent
end XXZ.StringsIX.Wronskian
end
