import XXZ.PhaseFourDetGramDenominator

/-! The exact logarithmic identities behind (17), before any limiting
distribution is used. Costs are unscaled, i.e. in units of log modulus. -/
noncomputable section
open Polynomial Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ}
namespace Window
variable (w : Window n q b p a)


def tailLog (i : Fin q) (e : Bool) :=
  log ‖w.Q₀.eval (z w.η (w.v i) e)‖ - omittedSum w.r
def originLog (i : Fin q) := log ‖denominator w.root i‖
def transferLog (i : Fin q) := log ‖w.t i‖ + omittedSum w.r - w.originLog i
def shiftLog (d : Fin q → Bool → ℝ) (i : Fin q) (e : Bool) :=
  log ‖(1+y w.η (w.v i) e) * (omitted w.v i).eval (z w.η (w.v i) e)‖ + d i e
def phaseLog (d : Fin q → Bool → ℝ) (i : Fin q) (e : Bool) :=
  2*n*log ‖y w.η (w.v i) e‖ - w.originLog i - w.shiftLog d i e

theorem vandermonde_log (hr : Function.Injective w.root) :
    ∑ i, w.originLog i = 2*log w.vd := by
  have h : w.vd^2 = ∏ i, ‖denominator w.root i‖ := by
    rw [vd,det_square]
    simp only [denominator_prod,norm_prod,apply_ite norm,norm_one]
  rw [←Nat.cast_ofNat (R:=ℝ) (n:=2),←log_pow,h,log_prod (fun i _ =>
    norm_ne_zero_iff.mpr (denominator_ne hr i))]
  rfl

theorem paired_log (hc : center w.η w.v ≠ 0) (i : Fin q) :
    log ‖y w.η (w.v i) true‖ + log ‖y w.η (w.v i) false‖ =
      2*log ‖base (w.v i)-base (w.η/2)‖ := by
  have he : ‖y w.η (w.v i) true‖ * ‖y w.η (w.v i) false‖ =
      ‖base (w.v i)-base (w.η/2)‖^2 := by rw [←norm_mul,y_product,norm_pow]
  have h : ‖y w.η (w.v i) true‖ * ‖y w.η (w.v i) false‖ ≠ 0 :=
    he.symm ▸ pow_ne_zero 2 (prod_ne_zero_iff.mp hc i (mem_univ _))
  rw [←log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),he,log_pow]
  norm_num

theorem factors (he : w.Equations) (hc : center w.η w.v ≠ 0)
    (i : Fin q) (e : Bool) :
    ‖y w.η (w.v i) e‖^(2*n) =
      ‖w.t i‖ * (‖w.Q₀.eval (z w.η (w.v i) e)‖ *
      ‖(1+y w.η (w.v i) e) * (omitted w.v i).eval (z w.η (w.v i) e)‖) ∧
    ‖y w.η (w.v i) e‖^(2*n) ≠ 0 := by
  have hh := w.cvals_ne hc (w.enum.symm (i,e))
  have hf := he i e
  simp only [cvals,yvals,Function.comp_apply,Equiv.apply_symm_apply,values,eval_pow,eval_X] at hh
  simp only [eval_pow,eval_X,U,eval_mul] at hf
  rw [←norm_pow]
  refine ⟨?_,norm_ne_zero_iff.mpr hh⟩
  simp only [hf,t,root,Function.comp_apply,norm_neg,norm_mul]
  ring

theorem pointwise_log (he : w.Equations) (hc : center w.η w.v ≠ 0)
    (d : Fin q → Bool → ℝ) (i : Fin q) (e : Bool) :
    w.transferLog i = w.phaseLog d i e + d i e - w.tailLog i e := by
  obtain ⟨h,h₀⟩ := w.factors he hc i e
  rw [h,mul_ne_zero_iff,mul_ne_zero_iff] at h₀
  have hy := congrArg log h
  rw [log_pow,log_mul h₀.1 (mul_ne_zero h₀.2.1 h₀.2.2),log_mul h₀.2.1 h₀.2.2] at hy
  push_cast at hy
  unfold transferLog phaseLog shiftLog tailLog
  linarith

end Window
end XXZ.Step70.Volume
end
