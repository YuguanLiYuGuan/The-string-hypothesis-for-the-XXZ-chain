import XXZ.PhaseFourFourierIdent
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! Tightness before taking a limit. We only need the first moment
of the real coordinates of the lifts. -/
noncomputable section
open Real Polynomial
open scoped Real
namespace XXZ.Step70.Harmonic
open Angles Fusion
attribute [local instance] period

lemma lift_norm (z : ℂ) :
    |(pointOf z).1| ≤ log 7 + posLog ‖z‖ := by
  let w := pointOf z
  let v := wave w.1 w.2
  have hv : ‖v‖ = exp w.1 := wave_norm _ _
  have ht : v + v⁻¹ = 4*z+2 := by
    have h := point_spec z
    change (v + v⁻¹-2)/4=z at h
    linear_combination 4*h
  have hh : exp |w.1| ≤ 4*‖z‖+3 := by
    have he := norm_add_le (4*z) (2:ℂ)
    rw [norm_mul,show ‖(4:ℂ)‖=4 by norm_num,show ‖(2:ℂ)‖=2 by norm_num,←ht] at he
    have hi : ‖v⁻¹‖ = exp (-w.1) := by rw [norm_inv,hv,exp_neg]
    rcases le_total 0 w.1 with h|h
    · rw [abs_of_nonneg h,← hv]
      have he' := norm_sub_le (v+v⁻¹) v⁻¹
      rw [add_sub_cancel_right,hi] at he'
      linarith [exp_le_one_iff.mpr (neg_nonpos.mpr h)]
    rw [abs_of_nonpos h,←hi]
    have he' := norm_sub_le (v+v⁻¹) v
    rw [add_sub_cancel_left,hv] at he'
    linarith [exp_le_one_iff.mpr h]
  rw [← exp_le_exp,exp_add,exp_log (by norm_num : (0:ℝ)<7)]
  apply hh.trans
  have h₁ : ‖z‖ ≤ exp (posLog ‖z‖) := by
    by_cases hz : z=0
    · subst z; simp
    apply (log_le_iff_le_exp (norm_pos_iff.mpr hz)).mp
    simp [posLog]
  linarith [one_le_exp_iff.mpr (posLog_nonneg (x:=‖z‖))]

lemma lift_sum (P : ℂ[X]) (hp : P.Monic) :
    ((lifts P).map (fun w => |w.1|)).sum ≤ 2*(P.natDegree*log 7+P.logMahlerMeasure) := by
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,hp.leadingCoeff,norm_one,
    log_one,zero_add,(IsAlgClosed.splits P).natDegree_eq_card_roots,lifts]
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.cons_bind,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,Multiset.sum_cons,
      Multiset.sum_singleton,Multiset.sum_add,Multiset.map_add,Prod.fst_neg,abs_neg] at ih ⊢
    linarith [lift_norm z]

lemma log_bound {P : ℂ[X]} {b : ℝ} {n : ℕ} (hp : P.Monic)
    (hn : P.natDegree ≤ n) (h : ∀ k, ‖P.coeff k‖ ≤ exp (b*n)) :
    P.logMahlerMeasure ≤ (1+b)*n := by
  have hm : P.mahlerMeasure = exp P.logMahlerMeasure := mahlerMeasure_def_of_ne_zero hp.ne_zero
  rw [← exp_le_exp,←hm]
  refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
  rw [sum_over_range _ (by simp)]
  apply le_trans (Finset.sum_le_sum fun k _ => h k)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,add_mul,one_mul,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  push_cast
  exact (add_le_add_left (Nat.cast_le.mpr hn) 1).trans (add_one_le_exp _)

end XXZ.Step70.Harmonic
end
