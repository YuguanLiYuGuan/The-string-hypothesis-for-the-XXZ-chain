import XXZ.PhaseFourDetGramDenominator
import XXZ.PhaseFourDetGramHeight

/-! Step70_det §4.1. The two selected equations control the reciprocal
transfer value. Dropping a specified factor also controls the reciprocal
gap for a pair of adjacent roots. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ} {K H : ℝ}

theorem small_sinh {u : ℂ} (h : ‖u‖ ≤ 1) : ‖sinh u‖ ≤ ‖2*u‖ := by
  have h₁ := norm_exp_sub_one_le h
  have h₂ := norm_exp_sub_one_le (show ‖-u‖ ≤ 1 by simpa using h)
  rw [norm_neg] at h₂
  rw [sinh,norm_div,norm_mul,Complex.norm_ofNat,
    show exp u-exp (-u)=(exp u-1)-(exp (-u)-1) by ring]
  linarith only [norm_sub_le (exp u-1) (exp (-u)-1),h₁,h₂]

theorem shifted_difference (v w η : ℂ) :
    ‖z η v true-base w‖=‖sinh (v+η+w)‖*‖sinh (v+η-w)‖ := by
  have h := congrArg (‖·‖) (y_product (2*w) (v+η))
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℂ),norm_pow] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [z,ite_eq_left rfl,←h]
  simp [y,base,norm_pow,mul_pow,sub_eq_add_neg]

theorem reciprocal_estimate {z c : ℂ} (k : ℕ) (hc : c ≠ 0)
    (h₀ : 1 ≤ H) (h : ‖c⁻¹‖ ≤ H) (he : ‖c‖ ≤ ‖z‖*H^k) :
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ H^(k+1) := by
  have hp := norm_pos_iff.mpr hc
  have hz : 0 < ‖z‖ := pos_of_mul_pos_left (hp.trans_le he)
    (pow_nonneg (zero_le_one.trans h₀) _)
  refine ⟨norm_pos_iff.mp hz,?_⟩
  rw [norm_inv,inv_le_iff_one_le_mul₀' hz,pow_succ,←mul_assoc]
  rw [norm_inv] at h
  exact (inv_le_iff_one_le_mul₀' hp).mp h |>.trans
    (mul_le_mul_of_nonneg_right he (zero_le_one.trans h₀))

theorem factor_upper (f : Fin q → ℂ) (hK : 1 ≤ K) (hf : ∀ j, ‖f j‖ ≤ K)
    (S : Finset (Fin q)) : ‖∏ i ∈ S, f i‖ ≤ K^q := by
  rw [norm_prod]
  apply le_trans (b:=∏ _ ∈ S, K)
  · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hf j
  rw [prod_const]
  apply pow_le_pow_right₀ hK
  simpa using card_le_univ S

namespace Window
variable {w : Window n q b p a}

/-- K bounds inverse ordinary separations. H will be K^n. The
height bound concerns the unselected roots collectively. -/
structure Separation (w : Window n q b p a) (K H : ℝ) : Prop where
  one : 1 ≤ K
  le : K ≤ H
  power : K^n ≤ H
  card : 2*n ≤ H
  roots : ∀ i, ‖w.root i‖ ≤ K
  yvals : ∀ i e, 1+‖y w.η (w.v i) e‖ ≤ K
  shifts : ∀ i e, 1+‖z w.η (w.v i) e‖ ≤ K
  distances : ∀ i j, ‖z w.η (w.v i) true - w.root j‖ ≤ K
  sums : ∀ i j, ‖sinh (w.v i+w.η+w.v j)‖ ≤ K
  pairs : ∀ l, ∃ i j, i ≠ j ∧ w.γ l = 2*(w.v i+w.η-w.v j)
  heights : Real.exp (omittedSum w.r) ≤ H
  regular : ∀ i j, i≠j → ‖(w.root i-w.root j)⁻¹‖ ≤ K
  omitted : ∀ i j, w.root i ≠ w.r j ∧ ‖(w.root i-w.r j)⁻¹‖ ≤ K
  speed : ∀ i, ‖(w.speed i)⁻¹‖ ≤ H
  gap : ∀ i, ‖(y w.η (w.v i) true-y w.η (w.v i) false)⁻¹‖ ≤ H
  cvals : ∀ j, ‖w.cvals j‖ ≤ H ∧ ‖(w.cvals j)⁻¹‖ ≤ H
  transfer : ∀ i, ‖w.t i‖ ≤ H
  motion : ∀ i, ‖Volume.motion w.speed w.t' i‖ ≤ H

namespace Separation
variable (s : w.Separation K H)
include s

theorem base_one : 1 ≤ H := s.one.trans s.le

theorem count_q : K^q ≤ H :=
  (pow_le_pow_right₀ s.one (show q ≤ n by have := w.count;omega)).trans s.power

theorem count_b : K^b ≤ H :=
  (pow_le_pow_right₀ s.one (show b ≤ n by have := w.count;omega)).trans s.power

theorem upper_y (i : Fin q) (e : Bool) : ‖1+y w.η (w.v i) e‖ ≤ H := by
  apply (norm_add_le _ _).trans
  rw [norm_one]
  exact (s.yvals i e).trans s.le

theorem upper_Q (i : Fin q) (e : Bool) : ‖w.Q₀.eval (z w.η (w.v i) e)‖ ≤ H^2 := by
  apply (monic_upper w.r (s.shifts i e)).trans
  rw [sq]
  exact mul_le_mul s.count_b s.heights (by positivity) (zero_le_one.trans s.base_one)

theorem upper_omit (i : Fin q) :
    ‖(Step68.Shift.omitted w.v i).eval (z w.η (w.v i) true)‖ ≤ H := by
  simp only [Step68.Shift.omitted,eval_prod,eval_sub,eval_X,eval_C]
  exact (factor_upper (fun j => z w.η (w.v i) true-w.root j)
    s.one (s.distances i) _).trans s.count_q

theorem transfer_inverse (he : w.Equations) (hc : center w.η w.v ≠ 0) (i : Fin q) :
    ‖(w.t i)⁻¹‖ ≤ H^5 := by
  let j := w.enum.symm (i,true)
  refine (reciprocal_estimate (z:=w.t i) 4 (w.cvals_ne hc j)
    s.base_one (s.cvals j).2 ?_).2
  have hH := zero_le_one.trans s.base_one
  unfold j
  rw [w.equation_at he,eval_mul,norm_mul,norm_neg,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (mul_le_mul (s.upper_y i true) (mul_le_mul (s.upper_Q i true) (s.upper_omit i)
    (norm_nonneg _) (by positivity)) (by positivity) hH).trans
  exact le_of_eq (by ring)

theorem adjacent (i j : Fin q) :
    ‖z w.η (w.v i) true-w.root j‖ ≤ H*‖2*(w.v i+w.η-w.v j)‖ := by
  by_cases h : ‖w.v i+w.η-w.v j‖ ≤ 1
  · rw [root,Function.comp_apply,shifted_difference]
    exact mul_le_mul ((s.sums i j).trans s.le) (small_sinh h)
      (norm_nonneg _) (zero_le_one.trans s.base_one)
  apply ((s.distances i j).trans s.le).trans
  apply le_mul_of_one_le_right (zero_le_one.trans s.base_one)
  rw [norm_mul,Complex.norm_ofNat]
  linarith

theorem shortened (i j : Fin q) (hij : i≠j) :
    ‖(Step68.Shift.omitted w.v i).eval (z w.η (w.v i) true)‖ ≤
      H*‖2*(w.v i+w.η-w.v j)‖*H := by
  simp only [Step68.Shift.omitted,eval_prod,eval_sub,eval_X,eval_C]
  rw [←mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩),norm_mul]
  have hH := zero_le_one.trans s.base_one
  exact mul_le_mul (s.adjacent i j) ((factor_upper
    (fun k => z w.η (w.v i) true-w.root k) s.one (s.distances i) _).trans s.count_q)
    (norm_nonneg _) (by positivity)

theorem pair_inverse (he : w.Equations) (hc : center w.η w.v ≠ 0) (l : Fin p) :
    w.γ l ≠ 0 ∧ ‖(w.γ l)⁻¹‖ ≤ H^7 := by
  obtain ⟨i,j,hij,hg⟩ := s.pairs l
  let k := w.enum.symm (i,true)
  refine reciprocal_estimate 6 (w.cvals_ne hc k) s.base_one (s.cvals k).2 ?_
  have hH := zero_le_one.trans s.base_one
  unfold k
  rw [w.equation_at he,eval_mul,norm_mul,norm_neg,norm_mul,norm_mul,hg]
  apply (mul_le_mul (s.transfer i) (mul_le_mul (s.upper_y i true)
    (mul_le_mul (s.upper_Q i true) (s.shortened i j hij) (norm_nonneg _) (by positivity))
    (by positivity) hH) (by positivity) hH).trans
  exact le_of_eq (by ring)

end Separation
end Window
end XXZ.Step70.Volume
