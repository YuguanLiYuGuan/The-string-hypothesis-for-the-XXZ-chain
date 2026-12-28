import XXZ.PhaseFourDetGramInverses

/-! Step70_det §4.1 on a fixed strip l ≤ Re v ≤ M. Only coefficients
of T and the unselected height, and no shifted separations, are needed
besides the ordinary polynomial lower bound on root distances. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ} {l M K H : ℝ}

theorem finite_eval {T : ℂ[X]} {x : ℂ} (hd : T.degree<n)
    (hK : 1 ≤ K) (hx : ‖x‖ ≤ K) (ht : ∀ i : Fin n, ‖T.coeff i.val‖ ≤ H) :
    ‖T.eval x‖ ≤ n*(H*K^n) := by
  rw [eval_eq_sum,←sum_fin (fun i c => c*x^i) (by simp) hd]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ : Fin n, H*K^n)
  · refine sum_le_sum fun i _ => ?_
    rw [norm_mul,norm_pow]
    exact mul_le_mul (ht i) ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans
      (pow_le_pow_right₀ hK i.isLt.le)) (by positivity) ((norm_nonneg _).trans (ht i))
  simp

theorem transfer_eval {T : ℂ[X]} {x : ℂ} (hd : T.degree<n)
    (hK : 1 ≤ K) (hx : ‖x‖ ≤ K) (hn : (n:ℝ) ≤ K^n) (ht : ∀ i, ‖T.coeff i‖ ≤ K^n) :
    ‖T.eval x‖ ≤ (K^n)^3 ∧ ‖T.derivative.eval x‖ ≤ (K^n)^4 := by
  have hp := zero_le_one.trans hK
  have hh (i : Fin n) : ‖T.derivative.coeff i.val‖ ≤ K^n*K^n := by
    rw [coeff_derivative,norm_mul]
    have he : ‖(↑i.val:ℂ)+1‖ ≤ K^n := by
      rw [←Nat.cast_succ,Complex.norm_natCast]
      exact (Nat.cast_le.mpr i.isLt).trans hn
    exact mul_le_mul (ht _) he (norm_nonneg _) (by positivity)
  constructor
  · apply (finite_eval hd hK hx (fun i => ht _)).trans
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)
  apply (finite_eval (degree_derivative_le.trans_lt hd) hK hx hh).trans
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)

theorem inverse_sinh {z : ℂ} (hl : 0 < l) (h : l ≤ z.re) :
    ‖(sinh z)⁻¹‖ ≤ 2/l := by
  have h0 := (hyperbolic (hl.le.trans h)).1
  have hh : l/2 ≤ ‖sinh z‖ := by
    linarith only [h,h0,Real.add_one_le_exp z.re]
  rw [norm_inv,show 2/l=(l/2)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (by positivity) hh

namespace Window
variable {w : Window n q b p a}

structure Strip (w : Window n q b p a) (l M K : ℝ) : Prop where
  low : 0 < l
  high : 0 ≤ M
  lower : ∀ i, l ≤ (w.v i).re
  upper : ∀ i, (w.v i).re ≤ M
  imag : w.η.re=0
  angle : ‖(sinh w.η)⁻¹‖ ≤ K
  size : 1 + 2*Real.exp (2*M) ≤ K
  away : 4/l ≤ K

namespace Strip
variable (s : w.Strip l M K)
include s

theorem one : 1 ≤ K := by linarith only [s.size,Real.exp_pos (2*M)]

theorem bound {u : ℂ} (hu : l ≤ u.re) (hm : u.re ≤ M) :
    ‖base u‖ ≤ Real.exp (2*M) ∧ ‖(base u)⁻¹‖ ≤ K^2 := by
  have hh := (hyperbolic (s.low.le.trans hu)).2.1
  unfold base
  rw [norm_pow,←inv_pow,norm_pow]
  constructor
  · rw [two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hh.trans (Real.exp_le_exp.mpr hm)) _
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (inverse_sinh s.low hu).trans ((div_le_div_of_nonneg_right
    (by norm_num) s.low.le).trans s.away)

theorem root_bound (i : Fin q) : ‖w.root i‖ ≤ Real.exp (2*M) :=
  (s.bound (s.lower i) (s.upper i)).1

theorem y_bound (i : Fin q) (e : Bool) :
    ‖y w.η (w.v i) e‖ ≤ Real.exp (2*M) ∧ ‖(y w.η (w.v i) e)⁻¹‖ ≤ K^2 := by
  unfold y
  apply s.bound
  · cases e <;> simpa [s.imag] using s.lower i
  cases e <;> simpa [s.imag] using s.upper i

theorem z_bound (i : Fin q) (e : Bool) :
    ‖z w.η (w.v i) e‖ ≤ Real.exp (2*M) := by
  unfold z
  apply (s.bound _ _).1
  · cases e <;> simpa [s.imag] using s.lower i
  cases e <;> simpa [s.imag] using s.upper i

theorem distance_bound (i j : Fin q) :
    ‖z w.η (w.v i) true-w.root j‖ ≤ K := by
  apply (norm_sub_le _ _).trans
  linarith only [s.z_bound i true,s.root_bound j,s.size]

theorem sum_bound (i j : Fin q) : ‖sinh (w.v i+w.η+w.v j)‖ ≤ K := by
  have hh : (w.v i+w.η+w.v j).re=(w.v i).re+(w.v j).re := by simp [s.imag]
  apply (hyperbolic (z:=w.v i+w.η+w.v j)
    (by linarith only [hh,s.low,s.lower i,s.lower j])).2.1.trans
  apply (Real.exp_le_exp.mpr (show _ ≤ 2*M by
    linarith only [hh,s.upper i,s.upper j])).trans
  linarith only [s.size,Real.exp_pos (2*M)]

theorem speed_bound (i : Fin q) : ‖w.speed i‖ ≤ K ∧ ‖(w.speed i)⁻¹‖ ≤ K := by
  have hr : (2*w.v i).re=2*(w.v i).re := by simp
  have hh : l ≤ (2*w.v i).re := by linarith only [hr,s.low,s.lower i]
  have hb := (hyperbolic (s.low.le.trans hh)).2.1
  have hu := hb.trans (Real.exp_le_exp.mpr (show _ ≤ 2*M by linarith only [hr,s.upper i]))
  rw [speed,norm_div,inv_div,norm_div,Complex.norm_ofNat]
  constructor
  · linarith only [hu,s.size,Real.exp_pos (2*M)]
  rw [div_eq_mul_inv,←norm_inv]
  apply (mul_le_mul_of_nonneg_left (inverse_sinh s.low hh) (show (0:ℝ) ≤ 2 by norm_num)).trans
  exact le_trans (by exact le_of_eq (show 2*(2/l)=4/l by ring)) s.away

theorem gap_bound (i : Fin q) :
    ‖(y w.η (w.v i) true-y w.η (w.v i) false)⁻¹‖ ≤ K^2 := by
  have hr : l ≤ (2*w.v i).re := by
    rw [show (2*w.v i).re=2*(w.v i).re by simp]
    linarith only [s.lower i,s.low]
  rw [y_difference,mul_inv,norm_mul,sq]
  exact mul_le_mul s.angle ((inverse_sinh s.low hr).trans
    ((div_le_div_of_nonneg_right (by norm_num) s.low.le).trans s.away))
    (norm_nonneg _) (zero_le_one.trans s.one)

end Strip
end Window
end XXZ.Step70.Volume
