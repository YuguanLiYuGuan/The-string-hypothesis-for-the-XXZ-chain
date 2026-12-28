import XXZ.PhaseThreeNear

/-! Step 64, local §§1–2. Polynomial Jensen at arbitrary real centers,
including circles through a zero. The proof factors the polynomial
and uses Mathlib.Analysis.Polynomial.MahlerMeasure on each linear factor. -/

noncomputable section
open Polynomial
namespace XXZ.Arithmetic.Near

def kernel (a : ℂ) (r : ℝ) (z : ℂ) : ℝ := Real.posLog (r / ‖a-z‖)

private def mean (p : ℂ[X]) (a : ℂ) (r : ℝ) : ℝ :=
  (p.comp (C (r:ℂ) * X + C a)).logMahlerMeasure - Real.log ‖p.eval a‖

private theorem mean_mul (p q : ℂ[X]) (a : ℂ) (r : ℝ) (h : (p*q).eval a ≠ 0) :
    mean (p*q) a r = mean p a r + mean q a r := by
  have hn : p.comp (C (r:ℂ) * X + C a) * q.comp (C (r:ℂ) * X + C a) ≠ 0 := by
    rw [← mul_comp]
    intro he
    have h' := congrArg (eval (0:ℂ)) he
    exact h (by simpa only [eval_comp,eval_add,eval_mul,eval_X,eval_C,mul_zero,zero_add,
      eval_zero] using h')
  rw [eval_mul] at h
  unfold mean
  rw [mul_comp,logMahlerMeasure_mul_eq_add_logMahlerMeasure hn,eval_mul,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul h))
      (norm_ne_zero_iff.mpr (right_ne_zero_of_mul h))]
  ring

private theorem mean_factor (a z : ℂ) {r : ℝ} (hr : 0 < r) (hz : a - z ≠ 0) :
    mean (X - C z) a r = kernel a r z := by
  have h := norm_pos_iff.mpr hz
  rw [mean,sub_comp,X_comp,C_comp,add_sub_assoc,← map_sub,eval_sub,eval_X,eval_C,
    logMahlerMeasure_eq_log_MahlerMeasure,mahlerMeasure_C_mul_X_add_C,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,kernel,
    Real.posLog_eq_log_max_one (by positivity),← Real.log_div (by positivity) h.ne',
    ← max_div_div_right h.le, div_self h.ne',max_comm]

private theorem mean_prod (s : Multiset ℂ) (a : ℂ) {r : ℝ} (hr : 0 < r)
    (h : ((s.map (fun z => X - C z)).prod).eval a ≠ 0) :
    mean ((s.map (fun z => X - C z)).prod) a r = (s.map (kernel a r)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [mean]
  | cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons] at h
    rw [Multiset.map_cons,Multiset.prod_cons,mean_mul _ _ _ _ h,
      Multiset.map_cons,Multiset.sum_cons]
    rw [eval_mul,eval_sub,eval_X,eval_C] at h
    rw [mean_factor a z hr (left_ne_zero_of_mul h),ih (right_ne_zero_of_mul h)]

def I (n : ℕ) (x r : ℝ) : ℝ := ((zeros n).map (kernel x r)).sum / W n

theorem jensen (n : ℕ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    I n x r = (Real.circleAverage (fun z => Real.log ‖(polyC (xxzPoly n)).eval z‖) x r -
      Real.log (value n x)) / W n := by
  let p := polyC (xxzPoly n)
  have h : p.eval (x:ℂ) ≠ 0 := center_ne n x
  have e := (IsAlgClosed.splits p).eq_prod_roots
  have h' := h
  rw [e] at h'
  have hm : mean p x r = ((zeros n).map (kernel x r)).sum := by
    change mean p x r = (p.roots.map (kernel x r)).sum
    conv_lhs => rw [e,mean_mul _ _ _ _ h']
    rw [eval_mul] at h'
    rw [mean_prod _ _ hr (right_ne_zero_of_mul h')]
    simp [mean]
  rw [I,← hm,mean,logMahlerMeasure_def,show ‖p.eval (x:ℂ)‖ = value n x by
    change ‖(polyC (xxzPoly n)).eval (x:ℂ)‖ = _
    rw [← value_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (value_pos n x)]]
  have e' (θ : ℝ) : (p.comp (C (r:ℂ) * X + C (x:ℂ))).eval (circleMap 0 1 θ) =
      p.eval (circleMap x r θ) := by
    rw [eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,add_comm]
    simp [circleMap]
  simp only [Real.circleAverage_def,e',p]

end XXZ.Arithmetic.Near
