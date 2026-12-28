import XXZ.PhaseFourDetGramBalance

/-! Uniform estimates in Step70_det §4.3. The cost of the two sets of
shifted roots uses only the sum of the selected logarithmic heights.
The remaining q terms have a bound linear in q on a fixed strip. -/
noncomputable section
open Finset Matrix Complex
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ}

theorem hyperbolic {z : ℂ} (hz : 0 ≤ z.re) :
    (Real.exp z.re - 1)/2 ≤ ‖sinh z‖ ∧ ‖sinh z‖ ≤ Real.exp z.re ∧
    (Real.exp z.re - 1)/2 ≤ ‖cosh z‖ ∧ ‖cosh z‖ ≤ Real.exp z.re := by
  have h₁ := norm_sub_norm_le (exp z) (exp (-z))
  have h₂ := norm_sub_le (exp z) (exp (-z))
  have h₃ := norm_sub_norm_le (exp z) (-exp (-z))
  have h₄ := norm_add_le (exp z) (exp (-z))
  have h₅ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have h₆ := Real.one_le_exp_iff.mpr hz
  simp only [norm_neg,sub_neg_eq_add,norm_exp,neg_re] at h₁ h₂ h₃ h₄
  simp only [sinh,cosh,norm_div,Complex.norm_ofNat]
  exact ⟨by linarith only [h₁,h₅],by linarith only [h₂,h₅,h₆],
    by linarith only [h₃,h₅],by linarith only [h₄,h₅,h₆]⟩

theorem shifted_size {η v : ℂ} (hη : η.re=0) (hv : 0 ≤ v.re) (e : Bool) :
    max 1 ‖y η v e‖ ≤ 10 * max 1 ‖base v‖ := by
  let u := v + if e then η/2 else -(η/2)
  have hu : u.re=v.re := by cases e <;> simp [u,hη]
  have hh := (hyperbolic (show 0 ≤ u.re by rw [hu];exact hv)).2.1
  rw [hu] at hh
  have hm := (hyperbolic hv).1
  have ht : ‖sinh u‖ ≤ 2*‖sinh v‖+1 := by linarith only [hh,hm]
  change max 1 ‖sinh u^2‖ ≤ 10*max 1 ‖sinh v^2‖
  rw [norm_pow,norm_pow]
  apply max_le
  · linarith only [le_max_left (1:ℝ) (‖sinh v‖^2)]
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  nlinarith only [sq_nonneg (2*‖sinh v‖-1),le_max_left (1:ℝ) (‖sinh v‖^2),
    le_max_right (1:ℝ) (‖sinh v‖^2)]

theorem height_nonneg (v : Fin q → ℂ) : 0 ≤ omittedSum v :=
  sum_nonneg fun _ _ => Real.log_nonneg (le_max_left _ _)

namespace Window
variable (w : Window n q b p a)

theorem shifted_height (hη : w.η.re=0) (hv : ∀ i, 0 ≤ (w.v i).re) :
    omittedSum w.yvals ≤ 2*(q*Real.log 10+omittedSum w.root) := by
  have h (i : Fin q) (e : Bool) :
      Real.log (max 1 ‖y w.η (w.v i) e‖) ≤ Real.log 10+Real.log (max 1 ‖w.root i‖) := by
    rw [←Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (shifted_size hη (hv i) e)
  have ht := w.enum.sum_comp (fun j => Real.log (max 1 ‖values w.η w.v j‖))
  rw [Fintype.sum_prod_type] at ht
  rw [omittedSum,show (∑ i, Real.log (max 1 ‖w.yvals i‖))=_ from ht]
  rw [show (q:ℝ)*Real.log 10=∑ _ : Fin q, Real.log 10 by simp,omittedSum,
    ←sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (h i true) (h i false)

theorem strip {l M : ℝ} (hl : 0 < l) (hm : 0 ≤ M)
    {z : ℂ} (h₀ : l ≤ z.re) (h₁ : z.re ≤ 2*M) :
    (sinh z ≠ 0 ∧ |Real.log ‖sinh z‖| ≤ 2*M+|Real.log (l/2)|) ∧
    (cosh z ≠ 0 ∧ |Real.log ‖cosh z‖| ≤ 2*M+|Real.log (l/2)|) := by
  have aux (r : ℂ) (h : (Real.exp z.re -1)/2 ≤ ‖r‖) (h' : ‖r‖ ≤ Real.exp z.re) :
      r ≠ 0 ∧ |Real.log ‖r‖| ≤ 2*M+|Real.log (l/2)| := by
    have hs : l/2 ≤ ‖r‖ := by linarith only [h,h₀,Real.add_one_le_exp z.re]
    have hp : 0 < ‖r‖ := lt_of_lt_of_le (by positivity) hs
    have hh := Real.log_le_log hp h'
    rw [Real.log_exp] at hh
    refine ⟨norm_pos_iff.mp hp,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith only [Real.log_le_log (by positivity) hs,neg_le_abs (Real.log (l/2)),hm]
    · linarith only [hh,h₁,abs_nonneg (Real.log (l/2))]
  obtain ⟨a₀,a₁,b₀,b₁⟩ := hyperbolic (hl.le.trans h₀)
  exact ⟨aux _ a₀ a₁,aux _ b₀ b₁⟩

theorem boundary_eval (η v : ℂ) :
    base v+cosh (η/2)^2=cosh (v+η/2)*cosh (v-η/2) := by
  rw [cosh_add,cosh_sub,base]
  linear_combination -cosh (η/2)^2 * cosh_sq_sub_sinh_sq v -
    sinh v^2 * cosh_sq_sub_sinh_sq (η/2)

def remainderCost (η : ℂ) (l M : ℝ) :=
  4*(2*M+|Real.log (l/2)|) + |Real.log 2| + |Real.log ‖sinh η‖|

theorem strip_terms {l M : ℝ} (hl : 0 < l) (hm : 0 ≤ M)
    {η v : ℂ} (hη : η.re=0) (hs : sinh η ≠ 0) (h₀ : l ≤ v.re) (h₁ : v.re ≤ M) :
    let B := ‖base v+cosh (η/2)^2‖
    let D := ‖sinh (2*v)/2‖
    let g := ‖y η v true-y η v false‖
    B ≠ 0 ∧ D ≠ 0 ∧ g ≠ 0 ∧
      |Real.log B - Real.log D - Real.log g| ≤ remainderCost η l M := by
  have hv : (2*v).re=2*v.re := by simp
  have hp : (v+η/2).re=v.re := by simp [hη]
  have hn : (v-η/2).re=v.re := by simp [hη]
  obtain ⟨hr,hr'⟩ := (strip hl hm (z:=2*v) (by linarith) (by linarith)).1
  obtain ⟨ha,ha'⟩ := (strip hl hm (z:=v+η/2) (by linarith) (by linarith)).2
  obtain ⟨hb,hb'⟩ := (strip hl hm (z:=v-η/2) (by linarith) (by linarith)).2
  simp only [boundary_eval,y_difference,norm_mul,norm_div,Complex.norm_ofNat]
  have hA := norm_pos_iff.mpr ha
  have hB := norm_pos_iff.mpr hb
  have hR := norm_pos_iff.mpr hr
  have hS := norm_pos_iff.mpr hs
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  rw [Real.log_mul hA.ne' hB.ne',Real.log_div hR.ne' (by norm_num),
    Real.log_mul hS.ne' hR.ne',remainderCost]
  rw [abs_le] at ha' hb' hr' ⊢
  constructor
  · linarith only [ha'.1,hb'.1,hr'.2,neg_le_abs (Real.log 2),le_abs_self (Real.log ‖sinh η‖)]
  · linarith only [ha'.2,hb'.2,hr'.1,le_abs_self (Real.log 2),neg_le_abs (Real.log ‖sinh η‖)]

theorem strip_bound {l M : ℝ} (hl : 0 < l) (hm : 0 ≤ M)
    (hη : w.η.re=0) (hs : sinh w.η ≠ 0)
    (h₀ : ∀ i, l ≤ (w.v i).re) (h₁ : ∀ i, (w.v i).re ≤ M) :
    boundary w.η w.v ≠ 0 ∧ w.derivativeFactor ≠ 0 ∧ gap w.η w.v ≠ 0 ∧
    w.remainder ≤ q*remainderCost w.η l M := by
  have h (i : Fin q) := strip_terms hl hm hη hs (h₀ i) (h₁ i)
  have hb : boundary w.η w.v ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (h i).1)
  have hd : w.derivativeFactor ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (h i).2.1)
  have hg : gap w.η w.v ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (h i).2.2.1)
  refine ⟨hb,hd,hg,?_⟩
  unfold boundary at hb
  unfold derivativeFactor at hd
  unfold gap at hg
  rw [remainder,boundary,derivativeFactor,gap,Real.log_prod (prod_ne_zero_iff.mp hb),
    Real.log_prod (prod_ne_zero_iff.mp hd),Real.log_prod (prod_ne_zero_iff.mp hg),
    ←sum_sub_distrib,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : Fin q, remainderCost w.η l M)
  · exact sum_le_sum fun i _ => (h i).2.2.2
  simp

end Window
end XXZ.Step70.Volume
