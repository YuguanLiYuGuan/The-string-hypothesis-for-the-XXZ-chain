import XXZ.PhaseFourDetGramRight

/-! Step70_det §4.1. At a shifted node the product in its Lagrange
denominator contains every shifted difference. Use the exact selected
root equation on their product before estimating any one factor. -/
noncomputable section
open Polynomial Finset Complex
namespace XXZ.Step70.Volume
open Step68.Shift
variable {N n q b p a : ℕ}

theorem denominator_prod (r : Fin q → ℂ) (i : Fin q) :
    denominator r i=∏ j, if i=j then 1 else r i-r j := by
  rw [←mul_prod_erase _ _ (mem_univ i),ite_eq_left rfl,one_mul]
  exact prod_congr rfl fun j hj => (ite_eq_right (Ne.symm (mem_erase.mp hj).1)).symm

def difference (η v : ℂ) (e : Bool) := y η v e - y η v (!e)

theorem difference_norm (η v : ℂ) (e : Bool) :
    ‖difference η v e‖ = ‖y η v true-y η v false‖ := by
  cases e
  · exact norm_sub_rev _ _
  rfl

theorem denominator_shift (f : Fin N ≃ Fin q × Bool) (η : ℂ) (v : Fin q → ℂ)
    (i : Fin q) (e : Bool) :
    denominator (values η v ∘ f) (f.symm (i,e)) =
    difference η (v i) e * denominator (base ∘ v) i *
      (omitted v i).eval (z η (v i) e) := by
  let g := fun j : Fin q × Bool =>
    if (i,e)=j then (1:ℂ) else y η (v i) e-values η v j
  have hx : denominator (values η v ∘ f) (f.symm (i,e))=∏ j, g j := by
    rw [denominator_prod,←f.prod_comp g]
    simp only [g,Function.comp_apply,f.apply_symm_apply,Equiv.symm_apply_eq]
    rfl
  rw [hx,Fintype.prod_prod_type,←mul_prod_erase _ _ (mem_univ i)]
  have h : (∏ t, g (i,t))=difference η (v i) e := by
    cases e <;> simp [g,difference,values]
  rw [h,mul_assoc,denominator,omitted,eval_prod,←prod_mul_distrib]
  apply congrArg (difference η (v i) e * ·)
  refine prod_congr rfl fun j hj => ?_
  have hij : i≠j := Ne.symm (mem_erase.mp hj).1
  simpa [g,values,hij] using shifted η (v i) (v j) e

namespace Window
variable (w : Window n q b p a)

theorem cvals_ne (hc : center w.η w.v ≠ 0) (j : Fin (2*q)) : w.cvals j ≠ 0 := by
  have he : (∏ i, ‖w.cvals i‖) ≠ 0 := by
    rw [w.product_c]
    exact pow_ne_zero _ (pow_ne_zero _ hc)
  exact norm_ne_zero_iff.mp (prod_ne_zero_iff.mp he j (mem_univ j))

theorem equation_at (he : w.Equations) (i : Fin q) (e : Bool) :
    w.cvals (w.enum.symm (i,e)) =
    -w.t i * ((1+y w.η (w.v i) e)*(w.Q₀*omitted w.v i).eval (z w.η (w.v i) e)) := by
  rw [cvals,yvals,Function.comp_apply,Equiv.apply_symm_apply,values]
  exact he i e

theorem denominator_identity (he : w.Equations) (i : Fin q) (e : Bool) :
    denominator w.yvals (w.enum.symm (i,e)) *
      (-w.t i*(1+y w.η (w.v i) e)*w.Q₀.eval (z w.η (w.v i) e)) =
      difference w.η (w.v i) e * denominator w.root i * w.cvals (w.enum.symm (i,e)) := by
  rw [yvals,denominator_shift,w.equation_at he,eval_mul,root]
  ring

theorem denominator_inverse (he : w.Equations) (hr : Function.Injective w.root)
    (hg : gap w.η w.v ≠ 0) (hc : center w.η w.v ≠ 0) (i : Fin q) (e : Bool) :
    (denominator w.yvals (w.enum.symm (i,e)))⁻¹ =
    (-w.t i*(1+y w.η (w.v i) e)*w.Q₀.eval (z w.η (w.v i) e)) *
    ((difference w.η (w.v i) e)⁻¹ * (denominator w.root i)⁻¹ *
      (w.cvals (w.enum.symm (i,e)))⁻¹) := by
  have ht : difference w.η (w.v i) e ≠ 0 := by
    rw [←norm_ne_zero_iff,difference_norm]
    exact prod_ne_zero_iff.mp hg i (mem_univ i)
  have hd := denominator_ne hr i
  have hz := w.cvals_ne hc (w.enum.symm (i,e))
  apply inv_eq_of_mul_eq_one_right
  rw [←mul_assoc,w.denominator_identity he]
  simp only [←mul_inv, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero ht hd) hz)]

theorem denominator_bound {H : ℝ} (hH : 1 ≤ H) (he : w.Equations)
    (hr : Function.Injective w.root) (hg : gap w.η w.v ≠ 0) (hc : center w.η w.v ≠ 0)
    (ht : ∀ i, ‖w.t i‖ ≤ H) (hy : ∀ i e, ‖1+y w.η (w.v i) e‖ ≤ H)
    (hQ : ∀ i e, ‖w.Q₀.eval (z w.η (w.v i) e)‖ ≤ H)
    (hd : ∀ i, ‖(y w.η (w.v i) true-y w.η (w.v i) false)⁻¹‖ ≤ H)
    (hf : ∀ i, ‖(denominator w.root i)⁻¹‖ ≤ H) (hz : ∀ j, ‖(w.cvals j)⁻¹‖ ≤ H)
    (j : Fin (2*q)) : ‖(denominator w.yvals j)⁻¹‖ ≤ H^6 := by
  have h₀ := zero_le_one.trans hH
  obtain ⟨⟨i,e⟩,rfl⟩ := w.enum.symm.surjective j
  rw [w.denominator_inverse he hr hg hc]
  simp only [norm_mul,norm_neg,norm_inv,difference_norm]
  simp only [norm_inv] at hd hf hz
  rw [show H^6=H*H*H*(H*H*H) by ring]
  exact mul_le_mul
    (mul_le_mul (mul_le_mul (ht i) (hy i e) (norm_nonneg _) h₀)
      (hQ i e) (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul (hd i) (hf i) (by positivity) h₀)
      (hz _) (by positivity) (by positivity))
    (by positivity) (by positivity)

end Window
theorem product_inverse_le {K : ℝ} (hK : 1 ≤ K) (r : Fin q → ℂ)
    (S : Finset (Fin q)) (hr : ∀ i ∈ S, ‖(r i)⁻¹‖ ≤ K) :
    ‖(∏ i ∈ S, r i)⁻¹‖ ≤ K^q := by
  rw [←prod_inv_distrib,norm_prod]
  apply le_trans (b:=∏ _ ∈ S, K)
  · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hr
  rw [prod_const]
  apply pow_le_pow_right₀ hK
  simpa using card_le_univ S

theorem denominator_separated {K : ℝ} (hK : 1 ≤ K) {r : Fin q → ℂ} (i : Fin q)
    (hr : ∀ j, i≠j → ‖(r i-r j)⁻¹‖ ≤ K) : ‖(denominator r i)⁻¹‖ ≤ K^q :=
  product_inverse_le hK (fun j => r i-r j) _ fun j hj => hr j (Ne.symm (mem_erase.mp hj).1)

theorem monic_separated {K : ℝ} (hK : 1 ≤ K) (r : Fin q → ℂ) (z : ℂ)
    (hr : ∀ j, ‖(z-r j)⁻¹‖ ≤ K) : ‖((monicProduct r).eval z)⁻¹‖ ≤ K^q := by
  simp only [monicProduct,eval_prod,eval_sub,eval_X,eval_C]
  exact product_inverse_le hK (fun j => z-r j) _ fun j _ => hr j

theorem monic_upper {K : ℝ} (r : Fin q → ℂ) {z : ℂ} (hz : 1+‖z‖ ≤ K) :
    ‖(monicProduct r).eval z‖ ≤ K^q * Real.exp (omittedSum r) := by
  have hh : (∏ j, max 1 ‖r j‖) = Real.exp (omittedSum r) := by
    have hh : 0 < ∏ j, max 1 ‖r j‖ := by positivity
    rw [←Real.exp_log hh,Real.log_prod (fun j _ => by positivity)]
    rfl
  simp only [monicProduct,eval_prod,eval_sub,eval_X,eval_C,norm_prod]
  rw [←hh,show K^q=∏ _ : Fin q, K by simp,←prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  apply (norm_sub_le _ _).trans
  have h1 : ‖z‖ ≤ ‖z‖ * max 1 ‖r j‖ :=
    le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hz (show 0 ≤ max 1 ‖r j‖ by positivity))
  linarith only [h1,le_max_right (1:ℝ) ‖r j‖]

end XXZ.Step70.Volume
