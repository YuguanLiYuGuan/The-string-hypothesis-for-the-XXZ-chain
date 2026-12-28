import XXZ.PhaseFourDetGramSeparation

/-! Step70_det §4.2 after (11). Bounds on each column in terms of
its own transfer value and Lagrange denominator. -/
noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step70.Volume
variable {q b n : ℕ} {H : ℝ}

def factorCost (r : Fin q → ℂ) := ∏ i, (1+‖r i‖)

theorem factorCost_nonneg (r : Fin q → ℂ) : 0 ≤ factorCost r := by
  unfold factorCost;positivity

theorem factorCost_le (r : Fin q → ℂ) : factorCost r ≤ Real.exp (q + omittedSum r) := by
  have he : Real.exp (omittedSum r)=∏ i, max 1 ‖r i‖ := by
    have hp : 0 < ∏ i, max 1 ‖r i‖ := by positivity
    have h := Real.exp_log hp
    rw [Real.log_prod (fun i _ => by positivity)] at h
    exact h
  rw [factorCost,Real.exp_add,he,show Real.exp q=∏ _ : Fin q, Real.exp 1 by
    rw [prod_const,card_univ,Fintype.card_fin,←Real.exp_nat_mul,mul_one],←prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  have h := Real.add_one_le_exp 1
  apply le_trans _ (mul_le_mul_of_nonneg_right h (show 0 ≤ max 1 ‖r i‖ by positivity))
  linarith only [le_max_left (1:ℝ) ‖r i‖,le_max_right (1:ℝ) ‖r i‖]

theorem leave_cost (r : Fin q → ℂ) (i : Fin q) (k : ℕ) :
    ‖(leave r i).coeff k‖ ≤ factorCost r := by
  apply (coeff_product r _ _).trans
  rw [factorCost,←mul_prod_erase _ _ (mem_univ i)]
  exact le_mul_of_one_le_left (by positivity) (by simp)

theorem differential_cost (r ξ : Fin q → ℂ) (i j : Fin q) :
    ‖differential r ξ i j‖ ≤ ‖ξ j‖*factorCost r := by
  rw [differential,Matrix.of_apply,columnPoly,coeff_C_mul,norm_mul,norm_neg]
  exact mul_le_mul_of_nonneg_left (leave_cost r j i.val) (norm_nonneg _)

theorem multiply_cost (r : Fin b → ℂ) (q : ℕ) :
    Entry (multiply b q (monicProduct r)) (factorCost r) := by
  have hh (i j : ℕ) : ‖(monicProduct r * X^j).coeff i‖ ≤ factorCost r := by
    rw [coeff_mul_X_pow']
    split
    · exact coeff_product r _ _
    rw [norm_zero]
    exact factorCost_nonneg _
  intro i j
  rcases i with i|i
  · exact hh i.val j.val
  · exact hh (b+i.val) j.val

theorem input_cost (r : Fin b → ℂ) (x ξ : Fin q → ℂ) (i : Fin b ⊕ Fin q) (j : Fin q) :
    ‖(multiply b q (monicProduct r) * differential x ξ) i j‖ ≤
      q*(factorCost r * (‖ξ j‖ * factorCost x)) := by
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ : Fin q, factorCost r * (‖ξ j‖ * factorCost x))
  · refine sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul (multiply_cost r q i k) (differential_cost x ξ k j)
      (norm_nonneg _) (factorCost_nonneg _)
  simp

theorem interpolation_cost {x : Fin q → ℂ} (hx : Function.Injective x)
    (t : Fin q → ℂ) (i j : Fin q) :
    ‖interpolation x t i j‖ ≤ factorCost x * ‖(denominator x j)⁻¹‖ * ‖t j‖ := by
  have h : (vandermonde x)⁻¹=lagrange x := by
    exact Matrix.inv_eq_right_inv (eval_lagrange hx)
  rw [interpolation,h,mul_diagonal,lagrange_apply,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (leave_cost x j i.val) (norm_nonneg _)) (norm_nonneg _)

def inputOrder (q : ℕ) : Fin (2*q) ≃ Fin q × Bool :=
  (Window.uj q).trans
    { toFun := Sum.elim (fun j => (j,true)) (fun j => (j,false))
      invFun := fun p => if p.2 then Sum.inl p.1 else Sum.inr p.1
      left_inv := by rintro (j|j) <;> rfl
      right_inv := by rintro ⟨j,_|_⟩ <;> rfl }

theorem source_cost (r : Fin b → ℂ) {x : Fin q → ℂ} (hx : Function.Injective x)
    (ξ t t' : Fin q → ℂ) (hH : 1 ≤ H) (hq : (q:ℝ) ≤ H)
    (hr : factorCost r ≤ H) (hf : factorCost x ≤ H)
    (i : ((Fin b ⊕ Fin q) ⊕ (Fin q ⊕ Fin b))) (j : Fin (2*q))
    (hs : ‖ξ (inputOrder q j).1‖ ≤ H)
    (hd : ‖(denominator x (inputOrder q j).1)⁻¹‖ ≤ H)
    (ht : ‖t (inputOrder q j).1‖ ≤ H^5)
    (hm : ‖motion ξ t' (inputOrder q j).1‖ ≤ H^5) :
    ‖inputMap b (monicProduct r) x ξ t t' i (Window.uj q j)‖ ≤ H^7 := by
  have h₀ := zero_le_one.trans hH
  have ha (g : Fin q → ℂ) (k l : Fin q) (hl : ‖(denominator x l)⁻¹‖ ≤ H)
      (hg : ‖g l‖ ≤ H^5) : ‖interpolation x g k l‖ ≤ H^7 := by
    apply (interpolation_cost hx g k l).trans
    exact (mul_le_mul (mul_le_mul hf hl (norm_nonneg _) h₀)
      hg (norm_nonneg _) (by positivity)).trans_eq (by ring)
  simp only [inputOrder,Equiv.trans_apply,Equiv.coe_fn_mk] at hs hd ht hm
  rcases hj : Window.uj q j with l|l
  · rw [hj] at hs hd hm
    rcases i with i|i
    · apply (input_cost r x ξ i l).trans
      have hf₀ := factorCost_nonneg x
      have hr₀ := factorCost_nonneg r
      calc
        _ ≤ H*(H*(H*H)) := by
          exact mul_le_mul hq (mul_le_mul hr
            (mul_le_mul hs hf hf₀ h₀) (by positivity) h₀) (by positivity) h₀
        _ = H^4 := by ring
        _ ≤ _ := pow_le_pow_right₀ hH (by decide)
    rcases i with i|i
    · exact ha (motion ξ t') i l hd hm
    · change ‖(0:ℂ)‖ ≤ H^7
      rw [norm_zero]
      positivity
  rw [hj] at hd ht
  rcases i with i|i
  · change ‖(0:ℂ)‖ ≤ H^7
    rw [norm_zero]
    positivity
  rcases i with i|i
  · exact ha t i l hd ht
  change ‖(0:ℂ)‖ ≤ H^7
  rw [norm_zero]
  positivity

end XXZ.Step70.Volume
