import XXZ.PhaseFourDetOrbitDenominator

/-! Step 65 orbit §2 (5), the lower estimate from (3).
Both summands contain the same factor rowNorm r z. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion
variable {m d M N : ℕ} {R H D : ℂ[X]} {r : Rows m} {z v c : ℂ} {B : ℝ}

def productCost (m M N : ℕ) (R H : ℂ[X]) :=
  m*(10:ℝ)^m * (coeffSum R*10^M) * (coeffSum H*10^(N-M))

def combined (m M N : ℕ) (R H : ℂ[X]) (B : ℝ) :=
  productCost m M N R H + m*(B*10^(N+m))

def separationCost (m M N : ℕ) (R H : ℂ[X]) (B : ℝ) (c : ℂ) :=
  6^(M+N) * ‖c‖⁻¹ * combined m M N R H B

theorem weighted_product (hm : 2 ≤ m) (hN : M ≤ N) (hR : R.natDegree = M)
    (hr : Expanded (orbitLambda m d) R r M)
    (he : (orbitEll m d).eval (s v) = z) (hh : H.natDegree ≤ N-M) :
    ‖(Step61.Limit.prodForm (cosh (angle d m)) M R * H).eval (s v)‖ ≤
      productCost m M N R H * rowNorm r z * b m z^N := by
  have hm' : 0 < m := by omega
  have hy := ell_upper hm' he
  have hz := b_pos m z
  have hx := shift_upper (η:=angle d m/2) (by simp [angle_re]) hy
  have hx' : ‖s (v-angle d m/2)‖ ≤ 10*b m z := by
    rw [sub_eq_add_neg]
    exact shift_upper (by simp [angle_re]) hy
  have h₁ := hr.weighted hx ((orbit_values (angle_eq hm' d) v).1.trans he)
  have h₂ := eval_shifted hR.le hx'
  have h₃ := eval_shifted hh (show ‖s v‖ ≤ 10*b m z by linarith)
  rw [eval_mul,Step61.Limit.prod_eval (argSum_eval v (angle d m)) (argProd_eval v (angle d m))
    R hR,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))
    h₃ (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans h₁) ((norm_nonneg _).trans h₂))).trans
  have hx'' : b m z^N = b m z^M * b m z^(N-M) := by
    rw [←pow_add,Nat.add_sub_of_le hN]
  rw [hx'']
  exact le_of_eq (by unfold productCost;ring)

theorem separation (hm : 2 ≤ m) (hd : d.Coprime m) (hN : M ≤ N)
    (hR : R.natDegree = M) (hr : Expanded (orbitLambda m d) R r M)
    (hh : H.natDegree ≤ N-M) (hD : D.natDegree ≤ N)
    (hb : ∀ i : Fin m, coeffSum (W (angle d m) D (X^i.val)) ≤ B)
    (hc : c ≠ 0)
    (he : C c * X^(M+N) =
      Step61.Limit.prodForm (cosh (angle d m)) M R * H + W (angle d m) D R) :
    Separation r M ((separationCost m M N R H B c)^2) := by
  intro z
  have hm' : 0 < m := by omega
  obtain ⟨v,hv,hy⟩ := select_point hm hd z
  have hz := b_pos m z
  have ha := weighted_product hm hN hR hr hv hh
  have hw := weighted_W hm hd hr hv (show ‖s v‖ ≤ 10*b m z by linarith [ell_upper hm' hv]) hD hb
  have h₁ : ‖c‖ * ‖s v‖^(M+N) ≤ combined m M N R H B * rowNorm r z * b m z^N := by
    have ht : ‖(C c * X^(M+N)).eval (s v)‖ = ‖c‖*‖s v‖^(M+N) := by
      rw [eval_mul,eval_C,eval_pow,eval_X,norm_mul,norm_pow]
    rw [←ht,he,eval_add]
    apply (norm_add_le _ _).trans
    apply (add_le_add ha hw).trans
    exact le_of_eq (by unfold combined;ring)
  have h₂ : b m z^M ≤ separationCost m M N R H B c * rowNorm r z := by
    apply le_of_mul_le_mul_right _ (pow_pos hz N)
    rw [←pow_add]
    apply (pow_le_pow_left₀ hz.le (ell_lower hm' hv hy) (M+N)).trans
    rw [mul_pow]
    have hx := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 6^(M+N)*‖c‖⁻¹ by positivity)
    rw [←mul_assoc,mul_assoc (6^(M+N)) ‖c‖⁻¹,inv_mul_cancel₀ (norm_pos_iff.mpr hc).ne',
      mul_one] at hx
    exact hx.trans (le_of_eq (by unfold separationCost;ring))
  have h₃ := pow_le_pow_left₀ (pow_nonneg hz.le M) h₂ 2
  rw [mul_pow,rowNorm,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h₃
  exact h₃

end XXZ.Step65.Orbits.Annulus
