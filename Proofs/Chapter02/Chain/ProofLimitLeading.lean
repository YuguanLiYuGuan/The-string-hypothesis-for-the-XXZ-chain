import AnnalsGibbs.OpenResult
import AnnalsGibbs.ActionResult
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Leading terms of the scalar transfer eigenvalues in §2. We divide the
periodic TQ quotient by the unshifted bulk product, and the open quotient
by its unshifted bulk product times exp(η) exp(2u). -/
noncomputable section
namespace XXZ.Annals55.RegularLimit

open Filter Complex AnnalsGibbs.Q.Generic.ABA.Open
open scoped Topology
set_option maxHeartbeats 1200000

private theorem decay :
    Tendsto (fun x : ℝ => exp (-(x:ℂ))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ofReal_zero,ofReal_exp,ofReal_neg] using
    (continuous_ofReal.tendsto _).comp Real.tendsto_exp_neg_atTop_nhds_zero

private theorem s_lim (a : ℂ) :
    Tendsto (fun x : ℝ => sinh (x+a) * exp (-x)) atTop (𝓝 (exp a / 2)) := by
  have he : Tendsto (fun x : ℝ => (exp a - exp (-a)*exp (-x)*exp (-x))/2) atTop
      (𝓝 (exp a / 2)) := by
    simpa using (tendsto_const_nhds (x := exp a) |>.sub
      ((decay.const_mul (exp (-a))).mul decay)).div_const 2
  refine he.congr fun x => ?_
  rw [sinh,neg_add,exp_add,exp_add,exp_neg (x : ℂ)]
  field_simp

private theorem c_lim (a : ℂ) :
    Tendsto (fun x : ℝ => cosh (x+a) * exp (-x)) atTop (𝓝 (exp a / 2)) := by
  have he : Tendsto (fun x : ℝ => (exp a + exp (-a)*exp (-x)*exp (-x))/2) atTop
      (𝓝 (exp a / 2)) := by
    simpa using (tendsto_const_nhds (x := exp a) |>.add
      ((decay.const_mul (exp (-a))).mul decay)).div_const 2
  refine he.congr fun x => ?_
  rw [cosh,neg_add,exp_add,exp_add,exp_neg (x : ℂ)]
  field_simp

private theorem ratio (a d : ℂ) :
    Tendsto (fun x : ℝ => sinh ((x:ℂ)+d+a) / sinh ((x:ℂ)+a)) atTop (𝓝 (exp d)) := by
  have h := (s_lim (d+a)).div (s_lim a) (div_ne_zero (exp_ne_zero _) two_ne_zero)
  rw [exp_add d a, show exp d * exp a / 2 / (exp a / 2) = exp d by field_simp] at h
  exact h.congr fun x => by
    dsimp
    rw [mul_div_mul_right _ _ (exp_ne_zero _), add_assoc]

variable {L M : ℕ}

def sites (v : Fin M → ℂ) (u : ℂ) := ∏ i, sinh (u-v i)

private theorem sites_lim (v : Fin M → ℂ) (d : ℂ) :
    Tendsto (fun x : ℝ => sites v (x+d) / sites v x) atTop (𝓝 (exp d ^ M)) := by
  simpa only [sites,sub_eq_add_neg,Finset.prod_div_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin] using
    tendsto_finsetProd (Finset.univ : Finset (Fin M)) (fun i _ => ratio (-v i) d)

theorem periodic_leading (θ : Fin L → ℂ) (v : Fin M → ℂ) (η z : ℂ) (hm : M ≤ L) :
    Tendsto (fun x : ℝ =>
      (sites θ (x+η) * sites v (x-η) + z * sites θ x * sites v (x+η)) /
      sites v x / sites θ x) atTop (𝓝 (exp η ^ (L-M) + z * exp η ^ M)) := by
  have h := ((sites_lim θ η).mul (sites_lim v (-η))).add ((sites_lim v η).const_mul z)
  rw [exp_neg,inv_pow,← pow_sub₀ _ (exp_ne_zero _) hm] at h
  have hn : ∀ᶠ x : ℝ in atTop, sites θ x ≠ 0 := by
    filter_upwards [(sites_lim θ η).eventually_ne (pow_ne_zero _ (exp_ne_zero _))] with x hx
    exact fun he => hx (by simp [he])
  refine h.congr' ?_
  filter_upwards [hn] with x hx
  simp only [sub_eq_add_neg,div_eq_mul_inv]
  rw [add_mul,add_mul]
  have hi := mul_inv_cancel₀ hx
  linear_combination -z * sites v (x+η) * (sites v x)⁻¹ * hi

private theorem double_ratio (a d : ℂ) :
    Tendsto (fun x : ℝ => sinh ((x:ℂ)+x+d+a) / sinh ((x:ℂ)+x+a)) atTop
      (𝓝 (exp d)) := by
  simpa only [Function.comp_def,ofReal_add] using
    (ratio a d).comp (show Tendsto (fun x : ℝ => x+x) atTop atTop from tendsto_id.atTop_add_atTop tendsto_id)

private theorem bulk_lim (v : Fin L → ℂ) (d : ℂ) :
    Tendsto (fun x : ℝ => bulk v (x+d) / bulk v x) atTop (𝓝 (exp d ^ (2*L))) := by
  simpa only [bulk,sub_eq_add_neg,div_mul_div_comm,Finset.prod_div_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,← sq,pow_mul] using
    tendsto_finsetProd (Finset.univ : Finset (Fin L))
      (fun i _ => (ratio (-v i) d).mul (ratio (v i) d))

private theorem poly_lim (v : Fin M → ℂ) (d η : ℂ) :
    Tendsto (fun x : ℝ => poly η v Finset.univ (x+d) / poly η v Finset.univ x) atTop
      (𝓝 (exp d ^ (2*M))) := by
  simpa only [poly,sub_eq_add_neg,add_assoc,div_mul_div_comm,Finset.prod_div_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,← sq,pow_mul] using
    tendsto_finsetProd (Finset.univ : Finset (Fin M))
      (fun i _ => (ratio (-v i) d).mul (ratio (v i+η) d))

private theorem b_lim (p a : ℂ) :
    Tendsto (fun x : ℝ => b p (x+a) * exp (-x)) atTop (𝓝 ((1+p)*exp a / 2)) := by
  have he := (c_lim a).add ((s_lim a).const_mul p)
  rw [show exp a / 2 + p * (exp a / 2) = (1+p)*exp a/2 by ring] at he
  simpa only [b,add_mul,mul_assoc] using he

def boundaryCoeff (p q : ℂ) := (1+p)*(1+q)/4

private theorem plus_lim (p q : ℂ) :
    Tendsto (fun x : ℝ => ends p q x * exp (-x)^2) atTop (𝓝 (boundaryCoeff p q)) := by
  have h := (b_lim p 0).mul (b_lim q 0)
  simp only [add_zero,exp_zero,mul_one] at h
  rw [show (1+p)/2*((1+q)/2) = boundaryCoeff p q by unfold boundaryCoeff; ring] at h
  exact h.congr fun x => by dsimp [ends]; ring

private theorem minus_lim (p q η : ℂ) :
    Tendsto (fun x : ℝ => ends p q (-x-η) * exp (-x)^2) atTop
      (𝓝 (boundaryCoeff (-p) (-q) * exp η ^ 2)) := by
  have h := (b_lim (-p) η).mul (b_lim (-q) η)
  rw [show (1+ -p)*exp η/2*((1+ -q)*exp η/2) = boundaryCoeff (-p) (-q) * exp η ^ 2 by
    unfold boundaryCoeff; ring] at h
  refine h.congr fun x => ?_
  dsimp only [ends,b]
  rw [show -(x:ℂ)-η = -((x:ℂ)+η) by ring,cosh_neg,sinh_neg]
  ring

theorem open_leading (θ : Fin L → ℂ) (v : Fin M → ℂ) (η p q : ℂ) (hm : M ≤ L) :
    Tendsto (fun x : ℝ =>
      numerator η θ p q v x / (t η x * poly η v Finset.univ x) /
      (bulk θ x * exp η * exp (x+x : ℂ))) atTop
      (𝓝 (boundaryCoeff p q * exp η ^ (2*(L-M)) + boundaryCoeff (-p) (-q) * exp η ^ (2*M))) := by
  have hr : Tendsto (fun x : ℝ => r η x / t η x) atTop (𝓝 (exp η)) :=
    double_ratio η η
  have hs : Tendsto (fun x : ℝ => sinh (x+x : ℂ) / t η x) atTop (𝓝 ((exp η)⁻¹)) := by
    simpa only [add_assoc,neg_add_cancel,add_zero,exp_neg,t] using! double_ratio η (-η)
  have h := ((((hr.mul (plus_lim p q)).mul (bulk_lim θ η)).mul (poly_lim v (-η) η)).add
    ((hs.mul (minus_lim p q η)).mul (poly_lim v η η))).div_const (exp η)
  have hη := exp_ne_zero η
  rw [exp_neg,inv_pow] at h
  have ha : exp η ^ (2*L) = exp η ^ (2*(L-M)) * exp η ^ (2*M) := by
    rw [← pow_add,← Nat.mul_add,Nat.sub_add_cancel hm]
  rw [ha] at h
  have hnum : (exp η * boundaryCoeff p q * (exp η ^ (2*(L-M)) * exp η ^ (2*M)) *
        (exp η ^ (2*M))⁻¹ + (exp η)⁻¹ * (boundaryCoeff (-p) (-q) * exp η ^ 2) * exp η ^ (2*M)) /
        exp η = boundaryCoeff p q * exp η ^ (2*(L-M)) + boundaryCoeff (-p) (-q) * exp η ^ (2*M) := by
    field_simp
  rw [hnum] at h
  refine h.congr' ?_
  have hn : ∀ᶠ x : ℝ in atTop, bulk θ x ≠ 0 := by
    filter_upwards [(bulk_lim θ η).eventually_ne (pow_ne_zero _ hη)] with x hx
    exact fun he => hx (by simp [he])
  filter_upwards [hn] with x hx
  simp only [numerator,div_eq_mul_inv,mul_inv_rev,exp_add,exp_neg]
  field_simp
  ring

theorem boundaryCoeff_physical (η g h : ℂ) :
    boundaryCoeff (-2*g/sinh η) (-2*h/sinh η) =
      1/4 * (1-2*g/sinh η) * (1-2*h/sinh η) ∧
    boundaryCoeff (-(-2*g/sinh η)) (-(-2*h/sinh η)) =
      1/4 * (1+2*g/sinh η) * (1+2*h/sinh η) := by
  unfold boundaryCoeff
  constructor <;> ring

#print axioms periodic_leading
#print axioms open_leading
#print axioms boundaryCoeff_physical

end XXZ.Annals55.RegularLimit

