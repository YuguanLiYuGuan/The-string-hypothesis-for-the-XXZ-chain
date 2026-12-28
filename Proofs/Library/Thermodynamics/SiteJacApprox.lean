import XXZ.PhaseFourSiteJacDiagonal

/-! Replacing distinct strings by their ideal positions. Only
different strings are compared. Every shifted denominator is
bounded away from zero before and after the replacement. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step70.Volume.Window
open Step68.Shift
variable {n q b p a : ℕ} {w : Window n q b p a} {l B K δ : ℝ}
  {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ}

def displacementCost (K : ℝ) := 8*K^4+4*K^2

theorem exp_move {x y : ℂ} (h : ‖x-y‖ ≤ 1) :
    ‖exp x-exp y‖ ≤ ‖exp x‖*(2*‖x-y‖) := by
  have h₁ : ‖y-x‖ ≤ 1 := by rwa [norm_sub_rev]
  rw [show exp x-exp y= -(exp x*(exp (y-x)-1)) by
    rw [mul_sub,←exp_add];simp,norm_neg,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [norm_sub_rev y x] using norm_exp_sub_one_le h₁

theorem position_move {x y : ℂ} (hx : 0 ≤ x.re) (hu : x.re ≤ B)
    (hK : 1+2*Real.exp (2*B) ≤ K) (he : 2*δ ≤ 1) (hh : ‖x-y‖ ≤ δ) :
    ‖base x-base y‖ ≤ 2*K*δ ∧ ‖sinh (2*x)/2-sinh (2*y)/2‖ ≤ 2*K*δ := by
  have h₁ : ‖2*x-2*y‖ ≤ 2*δ := by
    rw [←mul_sub,norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have h₂ : ‖-(2*x)- -(2*y)‖ ≤ 2*δ := by rwa [neg_sub_neg,norm_sub_rev]
  have e₁ : ‖exp (2*x)‖ ≤ K := by
    rw [norm_exp,show (2*x).re=2*x.re by simp]
    linarith only [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu
      (show (0:ℝ) ≤ 2 by norm_num)),hK,Real.exp_pos (2*B)]
  have e₂ : ‖exp (-(2*x))‖ ≤ K := by
    rw [norm_exp,neg_re,show (2*x).re=2*x.re by simp]
    have hm := Real.exp_le_one_iff.mpr (show -(2*x.re) ≤ 0 by linarith)
    linarith only [hm,hK,Real.exp_pos (2*B)]
  have hp : ‖exp (2*x)-exp (2*y)‖ ≤ K*(2*(2*δ)) :=
    (exp_move (h₁.trans he)).trans (mul_le_mul e₁
      (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (by positivity) ((norm_nonneg _).trans e₁))
  have hm : ‖exp (-(2*x))-exp (-(2*y))‖ ≤ K*(2*(2*δ)) :=
    (exp_move (h₂.trans he)).trans (mul_le_mul e₂
      (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (by positivity) ((norm_nonneg _).trans e₂))
  have hb (u : ℂ) : base u = (exp (2*u)+exp (-(2*u))-2)/4 := by
    rw [base,←two_cosh,cosh_two_mul]
    linear_combination (-1/2)*cosh_sq_sub_sinh_sq u
  constructor
  · rw [hb,hb]
    rw [show (exp (2*x)+exp (-(2*x))-2)/4-(exp (2*y)+exp (-(2*y))-2)/4 =
      (exp (2*x)-exp (2*y)+(exp (-(2*x))-exp (-(2*y))))/4 by ring,
      norm_div,Complex.norm_ofNat]
    exact ((div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hp hm))
      (by norm_num : (0:ℝ) ≤ 4))).trans_eq (by ring)
  rw [show sinh (2*x)/2-sinh (2*y)/2 =
    (exp (2*x)-exp (2*y)-(exp (-(2*x))-exp (-(2*y))))/4 by
    unfold sinh;ring,norm_div,Complex.norm_ofNat]
  exact ((div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hp hm))
    (by norm_num : (0:ℝ) ≤ 4))).trans_eq (by ring)

theorem ratio_move {x y u v : ℂ} (hK : 1 ≤ K) (he : 8*K^2*δ ≤ 1)
    (hx : K⁻¹ ≤ ‖x‖) (hy : ‖x-y‖ ≤ 4*K*δ)
    (hu : ‖u‖ ≤ K) (hv : ‖u-v‖ ≤ 2*K*δ) :
    y≠0 ∧ ‖v/y-u/x‖ ≤ displacementCost K*δ := by
  have hk := zero_lt_one.trans_le hK
  have hx' := (inv_pos.mpr hk).trans_le hx
  have hh : 4*K*δ ≤ K⁻¹/2 := by
    rw [le_div_iff₀ (by norm_num),←one_div,le_div_iff₀ hk]
    linarith only [he]
  have hy' : (2*K)⁻¹ ≤ ‖y‖ := by
    rw [mul_comm,mul_inv,←div_eq_mul_inv]
    linarith only [hh,hx,hy,norm_sub_norm_le x y]
  have hxn := norm_pos_iff.mp hx'
  have hyn := norm_pos_iff.mp ((inv_pos.mpr (by positivity : 0 < 2*K)).trans_le hy')
  have hxi : ‖x⁻¹‖ ≤ K := by rw [norm_inv];simpa using inv_anti₀ (inv_pos.mpr hk) hx
  have hyi : ‖y⁻¹‖ ≤ 2*K := by
    rw [norm_inv];simpa using inv_anti₀ (inv_pos.mpr (by positivity)) hy'
  have h₀ : 0 ≤ 4*K*δ := (norm_nonneg _).trans hy
  have h₁ : 0 ≤ 2*K*δ := (norm_nonneg _).trans hv
  refine ⟨hyn,?_⟩
  rw [show v/y-u/x=(v-u)*y⁻¹+u*(x-y)*(x⁻¹*y⁻¹) by field_simp;ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_sub_rev v u]
  refine (add_le_add (mul_le_mul hv hyi (norm_nonneg _) h₁)
    (mul_le_mul (mul_le_mul hu hy (norm_nonneg _) hk.le)
      (mul_le_mul hxi hyi (norm_nonneg _) hk.le) (by positivity) (by positivity))).trans_eq ?_
  unfold displacementCost
  ring

end XXZ.Step70.Volume.Window
end

/-! The exponent costs of the ideal displacement are explicit.
Neither d_i different from d_j nor the centres different from each
other is required. Shifted separations are imposed on actual roots. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step70.Volume.Window.Arrangement
open Step68.Shift
variable {n q b p a : ℕ} {w : Window n q b p a} {l B K δ : ℝ}
  {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ}
  {A : w.Arrangement d} {t φ : I → ℂ}

def Close (A : w.Arrangement d) (t φ : I → ℂ) (δ : ℝ) :=
  ∀ i x, ‖w.v (A.member ⟨i,x⟩)-ideal w.η (t i) (φ i) (d i) x‖ ≤ δ

namespace Close
variable (c : A.Close t φ δ)
include c

omit [Fintype I] [DecidableEq I] in
theorem weaken {D : ℝ} (h : δ ≤ D) : A.Close t φ D := fun i x => (c i x).trans h

omit [Fintype I] [DecidableEq I] in
theorem gap (g : Edge d) : ‖w.γ (A.edge g)‖ ≤ 4*δ := by
  have hs := ideal_succ w.η (t g.val.1) (φ g.val.1) (prev g).2 g.val.2
    (by change g.val.2.val-1+1=g.val.2.val;have := g.property;omega)
  let u := ideal w.η (t g.val.1) (φ g.val.1) (d g.val.1) (prev g).2
  let v := ideal w.η (t g.val.1) (φ g.val.1) (d g.val.1) g.val.2
  change u+w.η=v at hs
  have h₁ : ‖w.v (A.member (prev g))-u‖ ≤ δ := c _ _
  have h₂ : ‖w.v (A.member g.val)-v‖ ≤ δ := c _ _
  rw [A.gap,norm_mul,Complex.norm_ofNat,show w.v (A.member (prev g))+w.η-w.v (A.member g.val) =
      (w.v (A.member (prev g))-u)-(w.v (A.member g.val)-v) by rw [←hs];ring]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

variable (r : w.Strip l B K) (s : A.Shifted K) (he : 2*δ ≤ 1) (hK : 8*K^2*δ ≤ 1)
include r s he hK

omit [Fintype I] [DecidableEq I] in
theorem part {i j : I} (hij : i≠j) (x : Fin (d i)) (y : Fin (d j)) (e : Bool) :
    let u := ideal w.η (t i) (φ i) (d i) x
    let v := ideal w.η (t j) (φ j) (d j) y
    let k := A.member ⟨i,x⟩
    let m := A.member ⟨j,y⟩
    z w.η u e-base v≠0 ∧
      ‖(sinh (2*v)/2)/(z w.η u e-base v)-w.speed m/(z w.η (w.v k) e-w.root m)‖ ≤
        displacementCost K*δ := by
  intro u v k m
  have hs := s.selected ⟨i,x⟩ e ⟨j,y⟩
    (fun h => hij (congrArg Sigma.fst h)) (fun h => hij h.1)
  have hz : ‖z w.η (w.v k) e-z w.η u e‖ ≤ 2*K*δ := by
    have hh := position_move (x:=w.fullArg k e) (y:=u+if e then w.η else -w.η)
      (by rw [r.full_real];exact r.low.le.trans (r.lower k))
      (by rw [r.full_real];exact r.upper k) r.size he
      (by rw [fullArg,add_sub_add_right_eq_sub];exact c i x)
    exact hh.1
  obtain ⟨hv,hm⟩ := position_move (x:=w.v m) (y:=v) (r.low.le.trans (r.lower m))
    (r.upper m) r.size he (c j y)
  refine ratio_move r.one hK hs ?_ (r.speed_bound m).1 hm
  change ‖(z w.η (w.v k) e-base (w.v m))-(z w.η u e-base v)‖ ≤ _
  rw [sub_sub_sub_comm]
  exact ((norm_sub_le _ _).trans (add_le_add hz hv)).trans_eq (by ring)

set_option maxHeartbeats 650000 in
omit [Fintype I] [DecidableEq I] in
theorem double_other (hd : 0 ≤ δ) {i j : I} (hij : i≠j) :
    ‖double w.η (t i) (t j) (φ i) (φ j) (d i) (d j)-A.interaction i j‖ ≤
      d i*(d j*(2*(displacementCost K*δ))) := by
  have hk := zero_le_one.trans r.one
  have hp : 0 ≤ displacementCost K*δ := by unfold displacementCost;positivity
  rw [double,interaction,←sum_sub_distrib]
  refine sum_price (by positivity) fun x _ => ?_
  rw [←sum_sub_distrib]
  refine sum_price (by positivity) fun y _ => ?_
  rw [sub_sub_sub_comm,two_mul (displacementCost K*δ)]
  exact (norm_sub_le _ _).trans (add_le_add (c.part r s he hK hij x y true).2
    (c.part r s he hK hij x y false).2)

end Close
end XXZ.Step70.Volume.Window.Arrangement
end

