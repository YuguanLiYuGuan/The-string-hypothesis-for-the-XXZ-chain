import XXZ.PhaseFourSiteJacAction
import XXZ.PhaseFourDetGramSeparation
import XXZ.PhaseFourSiteJacLayout

/-! Step 70, determinant §4.1. Specialize the coefficient map to
the original XXZ equations. The input constraints use the selected
and omitted root lists only at the base point. -/
noncomputable section
open Complex Polynomial Matrix
namespace XXZ.Step70.Volume.Window
open Step37 Step37.FcWronskian Step60.Fusion Step61.Chart Step65.Det Step68.Shift
open Step65.Orbits.Rational (base_coeff)
variable {n q b p a : ℕ} {w : Window n q b p a} {x : Step37.FcWronskian.Index n → ℂ} {η : ℂ}

theorem site_output (z : ℂ) (x : Step37.FcWronskian.Index n → ℂ) :
    basePoly n (mapCoeff n z x) = site n z x-X^(2*n) := by
  ext j
  rw [base_coeff,coeff_sub,coeff_X_pow]
  obtain ⟨hm,hd⟩ := site_leading n z x
  rw [←two_mul] at hd
  rcases lt_trichotomy j (2*n) with h|h|h
  · rw [dite_eq_left h,ite_eq_right h.ne,sub_zero,mapCoeff]
    let k : Fin (n+n) := ⟨j,by omega⟩
    change (site n z x).coeff (finSumFinEquiv (finSumFinEquiv.symm k)).val = _
    rw [Equiv.apply_symm_apply]
  · subst j
    rw [dite_eq_right (lt_irrefl _),ite_eq_left rfl,←hd,hm.coeff_natDegree,sub_self]
  rw [dite_eq_right h.not_gt,ite_eq_right h.ne',coeff_eq_zero_of_natDegree_lt (hd.trans_lt h),
    sub_zero]

theorem site_W (hs : sinh η ≠ 0) (x : Step37.FcWronskian.Index n → ℂ) :
    site n (cosh η) x = 1*Step61.Limit.prodForm (cosh η) (Q n x).natDegree (Q n x)
      + W η (Step37.FcWronskian.T n x) (Q n x) := by
  apply positive_ext
  intro u hu
  have h := shifted_ne hs hu
  rw [site_eval (argSum_eval u η) (argProd_eval u η) (sub_ne_zero.mp h),
    one_mul,eval_add,Step61.Limit.prod_eval (argSum_eval u η) (argProd_eval u η) _ rfl]
  congr 1
  apply mul_left_cancel₀ h
  rw [W_eval,mul_left_comm,mul_div_cancel₀ _ h]

theorem site_evaluation (w : Window n q b p a) (hs : sinh w.η ≠ 0) :
    w.Evaluation (X^(2*n)) (mapCoeff n (cosh w.η)) := by
  intro x v hQ i e
  rw [site_output,eval_sub,selected_eval hs v w.Q₀ 1 hQ (site_W hs x) i e]
  rfl

theorem mapCoeff_zero {z : ℂ} (hx : site n z x=X^(2*n)) : mapCoeff n z x=0 := by
  funext i
  have h : (finSumFinEquiv i).val<2*n := (finSumFinEquiv i).isLt.trans_eq (two_mul n).symm
  rw [mapCoeff,hx,coeff_X_pow,ite_eq_right h.ne]
  rfl

theorem jacAt_site (z : ℂ) (x : Step37.FcWronskian.Index n → ℂ) :
    jacAt (mapCoeff n z) x = J z x := by
  unfold jacAt Step65.Det.J
  congr 1
  exact Matrix.ext_iff_mulVec.mpr (fun v => by
    rw [LinearMap.toMatrix'_mulVec]
    exact fderiv_mapCoeff z x v)

theorem cvals_nonzero (hc : center w.η w.v ≠ 0) (i : Fin q) (e : Bool) :
    ((X:ℂ[X])^(2*n)).eval (y w.η (w.v i) e) ≠ 0 := by
  have hh := w.cvals_ne hc (w.enum.symm (i,e))
  simpa only [cvals,yvals,Function.comp_apply,Equiv.apply_symm_apply,values] using hh

theorem site_action (hs : sinh w.η ≠ 0) (hr : Function.Injective w.root)
    (hc : center w.η w.v ≠ 0)
    (hQ : Q n x=w.Q₀*block w.v) (hT : Step37.FcWronskian.T n x=w.T)
    (hx : site n (cosh w.η) x=X^(2*n)) (c : Fin (2*q) → ℂ) :
    (w.targetMatrix*J (cosh w.η) x*w.sourceMatrix) *ᵥ c =
      mix w.pairs w.γ *ᵥ w.pulled (X^(2*n)) c := by
  rw [←jacAt_site]
  exact general_action (w.site_evaluation hs) hQ hT (mapCoeff_zero hx)
    (differentiable_mapCoeff n _ x) hr (cvals_nonzero hc) c

theorem jacobian_action {l M K : ℝ} (h : w.Regular l M K)
    (hQ : Q n x=w.Q₀*block w.v) (hT : Step37.FcWronskian.T n x=w.T)
    (hx : site n (cosh w.η) x=X^(2*n)) (c : Fin (2*q) → ℂ) :
    (w.targetMatrix*J (cosh w.η) x*w.sourceMatrix) *ᵥ c =
      mix w.pairs w.γ *ᵥ w.pulled (X^(2*n)) c :=
  site_action h.angle_ne h.injective h.center_ne hQ hT hx c

end XXZ.Step70.Volume.Window
end

/-! Logarithmic derivatives of the two shifted products. The last
sum includes every omitted root with its multiplicity. No difference
between two omitted roots is ever used as a denominator. -/
noncomputable section
open Polynomial Complex Finset
namespace XXZ.Step70.Volume.Window
open Step68.Shift
variable {n q b p a : ℕ} {w : Window n q b p a}

theorem travel_y (w : Window n q b p a) (α : Fin q → ℂ) (i : Fin q) (e : Bool) :
    HasDerivAt (fun s => y w.η (w.travel α s i) e) (w.ySpeed i e*α i) 0 := by
  simp only [travel,y,add_right_comm (w.v i) (_ * (α i / 2))]
  exact speed_deriv (w.leftArg i e) (α i)

theorem travel_z (w : Window n q b p a) (α : Fin q → ℂ) (i : Fin q) (e : Bool) :
    HasDerivAt (fun s => z w.η (w.travel α s i) e) (w.zSpeed i e*α i) 0 := by
  simp only [travel,z,add_right_comm (w.v i) (_ * (α i / 2))]
  exact speed_deriv (w.fullArg i e) (α i)

theorem divisor_product (w : Window n q b p a) (α : Fin q → ℂ) (i : Fin q) (e : Bool) (s : ℂ) :
    w.divisor α i e s =
      (1+y w.η (w.travel α s i) e)*
        ((∏ j, (z w.η (w.travel α s i) e-w.r j))*
          ∏ j ∈ univ.erase i, (z w.η (w.travel α s i) e-base (w.travel α s j))) := by
  simp only [divisor,Step68.Shift.U,omitted,Q₀,monicProduct,eval_mul,eval_prod,eval_sub,eval_X,eval_C]

theorem factors_ne {i : Fin q} {e : Bool} (hu : Step68.Shift.U w.η w.v w.Q₀ i e≠0) :
    1+y w.η (w.v i) e ≠ 0 ∧
      (∀ j, z w.η (w.v i) e-w.r j ≠ 0) ∧
      ∀ j, j ≠ i → z w.η (w.v i) e-w.root j ≠ 0 := by
  simpa only [Step68.Shift.U,omitted,Q₀,monicProduct,root,Function.comp_apply,eval_mul,eval_prod,eval_sub,
    eval_X,eval_C,mul_ne_zero_iff,prod_ne_zero_iff,mem_univ,forall_true_left,mem_erase,
    and_true] using hu

theorem prod_rule {ι : Type} [DecidableEq ι] {S : Finset ι}
    {f : ι → ℂ → ℂ} {d : ι → ℂ} (hf : ∀ j ∈ S, HasDerivAt (f j) (d j) 0)
    (hn : ∀ j ∈ S, f j 0 ≠ 0) :
    logDeriv (fun s => ∏ j ∈ S, f j s) 0 = ∑ j ∈ S, d j/f j 0 := by
  rw [logDeriv_fun_prod hn (fun j hj => (hf j hj).differentiableAt)]
  exact sum_congr rfl fun j hj => by rw [logDeriv_apply,(hf j hj).deriv]

set_option maxHeartbeats 550000 in
theorem divisor_rule (α : Fin q → ℂ) {i : Fin q} {e : Bool}
    (hu : Step68.Shift.U w.η w.v w.Q₀ i e≠0) :
    logDeriv (w.divisor α i e) 0 = w.ySpeed i e*α i/(1+y w.η (w.v i) e) +
      ((∑ j, w.zSpeed i e*α i/(z w.η (w.v i) e-w.r j)) +
        ∑ j ∈ univ.erase i, w.pairLog α i e j) := by
  obtain ⟨hb,hf,hg⟩ := factors_ne hu
  let B := fun s => 1+y w.η (w.travel α s i) e
  let F := fun j s => z w.η (w.travel α s i) e-w.r j
  let G := fun j s => z w.η (w.travel α s i) e-base (w.travel α s j)
  let S := univ.erase i
  let f := fun s => ∏ j, F j s
  let g := fun s => ∏ j ∈ S, G j s
  have hB : B 0 ≠ 0 := by simpa only [B,travel_zero] using hb
  have hF : ∀ j ∈ univ, F j 0 ≠ 0 := by simpa only [F,travel_zero,mem_univ,forall_true_left] using hf
  have hG : ∀ j ∈ S, G j 0 ≠ 0 := by simpa only [G,S,travel_zero,mem_erase,mem_univ,and_true,
    root,Function.comp_apply] using hg
  have hf₀ : f 0 ≠ 0 := prod_ne_zero_iff.mpr hF
  have hg₀ : g 0 ≠ 0 := prod_ne_zero_iff.mpr hG
  have dB : HasDerivAt B (w.ySpeed i e*α i) 0 := (w.travel_y α i e).const_add 1
  have dF (j : Fin b) (_ : j ∈ univ) : HasDerivAt (F j) (w.zSpeed i e*α i) 0 :=
    (w.travel_z α i e).sub_const _
  have dG (j : Fin q) (_ : j ∈ S) : HasDerivAt (G j) (w.zSpeed i e*α i-w.speed j*α j) 0 :=
    (w.travel_z α i e).sub (speed_deriv (w.v j) (α j))
  have df : DifferentiableAt ℂ f 0 :=
    (HasDerivAt.fun_finsetProd (f:=F) (f':=fun _ => w.zSpeed i e*α i) dF).differentiableAt
  have dg : DifferentiableAt ℂ g 0 :=
    (HasDerivAt.fun_finsetProd (f:=G) (f':=fun j => w.zSpeed i e*α i-w.speed j*α j) dG).differentiableAt
  have he : w.divisor α i e=B*(f*g) := funext (w.divisor_product α i e)
  have hfg : (f*g) 0 ≠ 0 := mul_ne_zero hf₀ hg₀
  rw [he,logDeriv_mul (f:=B) (g:=f*g) 0 hB hfg dB.differentiableAt (df.mul dg),
    logDeriv_mul (f:=f) (g:=g) 0 hf₀ hg₀ df dg,logDeriv_apply B,dB.deriv]
  unfold f g
  rw [prod_rule (d:=fun _ => w.zSpeed i e*α i) dF hF,
    prod_rule (d:=fun j => w.zSpeed i e*α i-w.speed j*α j) dG hG]
  simp only [B,F,G,S,travel_zero,pairLog,root,Function.comp_apply]

theorem row_formula {N : ℕ} (α : Fin q → ℂ) {i : Fin q} {e : Bool}
    (hc : ((X:ℂ[X])^(2*N)).eval (y w.η (w.v i) e) ≠ 0)
    (hu : Step68.Shift.U w.η w.v w.Q₀ i e≠0) :
    w.logRatio (X^(2*N)) α i e = w.rowLog N α i e := by
  have h₀ : w.numerator (X^(2*N)) α i e 0≠0 := by simpa only [numerator,travel_zero] using hc
  have h₁ : w.divisor α i e 0≠0 := by simpa only [divisor,travel_zero] using hu
  rw [logRatio,logDeriv_fun_div _ h₀ h₁ (w.numerator_at _ _ _ _).differentiableAt
    (w.divisor_at _ _ _).differentiableAt,divisor_rule _ hu]
  unfold numerator
  simp only [eval_pow,eval_X]
  rw [logDeriv_fun_pow (w.travel_y α i e).differentiableAt,logDeriv_apply,(w.travel_y α i e).deriv]
  simp only [travel_zero,Nat.cast_mul,Nat.cast_ofNat,rowLog,fixedLog]
  ring

end XXZ.Step70.Volume.Window
end

