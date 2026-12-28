import XXZ.PhaseFourDetFixedValues

/-! Step68_jacobian (3). Parameterize each root direction by a
straight line in v with d(sinh² v)/dt=1 at zero. This computes the
derivatives in the r coordinates without any choice of logarithm. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step68.Shift
open Step61.Chart Step61.Auxiliary Step65.Orbits.Nodes Step65.Orbits.Rational
  Step70.Volume
variable {q : ℕ}

def move (v : Fin q → ℂ) (j : Fin q) (t : ℂ) : Fin q → ℂ :=
  Function.update v j (v j+t*(sinh (2*v j))⁻¹)

@[simp] theorem move_zero (v : Fin q → ℂ) (j : Fin q) : move v j 0=v := by simp [move]

theorem move_at (v : Fin q → ℂ) (j i : Fin q) :
    AnalyticAt ℂ (fun t => move v j t i) 0 := by
  by_cases hi : i=j
  · subst i
    simp only [move,Function.update_self]
    fun_prop
  simp only [move,Function.update_of_ne hi]
  exact analyticAt_const

theorem move_slope (v : Fin q → ℂ) (j : Fin q) (hj : sinh (2*v j) ≠ 0) :
    HasDerivAt (fun t => base (move v j t j)) 1 0 := by
  have hh : HasDerivAt base (sinh (2*v j)) (v j) := by
    rw [sinh_two_mul]
    simpa using! (hasDerivAt_sinh (v j)).pow 2
  have he := hh.comp_of_eq (0:ℂ)
    (((hasDerivAt_id' (0:ℂ)).mul_const (sinh (2*v j))⁻¹).const_add (v j)) (by simp)
  simpa [move,Function.comp_def,mul_inv_cancel₀ hj] using he

theorem omitted_move (v : Fin q → ℂ) (j : Fin q) (t : ℂ) :
    omitted (move v j t) j=omitted v j := by
  refine Finset.prod_congr rfl fun k hk => ?_
  simp [move,(Finset.mem_erase.mp hk).1]

def direction (v : Fin q → ℂ) (j : Fin q) : Values q 0 :=
  Sum.elim (fun i => differential (base ∘ v) 1 i j) 0

theorem coord_move (v h : Fin q → ℂ) (j : Fin q) (hj : sinh (2*v j) ≠ 0) :
    HasDerivAt (fun t => coords (move v j t) h) (direction v j) 0 := by
  apply hasDerivAt_pi.mpr
  rintro (i|i)
  · change HasDerivAt (fun t => (block (move v j t)).coeff i.val)
      ((columnPoly (base ∘ v) 1 j).coeff i.val) 0
    have hh := (((move_slope v j hj).mul_const ((omitted v j).coeff i.val)).const_sub
      ((X*omitted v j).coeff i.val))
    simp only [split_block _ j,omitted_move,sub_mul,coeff_sub,coeff_C_mul,columnPoly,
      Pi.one_apply,neg_one_mul]
    simpa only [one_mul] using! hh
  exact hasDerivAt_const _ _

theorem eval_move {E : ℂ → Values q 0} {D : Values q 0} {u : ℂ → ℂ}
    (he : HasDerivAt E D 0) (hz : E 0=0) (hu : AnalyticAt ℂ u 0) :
    HasDerivAt (fun t => (basePoly q (E t)).eval (u t))
      ((basePoly q D).eval (u 0)) 0 := by
  have hh (x : Values q 0) (r : ℂ) : (basePoly q x).eval r=
      ∑ i : Fin (2*q), x ((baseIndex q).symm i) * r^i.val := by
    symm
    exact eval_vector (base_degree _) _ (fun i => by simp [base_coeff]) _
  simp only [hh]
  apply HasDerivAt.fun_sum
  intro i _
  have hd := (hasDerivAt_pi.mp he ((baseIndex q).symm i)).mul
    ((hu.pow i.val).differentiableAt.hasDerivAt)
  simpa only [hz,Pi.zero_apply,zero_mul,add_zero,Pi.pow_apply] using! hd

def dE (a : Shape) (Γ : ℂ[X]) (v h : Fin a.M → ℂ) :=
  fderiv ℂ (a.EAt Γ) (coords v h)

def row (η : ℂ) (Γ : ℂ[X]) (v : Fin q → ℂ) (i : Fin q) (e : Bool) (x : Values q 0) :=
  (basePoly q x).eval (y η (v i) e) / (-Γ.eval (y η (v i) e))

def error (a : Shape) (Γ : ℂ[X]) (v h : Fin a.M → ℂ) (i : Fin a.M) (e : Bool) :=
  row a.η Γ v i e (a.EAt Γ (coords v h))

theorem error_eq (a : Shape) (Γ : ℂ[X]) (v h : Fin a.M → ℂ) (i : Fin a.M) (e : Bool)
    (hc : Γ.eval (y a.η (v i) e) ≠ 0) :
    error a Γ v h i e=1+(lower h).eval (base (v i))*U a.η v 1 i e /
      Γ.eval (y a.η (v i) e) := by
  rw [error,row,coord_eval]
  field_simp
  ring

end XXZ.Step68.Shift

end

/-! Differentiate the normalized rows. The common h(rᵢ) cancels in the
ratio (1−error⁻)/(1−error⁺), including when its value varies with rᵢ. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step68.Shift
open Step61.Chart Step61.Auxiliary Step65.Orbits.Nodes Step65.Orbits.Rational
variable {a : Shape} {v h : Fin a.M → ℂ} {Γ : ℂ[X]}

theorem error_zero (hE : a.EAt Γ (coords v h)=0) (i : Fin a.M) (e : Bool) :
    error a Γ v h i e=0 := by simp [error,row,hE]

theorem error_ratio (a : Shape) (Γ : ℂ[X]) (v h : Fin a.M → ℂ) (i : Fin a.M)
    (hc : ∀ e, Γ.eval (y a.η (v i) e) ≠ 0)
    (hp : 1-error a Γ v h i true ≠ 0) :
    B a.η Γ v i true/B a.η Γ v i false =
      (1-error a Γ v h i false)/(1-error a Γ v h i true) := by
  have hl : (lower h).eval (base (v i)) ≠ 0 ∧ U a.η v 1 i true ≠ 0 := by
    rw [error_eq _ _ _ _ _ _ (hc true),sub_add_cancel_left] at hp
    exact mul_ne_zero_iff.mp (left_ne_zero_of_mul
      (show (lower h).eval (base (v i))*U a.η v 1 i true * (Γ.eval (y a.η (v i) true))⁻¹ ≠ 0
        from by rw [←div_eq_mul_inv];exact neg_ne_zero.mp hp))
  rw [error_eq _ _ _ _ _ _ (hc true),error_eq _ _ _ _ _ _ (hc false),
    sub_add_cancel_left,sub_add_cancel_left,neg_div_neg_eq,B,B]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  have := hl.1
  field_simp

theorem y_move (a : Shape) (v : Fin a.M → ℂ) (j i : Fin a.M) (e : Bool) :
    AnalyticAt ℂ (fun t => y a.η (move v j t i) e) 0 := by
  have hx := move_at v j i
  unfold y base
  fun_prop

theorem error_move (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0)
    (i j : Fin a.M) (e : Bool) :
    HasDerivAt (fun t => error a Γ (move v j t) h i e)
      (row a.η Γ v i e (dE a Γ v h (direction v j))) 0 := by
  let u := fun t => y a.η (move v j t i) e
  let x := fun t => a.EAt Γ (coords (move v j t) h)
  have he : x 0=0 := by simp [x,hE]
  have hd : HasDerivAt x (dE a Γ v h (direction v j)) 0 :=
    (a.analytic_EAt Γ (coords v h)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (coord_move v h j (regular_speed hr j)) (by simp)
  have hu : AnalyticAt ℂ u 0 := y_move _ _ _ _ _
  have hc : AnalyticAt ℂ (fun t => -Γ.eval (u t)) 0 := (hu.aeval_polynomial Γ).neg
  have hn : -Γ.eval (u 0) ≠ 0 := by simpa [u] using hr.values i e
  have hy := (eval_move hd he hu).div hc.differentiableAt.hasDerivAt hn
  simp only [he,map_zero,eval_zero,zero_mul,sub_zero,pow_two,mul_div_mul_right _ _ hn] at hy
  simpa only [u,x,move_zero,error,row] using! hy

def G {q : ℕ} (η : ℂ) (Γ : ℂ[X]) (v : Fin q → ℂ) :=
  Matrix.of fun i j => deriv (fun t => B η Γ (move v j t) i true/B η Γ (move v j t) i false) 0 /
    (B η Γ v i true/B η Γ v i false)

set_option maxHeartbeats 500000 in
theorem G_eq (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0) (i j : Fin a.M) :
    G a.η Γ v i j =
      row a.η Γ v i true (dE a Γ v h (direction v j)) -
        row a.η Γ v i false (dE a Γ v h (direction v j)) := by
  have hd (e) := (error_move hr hE i j e).const_sub 1
  have hh : 1-error a Γ (move v j 0) h i true ≠ 0 := by simp [error_zero hE]
  have he := (hd false).div (hd true) hh
  have hc (e) : ∀ᶠ t in 𝓝 (0:ℂ), Γ.eval (y a.η (move v j t i) e) ≠ 0 := by
    have hp : AnalyticAt ℂ (fun t => Γ.eval (y a.η (move v j t i) e)) 0 :=
      (y_move _ _ _ _ _).aeval_polynomial Γ
    exact hp.continuousAt.tendsto.eventually_ne (by simpa using hr.values i e)
  have ht : (fun t => B a.η Γ (move v j t) i true/B a.η Γ (move v j t) i false)
      =ᶠ[𝓝 0] (fun t => (1-error a Γ (move v j t) h i false)/
        (1-error a Γ (move v j t) h i true)) := by
    filter_upwards [hc true,hc false,(hd true).continuousAt.tendsto.eventually_ne hh]
      with t hp hm hn
    exact error_ratio a Γ (move v j t) h i (fun e => Bool.rec hm hp e) hn
  rw [G,Matrix.of_apply,(he.congr_of_eventuallyEq ht).deriv,
    B_equal hr hE,B_equal hr hE,div_self (neg_ne_zero.mpr (regular_h hr hE i))]
  simp [error_zero hE]
  ring

end XXZ.Step68.Shift
