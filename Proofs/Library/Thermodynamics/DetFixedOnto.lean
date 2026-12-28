import XXZ.PhaseFourDetFixedResidual

/-! The exact chart-to-remainder identity. The correction term in
Step61.Chart.corr is divisible by R, so it drops out before any
estimation is required. -/
noncomputable section
open Polynomial Finset Complex
namespace XXZ.Step65.Orbits.Rational
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Orbit Step61.Auxiliary Nodes
variable {n m k d : ℕ}

theorem leading_eq (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (w : Normal n m k 0) (x : Param n m k 0) :
    leading m d (Step61.Auxiliary.scalar x.2.1) (Step61.Chart.monic x.1)
      (first x.2.1) (companion d x) (w x.2.2) =
      basePoly n (atChart w d (angle d m,x)) + X^(2*n) := by
  obtain ⟨U,hu,he⟩ := correction hm hd
  let y := siteMap n m k d (encodeInput w d U x)
  let z := atChart w d (angle d m,x)
  have hh : Step61.Limit.monicValue 0 (2*n) y =
      Step61.Limit.monicValue 0 (2*n) (baseCoeffs z) := by
    have hf (t : Step61.Limit.Point n) := Step61.Limit.monic_deg 0 (2*n) t
    have ht (t : Step61.Limit.Point n) : (Step61.Limit.monicValue 0 (2*n) t).coeff (2*n)=1 := by
      simp [Step61.Limit.monic_coeff,Step61.Limit.monicVar]
    apply Step61.Chart.recover (hf _).2.le (hf _).2.le ((ht _).trans (ht _).symm)
    change target y=target (baseCoeffs z)
    rw [←basePoly_eval]
    change target y=baseEquiv n ((baseEquiv n).symm (output w d (angle d m,x)-baseOffset n)) +
      baseOffset n
    rw [LinearEquiv.apply_symm_apply,sub_add_cancel,output_site hm hd hk (Nat.zero_le k) hu he]
  obtain ⟨ha,hb,hc⟩ := encoded (by omega) hk (Nat.zero_le _) hu w d x
  change _=Step61.Limit.monicValue 0 (2*n) (baseCoeffs z)-X^(2*n)+X^(2*n)
  rw [sub_add_cancel,←hh]
  unfold y
  rw [←eqn_site hm hd hk,site_eq_W hm hd,ha,hb,hc,
    reduced_leading hm hd (Nat.zero_le k) he]

theorem residual_eq (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (w : Normal n m k 0) (x : Param n m k 0) :
    E n (n-k*m) (angle d m) (select w d x) =
    trim (n-k*m) (basePoly n (atChart w d (angle d m,x)) %ₘ
      normPoly (angle d m) (Step61.Chart.monic x.1)) := by
  let R := Step61.Chart.monic x.1
  let H := vector w d x
  let η := angle d m
  have hr : R.IsMonicOfDegree (n-k*m) := ⟨(monic_degree _).2,(monic_degree _).1⟩
  have hs : sinh η ≠ 0 := xi_sinh hm hd
  have hh : (H %ₘ R).degree < ↑(n-k*m) := by
    have h := degree_modByMonic_lt H hr.2
    rwa [degree_eq_natDegree hr.2.ne_zero,hr.1] at h
  change trim (n-k*m) ((W η (lower (Step61.Chart.take (n-k*m) (H %ₘ R))) R-X^(2*n)) %ₘ
    normPoly η R) = _
  rw [lower_take hh]
  apply congrArg (trim (n-k*m))
  apply modByMonic_eq_of_dvd_sub (norm_monic η hr).2
  have hl := leading_eq hm hd hk w x
  rw [leading,linear_term (by omega) hs] at hl
  let T := companion d x
  let B := first x.2.1
  let D := C (Step61.Auxiliary.scalar x.2.1) * (B.comp (orbitEll m d))^2 +
    (1+X)*orbitB m*(wronskian B T).comp (orbitEll m d)
  change normPoly η R * D + W η H R = basePoly n (atChart w d (η,x))+X^(2*n) at hl
  rw [w_mod hs] at hl
  refine ⟨-(D+W η (H /ₘ R) 1),?_⟩
  change W η (H %ₘ R) R-X^(2*n)-basePoly n (atChart w d (η,x))=_
  linear_combination hl

end XXZ.Step65.Orbits.Rational

end

/-! Step68_jacobian §2. Any site direction of degree below 2 deg R
lifts to a direction of the full chart. At its zero the derivative
of the moving reduction map introduces no term. -/
noncomputable section
open Polynomial Complex Metric
namespace XXZ.Step65.Orbits.Nodes.Frame
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Site Step61.Orbit
  Step61.Auxiliary Step65.Orbits.Rational Step65.Det.Isotropic.Shift
variable (f : Frame)

def M₀ := f.n-f.k*f.m
def chosen := select f.w f.d f.u
def residual := E f.n f.M₀ f.α
def dResidual := fderiv ℂ f.residual f.chosen
def dSelect := fderiv ℂ (select f.w f.d) f.u

theorem zero : f.residual f.chosen=0 := by
  change E f.n (f.n-f.k*f.m) (angle f.d f.m) (select f.w f.d (f.a (angle f.d f.m)))=0
  rw [residual_eq f.hm f.hd f.base.bound,(chart_zero f.lift).self_of_nhds,
    map_zero,zero_modByMonic]
  funext i
  exact coeff_zero _

set_option maxHeartbeats 600000 in
theorem residual_derivative (v : Param f.n f.m f.k 0) :
    f.dResidual (f.dSelect v) =
    trim f.M₀ (basePoly f.n (f.CMap v) %ₘ
      normPoly f.α (Step61.Chart.monic f.u.1)) := by
  let X := fun t : ℂ => f.u+t • v
  let Y := fun t : ℂ => atChart f.w f.d (f.α,X t)
  let P := fun t => basePoly f.n (Y t)
  let R := fun t => Step61.Chart.monic (X t).1
  let Q := fun t => normPoly f.α (R t)
  have hx : AnalyticAt ℂ X 0 := by unfold X;fun_prop
  have hx₀ : X 0=f.u := by simp [X]
  have hy : AnalyticAt ℂ Y 0 := by
    have h : AnalyticAt ℂ (fun t => (f.α,X t)) 0 := analyticAt_const.prod hx
    exact (chart_analytic f.hm f.hd f.w f.u).comp_of_eq (f:=fun t => (f.α,X t)) h
      (by simp [hx₀,α])
  have hy₀ : HasDerivAt Y (f.CMap v) 0 :=
    (Jac.partial_has (chart_analytic f.hm f.hd f.w f.u)).comp_hasDerivAt_of_eq
      0 (line_has_deriv f.u v) hx₀.symm
  have hp : Family P 0 := base_family hy
  have hp₀ : P 0=0 := by
    unfold P Y
    rw [hx₀,show atChart f.w f.d (f.α,f.u)=0 from (chart_zero f.lift).self_of_nhds,map_zero]
  have hm (t : ℂ) : (R t).IsMonicOfDegree f.M₀ :=
    ⟨(monic_degree _).2,(monic_degree _).1⟩
  have hr : Family R 0 := Family.monic_at (analyticAt_fst.comp hx)
  have hq : Family Q 0 := norm_family f.α hr hm
  have hn (t) := norm_monic f.α (hm t)
  have hs := mod_vanishing hp hq hn (base_slope hy hy₀) hp₀
  have hd : HasDerivAt (fun t => trim f.M₀ (P t %ₘ Q t))
      (trim f.M₀ (basePoly f.n (f.CMap v) %ₘ Q 0)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    exact hs.coeff (family_mod hq hp hn) _
  have hf := (regular_select f.positive f.w f.d f.u).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (line_has_deriv f.u v) (by simp)
  have he : AnalyticAt ℂ f.residual f.chosen :=
    regular_E (xi_sinh f.hm f.hd) _ _ _
  have hv : HasDerivAt (fun t => f.residual (select f.w f.d (X t)))
      (f.dResidual (f.dSelect v)) 0 :=
    he.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hf (congrArg (select f.w f.d) hx₀.symm)
  have heq : (fun t => f.residual (select f.w f.d (X t))) =
      (fun t => trim f.M₀ (P t %ₘ Q t)) :=
    funext fun t => residual_eq f.hm f.hd f.base.bound f.w (X t)
  rw [heq] at hv
  have hh := hv.unique hd
  rwa [show Q 0=normPoly f.α (Step61.Chart.monic f.u.1) by unfold Q R;rw [hx₀]] at hh

theorem residual_lift (y : Values f.M₀ 0) :
    ∃ v, f.dResidual (f.dSelect v)=y ∧ ‖v‖ ≤ f.solvePrice*‖y‖ := by
  let z := trim f.n (basePoly f.M₀ y)
  obtain ⟨v,_,hv,_,_⟩ := variations f.base f.lift f.hm f.hd f.variation z
  change f.CMap v=z at hv
  refine ⟨v,?_,?_⟩
  · rw [residual_derivative,hv]
    have hm : (Step61.Chart.monic f.u.1).IsMonicOfDegree f.M₀ :=
      ⟨(monic_degree _).2,(monic_degree _).1⟩
    exact trim_surj (Nat.sub_le _ _) (norm_monic f.α hm) _
  apply (f.lower_bound v).trans
  rw [hv]
  exact mul_le_mul_of_nonneg_left (extend_size _) (solve_control.nonneg f)

theorem residual_bijective : Function.Bijective f.dResidual := by
  have h : Function.Surjective f.dResidual := by
    intro y
    obtain ⟨v,hv,_⟩ := f.residual_lift y
    exact ⟨_,hv⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=f.dResidual.toLinearMap) rfl).mpr h,h⟩

end XXZ.Step65.Orbits.Nodes.Frame
