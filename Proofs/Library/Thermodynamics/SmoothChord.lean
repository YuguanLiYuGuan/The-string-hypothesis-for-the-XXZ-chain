import XXZ.PhaseFourGAnglePhaseBound
import XXZ.PhaseFourGAnglePhaseProduct

/-! Step70_assignment §6. Remove the two assigned linear factors before
differentiation. The following estimates also cover a string of length one,
where both removals are at the same member. -/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace XXZ.Step70.Smooth
open Angles.Phase


def sincH (z : ℂ) := dslope sinh 0 (z/2) / 2

theorem sincH_analytic (x : ℂ) : AnalyticAt ℂ sincH x := by
  exact (((show AnalyticAt ℂ sinh (x/2) from analyticAt_sinh).dslope 0).comp
    (f:=fun z : ℂ => z/2) (by fun_prop)).div_const

theorem sincH_zero : sincH 0 = 1/2 := by
  simp [sincH,dslope_same,(hasDerivAt_sinh _).deriv]

theorem sincH_identity (x : ℂ) : x*sincH x = sinh (x/2) := by
  have hh := sub_smul_dslope sinh 0 (x/2)
  rw [sub_zero,smul_eq_mul,sinh_zero,sub_zero] at hh
  unfold sincH
  linear_combination hh

def chord (v a x : ℂ) := sincH (x-a) * sinh ((x+a)/2+v)

theorem chord_at (v a x : ℂ) :
    dslope (fun z => X (z+v)) a x = chord v a x := by
  rcases eq_or_ne x a with rfl|hne
  · have hd : HasDerivAt (fun z : ℂ => X (z+v)) (sinh (x+v)/2) x := by
      unfold X
      convert ((((hasDerivAt_id' x).add_const v).div_const 2).csinh.pow 2) using 1
      rw [sinh_half]
      ring
    rw [dslope_same,hd.deriv,chord,sub_self,sincH_zero,show (x+x)/2+v=x+v by ring]
    ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [←smul_eq_mul,sub_smul_dslope,X_sub,chord,←mul_assoc,sincH_identity]
  congr 2 <;> ring

theorem remove {f g : ℂ → ℂ} {a : ℂ} (h : f a = 0)
    (hf : DifferentiableAt ℂ f a) (hg : DifferentiableAt ℂ g a) :
    dslope (f*g) a = dslope f a * g := by
  funext x
  rcases eq_or_ne x a with rfl|hx
  · simp only [dslope_same,Pi.mul_apply,deriv_mul hf hg,h,zero_mul,add_zero]
  rw [dslope_of_ne _ hx,Pi.mul_apply,dslope_of_ne _ hx,slope_def_field,slope_def_field]
  simp only [Pi.mul_apply,h,zero_mul,sub_zero]; ring

set_option maxHeartbeats 600000 in
theorem vertex {g : ℂ → ℂ} {a v r : ℂ} (he : X (a+v) = r)
    (hg : DifferentiableAt ℂ g a) :
    dslope (fun z => (X (z+v)-r)*g z) a = chord v a * g := by
  have hd : DifferentiableAt ℂ (fun z => X (z+v)-r) a :=
    (((((hasDerivAt_id' a).add_const v).div_const 2).csinh.pow 2).sub_const r).differentiableAt
  rw [show (fun z => (X (z+v)-r)*g z) = (fun z => X (z+v)-r)*g by rfl,
    remove (f:=fun z => X (z+v)-r) (show X (a+v)-r=0 by rw [he,sub_self]) hd hg]
  apply congrArg (· * g)
  funext x
  rw [←chord_at]
  rcases eq_or_ne x a with rfl|hx
  · rw [dslope_same,dslope_same,deriv_sub_const]
  rw [dslope_of_ne _ hx,dslope_of_ne _ hx,slope_def_field,slope_def_field,sub_sub_sub_cancel_right]

theorem chord_analytic (v a x : ℂ) : AnalyticAt ℂ (chord v a) x :=
  ((sincH_analytic _).comp (f:=fun z => z-a) (by fun_prop)).mul
    (show AnalyticAt ℂ (fun z : ℂ => sinh ((z+a)/2+v)) x by fun_prop)

theorem chord_deriv (v a x : ℂ) :
    deriv (chord v a) x =
    deriv sincH (x-a)*sinh ((x+a)/2+v) + sincH (x-a)*(cosh ((x+a)/2+v)/2) := by
  have h₁ := ((sincH_analytic (x-a)).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).sub_const a))
  have h₂ := ((((hasDerivAt_id' x).add_const a).div_const 2).add_const v).csinh
  convert (h₁.mul h₂).deriv using 1 <;> first | rfl | (simp only [Function.comp_apply]; ring)

theorem chord_limit {x a v : ℕ → ℂ} {w u : ℂ}
    (hx : Tendsto x atTop (𝓝 w)) (ha : Tendsto a atTop (𝓝 w))
    (hv : Tendsto v atTop (𝓝 u)) (hh : sinh (w+u) ≠ 0) :
    Tendsto (fun i => logDeriv (chord (v i) (a i)) (x i)) atTop
      (𝓝 (logDeriv (chord u w) w)) := by
  have h₁ := (sincH_analytic (w-w)).continuousAt.tendsto.comp (hx.sub ha)
  have h₂ := (sincH_analytic (w-w)).deriv.continuousAt.tendsto.comp (hx.sub ha)
  have ht := ((hx.add ha).div_const 2).add hv
  have hn : chord u w w ≠ 0 := by
    rw [chord,sub_self,sincH_zero,show (w+w)/2=w by ring]
    exact mul_ne_zero (by norm_num) hh
  simp only [logDeriv_apply,chord_deriv]
  exact ((h₂.mul (Complex.continuous_sinh.continuousAt.tendsto.comp ht)).add (h₁.mul ((Complex.continuous_cosh.continuousAt.tendsto.comp ht).div_const 2))).div (h₁.mul (Complex.continuous_sinh.continuousAt.tendsto.comp ht)) hn

end XXZ.Step70.Smooth
end
