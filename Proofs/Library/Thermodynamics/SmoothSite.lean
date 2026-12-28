import XXZ.PhaseFourSmoothProduct

/-! The extensive part of the source is a difference of two
logarithmic derivatives evaluated at the ends of a string. -/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace XXZ.Step70.Smooth
open Angles.Phase

open Finset Angles Angles.Assignment Angles.Potential Step65.Ray
variable {α a x : ℝ} {t : Contour.Extension α} {n i : ℕ} 

def theta (t : Contour.Extension α) (a : ℝ) (j : ℕ) :=
  (evalAngle t a (j+t.v:ℕ) : ℂ)*I

def offset (t : Contour.Extension α) (a : ℝ) (j : ℕ) := theta t a j - atAngle a

theorem offset_step (j : ℕ) : offset t a (j+1) = offset t a j + 2 * atAngle a := by
  unfold offset theta evalAngle atAngle
  push_cast
  ring

theorem theta_step (j : ℕ) : theta t a (j+1) = theta t a j + 2 * atAngle a := by
  unfold theta evalAngle atAngle
  push_cast
  ring

def extensive (n : ℕ) (z : ℂ) := 2*n*(sinh z/2/X z)

def siteCost (z : ℂ) := (cosh (z/2)/2)/sinh (z/2) - (sinh (z/2)/2)/cosh (z/2)

theorem extensive_log (_hx : 0 < x) (n : ℕ) (ψ : ℝ) :
    logDeriv (fun z : ℂ => X (z+ψ*I)^(2*n)) (x:ℂ) =
    extensive n (x+ψ*I) := by
  have hX := X_speed (ψ*I) (x:ℂ)
  rw [logDeriv_fun_pow hX.differentiableAt,logDeriv_apply,hX.deriv,Nat.cast_mul,Nat.cast_ofNat]
  rfl

def sourceSmall (ψ : ℝ) (z : ℂ) := sinh ((z+ψ*I)/2) / cosh ((z+ψ*I)/2)

theorem small_log (hx : 0 < x) (ψ : ℝ) :
    Regular (sourceSmall ψ) x ∧
    logDeriv (sourceSmall ψ) (x:ℂ) = siteCost (x+ψ*I) := by
  let w := (ψ:ℂ)*I
  let S (z : ℂ) := sinh ((z+w)/2)
  let C (z : ℂ) := cosh ((z+w)/2)
  have hs : HasDerivAt S (C x/2) (x:ℂ) := by
    convert (((hasDerivAt_id' (x:ℂ)).add_const w).div_const 2).csinh using 1
    unfold C
    ring
  have hc : HasDerivAt C (S x/2) (x:ℂ) := by
    convert (((hasDerivAt_id' (x:ℂ)).add_const w).div_const 2).ccosh using 1
    unfold S
    ring
  obtain ⟨hS,hC⟩ : S x ≠ 0 ∧ C x ≠ 0 := hyperbolic_ne hx ψ
  change Regular (S/C) x ∧ logDeriv (S/C) (x:ℂ) = _
  constructor
  · exact (show Regular S x from ⟨hS,hs.differentiableAt⟩).div (show Regular C x from ⟨hC,hc.differentiableAt⟩)
  rw [logDeriv_div (x:ℂ) (f:=S) (g:=C) hS hC hs.differentiableAt hc.differentiableAt,
    logDeriv_apply,logDeriv_apply,hs.deriv,hc.deriv]
  rfl

theorem site_log (hx : 0 < x) (n : ℕ) (ψ : ℝ) :
    logDeriv (actualSite n ψ) (x:ℂ) =
    extensive n (x+ψ*I) + siteCost (x+ψ*I) := by
  have he : actualSite n ψ = sourceSmall ψ * (fun z => X (z+ψ*I)^(2*n)) := by
    funext z
    simp only [actualSite,siteH,tanh_eq_sinh_div_cosh,Pi.mul_apply,sourceSmall]
  have hu := (small_log hx ψ).1
  have hv : Regular (fun z => X (z+ψ*I)^(2*n)) x :=
    ⟨pow_ne_zero _ (X_ne hx ψ),((X_speed (ψ*I) x).differentiableAt.pow _)⟩
  rw [he,logDeriv_mul _ hu.ne hv.ne hu.diff hv.diff,(small_log hx ψ).2,
    extensive_log hx,add_comm]

theorem vertex_expr (P : Polynomial ℂ) (j : ℕ) :
    vertices t n P a (j+t.v) =
      (fun z => P.eval (X (z+offset t a j))) := by
  funext z
  rw [vertices_eq,edgeArg_eq]
  unfold offset theta X
  rw [show (z+(evalAngle t a (j+t.v:ℕ):ℂ)*I)/2-atAngle a/2 =
    (z+((evalAngle t a (j+t.v:ℕ):ℂ)*I-atAngle a))/2 by ring]
  rfl

end XXZ.Step70.Smooth
end
