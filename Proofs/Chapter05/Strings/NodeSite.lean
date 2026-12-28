import StringsIX.CoreLimit
import Mathlib.Analysis.Calculus.LogDeriv

/-! The only term in J_h that grows with length is the bare site power.
The scalar end correction and λ_∂ are independent of the size and the sector. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable (c : Model)

def bare (v : ℂ) := Complex.sinh ((c.w+v)/2)
def jSite := logDeriv c.bare 0

def noSites : Model := {c with L := 0, N := 0}
def wall (v : ℂ) := c.noSites.base (0,v)

theorem edge_slope :
    logSlope c.base = logDeriv (fun v => c.base (0,v)) 0 := by
  have h : DifferentiableAt ℂ c.base 0 := (c.a_h 0).differentiableAt
  have hd := h.hasFDerivAt.comp_hasDerivAt (f:=fun v : ℂ => ((0:ℂ),v))
    (0:ℂ) ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ)))
  rw [logSlope,slope,logDeriv_apply]
  exact congrArg (fun u => u / c.base 0) hd.deriv.symm

theorem wall_analytic : AnalyticAt ℂ c.wall 0 :=
  (c.noSites.a_h 0).comp_of_eq (f:=fun v : ℂ => (0,v)) (by fun_prop) rfl

theorem site_split (m : ℕ → ℕ) (L : ℕ) :
    logSlope (c.withLength m L).base =
      logDeriv c.wall 0 + c.multiplicity*(L:ℂ)*c.jSite := by
  rw [edge_slope,jSite]
  let n := if c.per then L else 2*L
  have eq : (fun v => (c.withLength m L).base (0,v)) = c.wall * (fun v => c.bare v^n) := by
    funext v
    simp only [Pi.mul_apply,wall,bare,base,h,noSites,withLength,u,n]
    by_cases hp : c.per = true <;> simp [hp,R,B,u,eta]
  have hd : DifferentiableAt ℂ c.bare 0 := by unfold bare; fun_prop
  have h₀ : c.bare 0 ≠ 0 := by rw [bare,add_zero]; exact c.bulk_ne
  have hb : c.wall 0 ≠ 0 := c.noSites.h_ne 0
  rw [eq,logDeriv_mul (g:=fun v => c.bare v^n) 0 hb (pow_ne_zero n h₀) c.wall_analytic.differentiableAt (hd.pow _),
    logDeriv_fun_pow hd]
  unfold n multiplicity
  by_cases hp : c.per = true <;> simp [hp]

theorem lambda_length (m : ℕ → ℕ) (L : ℕ) : (c.withLength m L).lambda = c.lambda := by
  cases hp : c.per
  · have ep : (c.withLength m L).per = false := hp
    unfold lambda
    congr 1
    funext k
    rw [boundaryRatio,boundaryRatio,if_neg (by simp [ep]),if_neg (by simp [hp])]
    rfl
  · rw [lambda_periodic _ (show (c.withLength m L).per = true from hp),c.lambda_periodic hp]

#print axioms site_split
#print axioms lambda_length
end XXZ.StringsIX.Resonance.Model
end
