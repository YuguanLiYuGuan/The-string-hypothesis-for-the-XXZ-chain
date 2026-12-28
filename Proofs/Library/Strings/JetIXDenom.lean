import StringsIX.JetIXScale

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Pass
namespace Charge.Fast
variable {A : ℂ} {W : Q.Weights} {m : ℕ}
open Q.Generic.ABA.Limit (s)
theorem norm_factor (ha : A ≠ 0) (he : W.s = s A) (d : ℕ) :
    Tendsto (fun r => damping A r ^ 2 * gFactor W d (along A r)) atTop (𝓝 1) := by
  have hh (w : ℂ) : Tendsto (fun r => damping A r * phi W (-along A r+w)) atTop
      (𝓝 (Complex.exp (-A*(w/2)))) := by
    refine (shifted ha he (w/2) 0).value.congr (fun r => ?_)
    rw [phi,show -along A r/2 + (w/2+0*0) = (-along A r+w)/2 by ring]
  have hu := (hh (d*W.η)).mul (hh (-(d*W.η)))
  rw [←Complex.exp_add,show -A*((d:ℂ)*W.η/2) + -A*(-(d*W.η)/2) = 0 by ring,
    Complex.exp_zero] at hu
  refine hu.congr (fun r => ?_)
  rw [gFactor,←sub_eq_add_neg]
  ring

theorem eventually_good (ha : A ≠ 0) (he : W.s = s A) (d : ℕ) :
    ∀ᶠ r in atTop, Good W d (along A r) := by
  filter_upwards [(norm_factor ha he d).eventually_ne one_ne_zero] with r h
  exact mul_ne_zero_iff.mp (right_ne_zero_of_mul h)

theorem reciprocal (ha : A ≠ 0) (he : W.s = s A) (d : ℕ) :
    Jet (fun r _ => (damping A r ^ 2 * gFactor W d (along A r))⁻¹) 1 0 := by
  refine ⟨fun _ => differentiableAt_const _,?_,by simp⟩
  simpa using (norm_factor ha he d).inv₀ one_ne_zero

#print axioms norm_factor
#print axioms eventually_good
#print axioms reciprocal
end Charge.Fast
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
