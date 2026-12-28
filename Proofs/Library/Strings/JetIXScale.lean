import StringsIX.JetIXBasic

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
open Q.Generic.ABA.Limit (s s_ne)

def along (A : ℂ) (r : ℝ) := 2*(r:ℂ)/A

def damping (A : ℂ) (r : ℝ) := (-2*A) * Complex.exp (-(r:ℂ))

theorem small : Tendsto (fun r : ℝ => Complex.exp (-(r:ℂ))) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto (0:ℝ)).comp Real.tendsto_exp_neg_atTop_nhds_zero

theorem decay (A : ℂ) : Tendsto (damping A) atTop (𝓝 0) := by
  have h := small.const_mul (-2*A)
  rw [mul_zero] at h
  exact h

theorem exp_jet (x y : ℂ) : Jet (fun _ a => Complex.exp (x + y*a))
    (Complex.exp x) (Complex.exp x * y) := by
  have h : HasDerivAt (fun a => Complex.exp (x+y*a)) (Complex.exp x*y) 0 := by
    simpa only [mul_zero,add_zero,mul_one] using
      (((hasDerivAt_id' (0:ℂ)).const_mul y).const_add x).cexp
  exact ⟨fun _ => h.differentiableAt,by simp,by simp [h.deriv]⟩

theorem shifted (ha : A ≠ 0) (he : W.s = s A) (x y : ℂ) :
    Jet (fun r a => damping A r * W.s (-along A r/2 + (x+y*a)))
      (Complex.exp (-A*x)) (Complex.exp (-A*x) * (-A*y)) := by
  have hd : Tendsto (fun r : ℝ => Complex.exp (-(r:ℂ)) * Complex.exp (-(r:ℂ)))
      atTop (𝓝 0) := by simpa only [zero_mul] using small.mul small
  refine ((exp_jet (-A*x) (-A*y)).sub ((vanishes hd).mul
      (exp_jet (A*x) (A*y)))).adjust ?_ (by ring) (by ring)
  intro r a
  rw [damping,he,s_ne ha,Complex.sinh]
  have e : A * (-along A r/2 + (x+y*a)) = -r + (A*x+A*y*a) := by
    unfold along
    field_simp
  rw [e,←Complex.exp_add,←Complex.exp_add]
  rw [show -( -(r:ℂ) + (A*x+A*y*a)) = (r:ℂ) + (-A*x + -A*y*a) by ring]
  rw [show -(r:ℂ) + -(r:ℂ) + (A*x+A*y*a) = -(r:ℂ) + (-(r:ℂ) + (A*x+A*y*a)) by ring]
  rw [Complex.exp_add (r:ℂ),Complex.exp_add (-(r:ℂ)) (-(r:ℂ) + _),Complex.exp_neg (r:ℂ)]
  field_simp [Complex.exp_ne_zero]
  ring

#print axioms shifted
#print axioms decay
end Charge.Fast
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
