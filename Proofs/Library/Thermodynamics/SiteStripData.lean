import XXZ.PhaseFourFusionMovement
import XXZ.FcWronskianArguments
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Step 70 fusion §§1,2. The root polynomial is in X=sinh²(w/2).
Use exp(w) to make every expression a function on the circle. -/
noncomputable section
open Complex Polynomial
open scoped Real
namespace XXZ.Step70.Fusion
open Angles Step37.FcWronskian
attribute [local instance] period

def wave (x : ℝ) (θ : CircleAngle) : ℂ := exp x * (AddCircle.toCircle θ : ℂ)
def cylinder (x : ℝ) (θ : CircleAngle) := (wave x θ + (wave x θ)⁻¹ - 2)/4
def single (R : ℂ[X]) (x : ℝ) (θ : CircleAngle) := R.eval (cylinder x θ)
def source (n : ℕ) (x : ℝ) (θ : CircleAngle) :=
  (wave x θ - 1)/(wave x θ + 1) * cylinder x θ^(2*n)

def physical (n : ℕ) (R : ℂ[X]) (x a : ℝ) (θ : CircleAngle) : Data where
  l i := single R x (θ + i • turn a - ((π*a:ℝ) : CircleAngle))
  r i := single R x (θ + i • turn a + ((π*a:ℝ) : CircleAngle))
  h i := source n x (θ + i • turn a)

theorem physical_l (n : ℕ) (R : ℂ[X]) (x a : ℝ) (θ : CircleAngle) (i : ℤ) :
    (physical n R x a θ).l i = single R x (θ + i • turn a - ((π*a:ℝ) : CircleAngle)) := rfl

theorem physical_r (n : ℕ) (R : ℂ[X]) (x a : ℝ) (θ : CircleAngle) (i : ℤ) :
    (physical n R x a θ).r i = single R x (θ + i • turn a + ((π*a:ℝ) : CircleAngle)) := rfl

theorem physical_h (n : ℕ) (R : ℂ[X]) (x a : ℝ) (θ : CircleAngle) (i : ℤ) :
    (physical n R x a θ).h i = source n x (θ + i • turn a) := rfl

theorem physical_next (n : ℕ) (R : ℂ[X]) (x a : ℝ) (θ : CircleAngle) (i : ℤ) :
    (physical n R x a θ).r i = (physical n R x a θ).l (i+1) := by
  rw [physical_r,physical_l,add_smul,one_smul]
  have ht : turn a = ((π*a:ℝ):CircleAngle)+((π*a:ℝ):CircleAngle) := by
    rw [turn,←AddCircle.coe_add];congr 1;ring
  rw [ht]
  congr 1
  abel

theorem wave_coe (x t : ℝ) : wave x t = exp ((x:ℂ)+t*I) := by
  rw [wave,AddCircle.toCircle_apply_mk,div_self Real.two_pi_pos.ne',one_mul,Circle.coe_exp,exp_add]

theorem cylinder_coe (x t : ℝ) : cylinder x t = s (((x:ℂ)+t*I)/2) := by
  let z := ((x:ℂ)+t*I)/2
  rw [cylinder,wave_coe,show (x:ℂ)+t*I=z+z by unfold z;ring]
  rw [show (z+z)/2=z by ring,s,sinh,exp_neg,exp_add]
  field_simp
  ring

theorem single_coe (R : ℂ[X]) (x t : ℝ) :
    single R x t = R.eval (s (((x:ℂ)+t*I)/2)) := by rw [single,cylinder_coe]

theorem source_coe (n : ℕ) (x t : ℝ) :
    source n x t = tanh (((x:ℂ)+t*I)/2) * s (((x:ℂ)+t*I)/2)^(2*n) := by
  let z := ((x:ℂ)+t*I)/2
  rw [source,cylinder_coe,wave_coe,show (x:ℂ)+t*I=z+z by unfold z;ring,
    show (z+z)/2=z by ring,tanh_eq_sinh_div_cosh]
  have he : 2*exp z ≠ 0 := mul_ne_zero two_ne_zero (exp_ne_zero _)
  rw [←mul_div_mul_left (sinh z) (cosh z) he,
    show 2*exp z*sinh z=exp (z+z)-1 by rw [sinh,exp_neg,exp_add];field_simp,
    show 2*exp z*cosh z=exp (z+z)+1 by rw [cosh,exp_neg,exp_add];field_simp]

end XXZ.Step70.Fusion
end
