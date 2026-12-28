import StringsIX.TerminalOrbit
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Identifying the argument of the logarithmic derivative in Prop. 5.6.
The angular representative can have either sign. -/
noncomputable section
namespace XXZ.StringsIX.Terminal
open Complex
open scoped Real

def angle (p s : ℕ) : ℂ := π*I*((p:ℂ)/s)

theorem primitive {p s : ℕ} (hs : 0 < s) (hp : p.Coprime s) :
    IsPrimitiveRoot (exp (2*angle p s)) s := by
  rw [angle,← mul_assoc,← mul_assoc]
  exact isPrimitiveRoot_exp_of_coprime p s hs.ne' hp

theorem half_add (x : ℂ) :
    cosh (x + (π:ℂ)/2*I) / sinh (x + (π:ℂ)/2*I) = tanh x := by
  rw [cosh_add,sinh_add,sinh_mul_I,cosh_mul_I,cos_pi_div_two,sin_pi_div_two]
  simp only [mul_zero,zero_add,one_mul]
  rw [mul_div_mul_right _ _ I_ne_zero,tanh_eq_sinh_div_cosh]

theorem shifted (x σ : ℂ) (h : σ = 1 ∨ σ = -1) (n : ℕ) :
    let z := x + σ*((π:ℂ)/2*I) + n*((π:ℂ)*I)
    cosh z / sinh z = tanh x := by
  have per : Function.Periodic (fun y => cosh y / sinh y) ((π:ℂ)*I) :=
    fun y => by simp
  dsimp only
  rw [show cosh (x+σ*((π:ℂ)/2*I)+n*((π:ℂ)*I)) / sinh (x+σ*((π:ℂ)/2*I)+n*((π:ℂ)*I)) =
    cosh (x+σ*((π:ℂ)/2*I)) / sinh (x+σ*((π:ℂ)/2*I)) from per.nat_mul n _]
  rcases h with rfl|rfl
  · rw [one_mul,half_add]
  · rw [show x+ -1*((π:ℂ)/2*I) = x+(π:ℂ)/2*I-π*I by ring,
      cosh_sub_pi_mul_I,sinh_sub_pi_mul_I,neg_div_neg_eq,half_add]

set_option maxHeartbeats 900000 in
theorem at_terminal {p s u v : ℕ} (hs : 0 < s) (hp : p.Coprime s)
    (hu : u+v=s) (x σ : ℂ) (sign : σ = 1 ∨ σ = -1) :
    let η := angle p s
    let r := x + σ*((π:ℂ)*I/s) + u*η + (v-1:ℂ)*η
    deriv (orbit s η) r / orbit s η r = s/2 * tanh (s*x/2) := by
  dsimp only
  rw [log_deriv hs (primitive hs hp)]
  refine congrArg (fun c : ℂ => (s:ℂ)/2 * c) ?_
  have huv : (u:ℂ)+v=s := by exact_mod_cast hu
  have harg : (s:ℂ)*arg0 s (angle p s)
      (x + σ*((π:ℂ)*I/s) + u*angle p s + (v-1:ℂ)*angle p s) =
      s*x/2 + σ*((π:ℂ)/2*I) + (↑((s-1)*p):ℂ)*(π*I) := by
    have h0 : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    unfold arg0 angle
    rw [Nat.cast_mul,Nat.cast_sub hs,Nat.cast_one,eq_sub_of_add_eq huv]
    field_simp
    ring
  rw [harg]
  exact shifted _ _ sign _

#print axioms primitive
#print axioms shifted
#print axioms at_terminal
end XXZ.StringsIX.Terminal
end
