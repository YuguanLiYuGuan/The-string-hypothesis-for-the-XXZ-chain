import StringsIX.TerminalPeriod
import AnnalsGibbs.QBoundary

/-! Boundary period product in §5. Compare the two actual products of
boundary weights by factoring each separately over the roots of unity.
The mixed terms cancel. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Complex Finset Terminal
open scoped Real
set_option maxHeartbeats 1000000

def b (t u : ℂ) := cosh u + t*sinh u
def coeff (t v : ℂ) := (1+t)*(1+v)/4
def c (t : ℂ) := (1+t)/2
def E (s : ℕ) (η w : ℂ) := ∏ j ∈ range s, exp (-(w/2+j*η))
def prodB (s : ℕ) (η w t : ℂ) := ∏ j ∈ range s, b t (w/2+j*η)
variable {s : ℕ} {η : ℂ}

theorem one_factor (j : ℕ) (η w t : ℂ) :
    b t (w/2+j*η) = exp (-(w/2+j*η)) *
      (c (-t) - exp (2*η)^j*(-c t*exp w)) := by
  rw [b,cosh,sinh,← exp_nat_mul,c,c]
  have he : exp (-(w/2+j*η)) * exp (j*(2*η)) * exp w = exp (w/2+j*η) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  linear_combination -(1+t)/2 * he

theorem factor (hs : 0 < s) (ho : IsPrimitiveRoot (exp (2*η)) s) (w t : ℂ) :
    prodB s η w t = E s η w * (c (-t)^s - (-1:ℂ)^s * c t^s * exp (s*w)) := by
  unfold prodB
  simp_rw [one_factor]
  rw [prod_mul_distrib,unit_orbit hs ho,mul_pow,← exp_nat_mul,neg_eq_neg_one_mul (c t),mul_pow]
  rfl

theorem double_exp (s : ℕ) (η w : ℂ) :
    E s η w ^2 = exp (-(s:ℂ)*w - s*(s-1:ℂ)*η) := by
  induction s with
  | zero => simp [E]
  | succ k ih =>
    unfold E at *
    rw [prod_range_succ,mul_pow,ih,sq,← exp_add,← exp_add,Nat.cast_succ]
    congr 1
    ring

theorem diff (hs : 0 < s) (ho : IsPrimitiveRoot (exp (2*η)) s) (w t v : ℂ) :
    prodB s η w t * prodB s η w v - prodB s η w (-t) * prodB s η w (-v) =
      exp (-(s:ℂ)*w - s*(s-1:ℂ)*η) * (coeff t v ^ s - coeff (-t) (-v) ^ s)
        * (exp (s*w)^2-1) := by
  have eq (x y : ℂ) : coeff x y = c x*c y := by unfold coeff c; ring
  have hh : ((-1:ℂ)^s)^2=1 := by rw [← pow_mul,mul_comm,pow_mul]; simp
  simp only [factor hs ho,neg_neg,← double_exp,eq,mul_pow]
  linear_combination (E s η w)^2*(c t^s*c v^s - c (-t)^s*c (-v)^s)*(exp (s*w))^2 * hh

#print axioms factor
#print axioms double_exp
#print axioms diff
end XXZ.StringsIX.Boundary
end
