import Mathlib.FieldTheory.KummerExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Proposition 5.6. Product over a complete shift orbit. The
factorization is mathlib's X_pow_sub_C_eq_prod, also used by
XXZ.FcDirectionsProduct. No choice of a logarithm is used here. -/
noncomputable section
namespace XXZ.StringsIX.Terminal
open Polynomial Complex Finset
variable {s : ℕ} {η : ℂ}

theorem unit_orbit (hs : 0 < s) {ζ : ℂ} (ho : IsPrimitiveRoot ζ s) (a b : ℂ) :
    (∏ i ∈ range s, (a - ζ^i*b)) = a^s - b^s := by
  have h := congrArg (Polynomial.eval a) (X_pow_sub_C_eq_prod ho hs (rfl : b^s=b^s))
  simpa only [eval_sub,eval_pow,eval_X,eval_C,eval_prod] using h.symm

theorem atom (z η : ℂ) (j : ℕ) :
    sinh (z-j*η) = (exp (-(j:ℂ)*η)/2) * (exp z - exp (2*η)^j*exp (-z)) := by
  rw [sinh,← exp_nat_mul,div_mul_eq_mul_div,mul_sub,← exp_add,← exp_add,← exp_add]
  ring_nf

def prefactor (s : ℕ) (η : ℂ) := 2 * ∏ j ∈ range s, exp (-(j:ℂ)*η)/2

theorem prefactor_ne (s : ℕ) (η : ℂ) : prefactor s η ≠ 0 :=
  mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun j _ =>
    div_ne_zero (exp_ne_zero _) (by norm_num))

theorem sinh_orbit (hs : 0 < s) (ho : IsPrimitiveRoot (exp (2*η)) s) (z : ℂ) :
    (∏ j ∈ range s, sinh (z-j*η)) = prefactor s η * sinh (s*z) := by
  simp_rw [atom z η]
  rw [Finset.prod_mul_distrib,unit_orbit hs ho,← exp_nat_mul,← exp_nat_mul,mul_neg,
    prefactor,sinh]
  ring

def arg0 (s : ℕ) (η r : ℂ) := (r+(s-1:ℂ)*η)/2
def orbit (s : ℕ) (η r : ℂ) :=
  ∏ j ∈ range s, sinh ((r+(2*(j:ℂ)+1-s)*η)/2)

theorem orbit_eq (hs : 0 < s) (ho : IsPrimitiveRoot (exp (2*η)) s) (r : ℂ) :
    orbit s η r = prefactor s η * sinh (s * arg0 s η r) := by
  rw [← sinh_orbit hs ho,orbit,← Finset.prod_range_reflect]
  apply prod_congr rfl
  intro i hi
  have hi' : i < s := mem_range.mp hi
  congr 1
  rw [Nat.cast_sub (by omega : i ≤ s-1),Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
  unfold arg0
  ring

theorem log_deriv (hs : 0 < s) (ho : IsPrimitiveRoot (exp (2*η)) s) (r : ℂ) :
    deriv (orbit s η) r / orbit s η r =
      s/2 * (cosh (s * arg0 s η r) / sinh (s * arg0 s η r)) := by
  have ha : HasDerivAt (fun z => (s:ℂ)*arg0 s η z) ((s:ℂ)/2) r := by
    simpa only [arg0,mul_one_div] using
      (((hasDerivAt_id' r).add_const ((s-1:ℂ)*η)).div_const 2).const_mul (s:ℂ)
  have h := (((Complex.hasDerivAt_sinh _).comp r ha).const_mul (prefactor s η))
  have h' := h.congr_of_eventuallyEq (f₁:=orbit s η)
    (Filter.Eventually.of_forall fun z => orbit_eq hs ho z)
  rw [h'.deriv,orbit_eq hs ho,mul_div_mul_left _ _ (prefactor_ne s η)]
  ring

#print axioms unit_orbit
#print axioms sinh_orbit
#print axioms orbit_eq
#print axioms log_deriv
end XXZ.StringsIX.Terminal
end
