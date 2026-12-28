import XXZ.PhaseThreeOddEigen
import XXZ.PhaseThreeHomogeneousInverse

/-! Step 65 §1, substitution in the Wronskian. The series variable is w.
The argument of Series.param is X = 2z, with z = Δ. -/
noncomputable section
open PowerSeries
namespace XXZ.Step65.Det
open Step37.FcWronskian
abbrev S := Odd.Series
def nu (z : ℂ) := z^2 - 1
def alpha (z : ℂ) := (z-1)/2
def m (z : ℂ) : S := C (nu z) * X
def d (z : ℂ) : S := 1 - C (nu z) * X^2
def V (z : ℂ) : S := C (nu z) * invOfUnit (d z) 1
def y (z : ℂ) : S := X^2 * V z
def plus (z : ℂ) : S := C (nu z) * Series.param (2*z) + C (alpha z)

variable (z : ℂ)

theorem flip_C (a : ℂ) : Odd.flip (C a) = C a := by
  ext i
  rw [Odd.flip,coeff_rescale,coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem flip_X : Odd.flip X = -X := rescale_neg_one_X

theorem flip_aeval (a : S) (P : Polynomial ℂ) :
    Odd.flip (Polynomial.aeval a P) = Polynomial.aeval (Odd.flip a) P := by
  induction P using Polynomial.induction_on' with
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  | monomial j b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,map_mul,map_pow,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    exact congrArg (· * Odd.flip a ^ j) (flip_C b)

theorem d_unit : d z * invOfUnit (d z) 1 = 1 :=
  mul_invOfUnit _ _ (by simp [d])

theorem d_ne : d z ≠ 0 := left_ne_zero_of_mul_eq_one (d_unit z)

theorem V_const : constantCoeff (V z) = nu z := by
  have h := congrArg constantCoeff (d_unit z)
  rw [map_mul,map_one,show constantCoeff (d z) = 1 by simp [d],one_mul] at h
  rw [V,map_mul,h,mul_one,constantCoeff_C]

theorem d_y : d z * y z = C (nu z) * X^2 := by
  rw [y,V,mul_left_comm (d z),mul_left_comm (d z),d_unit,mul_one,mul_comm]

theorem d_one_add_y : d z * (1 + y z) = 1 := by
  rw [mul_add,mul_one,d_y]
  simp [d]

theorem flip_y : Odd.flip (y z) = y z := by
  have h := congrArg Odd.flip (d_y z)
  have hd : Odd.flip (d z) = d z := by
    rw [d,map_sub,map_one,map_mul,flip_C,map_pow,flip_X,neg_sq]
  rw [map_mul,hd,map_mul,flip_C,map_pow,flip_X,neg_sq,← d_y] at h
  exact mul_left_cancel₀ (d_ne z) h

theorem eval_q : Series.eval (2*z) Series.q = z := by
  simp [Series.eval,Series.q,Series.half,Polynomial.eval₂_mul]

theorem eval_nu : Series.eval (2*z) Series.ν = nu z := by
  rw [Series.ν,map_sub,map_pow,map_one,eval_q,nu]

theorem param_mul :
    d z * Series.param (2*z) = X * (1 + C z * X) := by
  have h := congrArg (PowerSeries.map (Series.eval (2*z))) Series.u_eq
  rw [map_mul,map_sub,map_one,map_mul,map_C,eval_nu,map_pow,map_X,
    map_mul,map_X,map_mul,map_X,Series.D,map_add,map_one,map_mul,map_C,eval_q,map_X] at h
  rw [Series.param,map_mul,map_X]
  exact h

theorem plus_eq :
    plus z = C (alpha z) + C z * y z + m z * (1+y z) := by
  apply mul_left_cancel₀ (d_ne z)
  rw [plus,mul_add,mul_left_comm (d z),param_mul,mul_add (d z),mul_add (d z),
    mul_left_comm (d z) (C z),d_y,mul_left_comm (d z) (m z),d_one_add_y,m]
  ring

theorem minus_eq :
    Odd.flip (plus z) = C (alpha z) + C z * y z - m z * (1+y z) := by
  rw [plus_eq,map_add,map_add,flip_C,map_mul,flip_C,flip_y,map_mul,map_add,map_one,
    flip_y,m,map_mul,flip_C,flip_X,mul_neg,neg_mul,sub_eq_add_neg]

theorem shifted_sum :
    Polynomial.aeval (y z) (argSum z) = plus z + Odd.flip (plus z) := by
  rw [argSum,map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_C,
    minus_eq,plus_eq]
  change C (2*z) * y z + C (z-1) = _
  have h : C (z-1) = (2:S) * C (alpha z) := by
    rw [←map_ofNat C,←map_mul]
    congr 1
    unfold alpha
    ring
  rw [h,map_mul,map_ofNat]
  ring

theorem m_sq : m z ^ 2 * (1+y z) = C (nu z) * y z := by
  have h : C (nu z) * X^2 * (1+y z) = y z := by
    have hh := d_one_add_y z
    unfold d at hh
    linear_combination -hh
  rw [m,mul_pow, sq (C (nu z)),mul_assoc (C (nu z)),mul_assoc (C (nu z)) (C (nu z) * X^2),h]

theorem shifted_prod :
    Polynomial.aeval (y z) (argProd z) = plus z * Odd.flip (plus z) := by
  rw [argProd,map_pow,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,minus_eq,plus_eq]
  change (y z - C (alpha z))^2 = _
  have hn : C (nu z) = C z ^ 2 - (1:S) := by rw [nu,map_sub,map_pow,map_one]
  have ha : 2 * C (alpha z) = C z - (1:S) := by
    rw [←map_one C,←map_sub,←map_ofNat C,←map_mul]
    congr 1
    unfold alpha
    ring
  have h := m_sq z
  rw [hn] at h
  linear_combination (1+y z)*h - (C z + 1)*y z*ha

theorem shifted_diff : plus z - Odd.flip (plus z) = 2 * m z * (1+y z) := by
  rw [minus_eq,plus_eq]
  ring

end XXZ.Step65.Det
