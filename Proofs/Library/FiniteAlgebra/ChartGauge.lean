import XXZ.PhaseThreeNearbyEquation

/-! Uniqueness in Step 61 §5.1. We use the coefficient of degree D as
the gauge also when the two degrees are equal. In that case this
coefficient already vanishes, so the correction does nothing. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {p b D m d : ℕ} {R B V W Z : ℂ[X]}

def fixCoeff (D : ℕ) (R Z B V : ℂ[X]) :=
  V - C ((R*V.comp Z).coeff D) * B

def restore (D d : ℕ) (R Z B S : ℂ[X]) :=
  fixCoeff D R Z B (C (-(-1:ℂ)^d) * S)

theorem canonical_restore (hB : B.coeff p = 1) (hS : V.coeff p = 0) (D d : ℕ) (R Z : ℂ[X]) :
    canonical d p B (restore D d R Z B V) = V := by
  unfold restore fixCoeff canonical
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,hB,hS,mul_zero,zero_sub,mul_one]
  have h : C ((-1:ℂ)^d)* C ((-1:ℂ)^d) = (1:ℂ[X]) := by
    rw [←map_mul,←pow_add,←two_mul,pow_mul]; norm_num
  simp only [map_neg]
  linear_combination V * h

theorem restore_canonical (hB : (R*B.comp Z).coeff D = 1) (hv : (R*V.comp Z).coeff D = 0)
    (d p : ℕ) :
    restore D d R Z B (canonical d p B V) = V := by
  unfold restore fixCoeff canonical
  rw [←mul_assoc,←map_mul,neg_mul_neg,←pow_add,←two_mul,pow_mul]
  norm_num only [even_two.neg_pow,one_pow,map_one,one_mul]
  rw [sub_comp,mul_comp,C_comp,mul_sub,mul_left_comm R (C _),coeff_sub,coeff_C_mul,
    hB,hv,mul_one,zero_sub,map_neg]
  ring

theorem fixCoeff_zero (hB : (R*B.comp Z).coeff D = 1) (V : ℂ[X]) :
    (R*(fixCoeff D R Z B V).comp Z).coeff D = 0 := by
  rw [fixCoeff,sub_comp,mul_comp,C_comp,mul_sub,mul_left_comm R (C _),
    coeff_sub,coeff_C_mul,hB,mul_one,sub_self]

theorem restore_bound (h : p ≤ b) (hp : B.natDegree = p) (hv : V.natDegree ≤ b)
    (D d : ℕ) (R Z : ℂ[X]) :
    (restore D d R Z B V).natDegree ≤ b :=
  (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hv)
    ((natDegree_C_mul_le _ _).trans (hp.le.trans h)))

theorem restore_center (x : Idx p b → ℂ) (D d : ℕ) (R Z : ℂ[X]) :
    rhs d (Auxiliary.scalar x) (first x) (restore D d R Z (first x) (second ordinary x)) =
      centerPolynomial x := by
  unfold rhs restore fixCoeff centerPolynomial wronskian
  simp only [derivative_sub,derivative_C_mul]
  simp only [map_neg]
  have h : C ((-1:ℂ)^d)* C ((-1:ℂ)^d) = (1:ℂ[X]) := by
    rw [←map_mul,←pow_add,←two_mul,pow_mul]; norm_num
  linear_combination -X * (first x * derivative (second ordinary x) -
    derivative (first x) * second ordinary x) * h

theorem restore_coords (x : Idx p b → ℂ) (D d : ℕ) (R Z : ℂ[X]) :
    coord p b (Auxiliary.scalar x) (first x)
      (canonical d p (first x) (restore D d R Z (first x) (second ordinary x))) = x := by
  have ht : (first x).coeff p = 1 := by rw [first_coeff];simp [P]
  have hs : (second ordinary x).coeff p = 0 := by rw [second_coeff];simp [S]
  rw [canonical_restore ht hs,Nearby.coord_inv]

end XXZ.Step61.Chart

