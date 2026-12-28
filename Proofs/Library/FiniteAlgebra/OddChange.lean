import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-! The input and output triangular changes in step65_factor §1.
Here L is the number of sites. U = u(w), Y = y(w) = w² V(w).
The matrix G takes the odd coefficients of R(w) H(u(w)). -/
noncomputable section
open PowerSeries Finset
namespace XXZ.Step65.Odd
abbrev Mat (L : ℕ) := Matrix (Fin L) (Fin L) ℂ
abbrev Series := PowerSeries ℂ
variable {L : ℕ}

def col (B : Mat L) (j : Fin L) (Z : Series) : Series :=
  ∑ k : Fin L, C (B k j) * Z^k.val

def shift (α : ℂ) (d : ℕ) : Polynomial ℂ :=
  (Polynomial.X + Polynomial.C α)^d

theorem shift_degree (α : ℂ) (d : ℕ) : (shift α d).natDegree = d := by
  rw [shift,Polynomial.natDegree_pow,Polynomial.natDegree_X_add_C,mul_one]

def A (L : ℕ) (α ν : ℂ) : Mat L :=
  fun i j => (shift α j.val).coeff i.val * ν^i.val

def F (L : ℕ) (ν : ℂ) (V : Series) : Mat L :=
  fun i j => ν * coeff (2*i.val) ((X^2 * V)^j.val)

def G (L : ℕ) (R U : Series) : Mat L :=
  fun i j => coeff (2*i.val+1) (R * U^j.val)

theorem det_A (L : ℕ) (α ν : ℂ) :
    (A L α ν).det = ∏ i : Fin L, ν^i.val := by
  have hu : (A L α ν).IsUpperTriangular := by
    intro i j hij
    have lt : j.val < i.val := hij
    unfold A
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [shift_degree]),zero_mul]
  rw [Matrix.det_of_isUpperTriangular hu]
  refine prod_congr rfl fun i _ => ?_
  have hm : (shift α i.val).Monic := (Polynomial.monic_X_add_C α).pow _
  have hd := hm.leadingCoeff
  rw [Polynomial.leadingCoeff,shift_degree] at hd
  rw [A,hd,one_mul]

theorem det_F (L : ℕ) (ν : ℂ) (V : Series) (hv : constantCoeff V = ν) :
    (F L ν V).det = ν^L * ∏ i : Fin L, ν^i.val := by
  have hl : (F L ν V).IsLowerTriangular := by
    intro i j hij
    have lt : i.val < j.val := hij
    rw [F,mul_pow,←pow_mul,coeff_X_pow_mul',ite_eq_right (by omega),mul_zero]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  trans ∏ i : Fin L, ν * ν^i.val
  · refine prod_congr rfl fun i _ => ?_
    rw [F,mul_pow,←pow_mul,coeff_X_pow_mul',ite_eq_left le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply,map_pow,hv]
  · rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem shift_power (α ν : ℂ) (U : Series) (j : Fin L) :
    (C ν * U + C α)^j.val = col (A L α ν) j U := by
  have h := Polynomial.aeval_eq_sum_range'
    (show (shift α j.val).natDegree < L by rw [shift_degree]; exact j.isLt) (C ν * U)
  rw [← Fin.sum_univ_eq_sum_range] at h
  conv_lhs at h =>
    rw [shift,map_pow,map_add,Polynomial.aeval_X,Polynomial.aeval_C]
  refine h.trans ?_
  unfold col A
  apply sum_congr rfl
  intro k _
  rw [Algebra.smul_def,mul_pow,←mul_assoc]
  change C _ * (C ν)^_ * _ = _
  rw [←map_pow,←map_mul]

theorem shift_col (α ν : ℂ) (U : Series) (B : Mat L) (j : Fin L) :
    col B j (C ν * U + C α) = col (A L α ν * B) j U := by
  unfold col
  simp_rw [shift_power α ν U, col, Matrix.mul_apply, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [map_mul]
  ring

end XXZ.Step65.Odd
