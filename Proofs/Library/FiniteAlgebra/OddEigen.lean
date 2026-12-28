import XXZ.PhaseThreeOddDegree
import XXZ.PhaseThreeOddProduct
import XXZ.PhaseThreePrimitiveTQTransfer

/-! Reduction of the actual polynomial matrix (3) to the scalar series
on the simultaneous eigenlines of the coefficient matrices. -/
noncomputable section
open PowerSeries Finset
namespace XXZ.Step65.Series
open Step33 Step37 Step61.Fixed.Comparison
variable {n : ℕ}

def eval (x : ℂ) : R →+* ℂ := Polynomial.eval₂RingHom (algebraMap ℚ ℂ) x

def matrix (n : ℕ) : Matrix (Fin (2*n) × Word n) (Fin (2*n) × Word n) R :=
  fun a b => G n a.1 b.1 a.2 b.2

def weight (i j k : ℕ) : R := coeff (2*i+1) (normFactor * t^k * (X*v)^j)

theorem subst_full (a b : Word n) :
    subst (transferPoly n a b) = ∑ k ∈ range (2*(2*n)+1), C (transferCoeff n k a b) * t^k := by
  unfold subst
  refine sum_subset (range_mono (Nat.succ_le_succ (transfer_degree a b))) ?_
  intro k _ hk
  rw [mem_range,not_lt] at hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero,zero_mul]

theorem linear (i j : Fin (2*n)) (a b : Word n) :
    G n i j a b = ∑ k ∈ range (2*(2*n)+1), weight i.val j.val k * transferCoeff n k a b := by
  rw [G,row,subst_full,mul_sum,sum_mul,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm normFactor, mul_assoc,coeff_C_mul,mul_comm]
  rfl

def eigenRow (n : ℕ) (x : ℂ) (e : ℕ → ℂ) : Odd.Series :=
  PowerSeries.map (eval x) normFactor *
    ∑ k ∈ range (2*(2*n)+1), C (e k) * (PowerSeries.map (eval x) t)^k

def param (x : ℂ) := PowerSeries.map (eval x) (X * v)

theorem scalar (i j : Fin (2*n)) (x : ℂ) (e : ℕ → ℂ) :
    Odd.G (2*n) (eigenRow n x e) (param x) i j =
      ∑ k ∈ range (2*(2*n)+1), eval x (weight i.val j.val k) * e k := by
  rw [Odd.G,eigenRow,mul_sum,sum_mul,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm (PowerSeries.map (eval x) normFactor),mul_assoc,coeff_C_mul,mul_comm,
    weight,←coeff_map]
  simp only [param,_root_.map_mul (PowerSeries.map (eval x)), _root_.map_pow (PowerSeries.map (eval x))]

theorem act (x : ℂ) {W : Matrix (Word n) (Word n) ℂ} {e : Word n → ℕ → ℂ}
    (h : ∀ k, (transferCoeff n k).map (eval x) * W =
      W * Matrix.diagonal (fun b => e b k)) :
    Odd.Action W ((matrix n).map (eval x))
      (fun b => Odd.G (2*n) (eigenRow n x (e b)) (param x)) := by
  intro i j a b
  simp only [Matrix.map_apply,matrix,linear,map_sum,_root_.map_mul,sum_mul,mul_assoc]
  rw [sum_comm,scalar,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [←mul_sum]
  have hk := congrFun (congrFun (h k) a) b
  rw [Matrix.mul_diagonal,Matrix.mul_apply] at hk
  simp only [Matrix.map_apply] at hk
  rw [hk,mul_left_comm]

end XXZ.Step65.Series
