import XXZ.PhaseThreeOddBound

/-! Step 65 (3), formal expansion over ℚ[X]. The series variable is w;
Polynomial.X is the Hamiltonian variable 2Δ. -/
noncomputable section
open PowerSeries Finset
namespace XXZ.Step65.Series
open Step33 Step37

def half : R := Polynomial.C (1/2:ℚ)
def q : R := half * Polynomial.X
def ν : R := q^2 - 1
def D : S := 1 + C q * X
def invD : S := invOfUnit D 1
def t : S := X * invD
def v : S := D * invOfUnit (1-C ν * X^2) 1
def normFactor : S := C half * D * (1-t^2)
def subst (p : Polynomial R) : S :=
  ∑ j ∈ range (p.natDegree+1), C (p.coeff j) * t^j

variable {n : ℕ}

def row (a b : Word n) : S := normFactor * subst (transferPoly n a b)
def G (n : ℕ) (i j : Fin (2*n)) (a b : Word n) : R :=
  coeff (2*i.val+1) (row a b * (X*v)^j.val)

theorem half_degree : half.natDegree ≤ 0 := by simp [half]

theorem q_degree : q.natDegree ≤ 1 :=
  (Polynomial.natDegree_mul_le ..).trans (by simp [half])

theorem D_bound : Bounded D :=
  Bounded.one.add (by simpa using Bounded.monomial q_degree)

theorem v_bound : Bounded v := by
  have h : ν.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ (by simp))
    rw [Polynomial.natDegree_pow]
    have := q_degree
    omega
  exact D_bound.mul (Bounded.one.sub (Bounded.monomial h)).inv

theorem t_bound : Bounded t := by
  have h : Bounded X := by
    simpa using Bounded.monomial (p:=(1:R)) (n:=1) (by simp)
  exact h.mul D_bound.inv

theorem row_bound (a b : Word n) : Bounded (row a b) := by
  have h : Bounded (C half) := by simpa using Bounded.monomial half_degree
  exact ((h.mul D_bound).mul (Bounded.one.sub (t_bound.pow 2))).mul
    (Bounded.subst (transferPoly n a b) (fun j => transferCoeff_natDegree_le n j a b) D_bound.inv)

theorem param_eq : D * t = X := by
  have hd : D * invD = 1 := mul_invOfUnit D 1 (by simp [D])
  rw [t,mul_left_comm,hd,mul_one]

theorem u_eq : (1-C ν * X^2)*(X*v) = X*D := by
  rw [v,mul_left_comm,mul_left_comm (1-C ν * X^2),
    mul_invOfUnit _ _ (by simp), mul_one]

theorem half_eq : (2:R) * half = 1 := by
  unfold half
  rw [←Polynomial.C_ofNat,←map_mul]
  norm_num

theorem norm_eq :
    (2-C Polynomial.X*t) * normFactor = 1-t^2 := by
  have hq : 2*q = Polynomial.X := by rw [q,←mul_assoc,half_eq,one_mul]
  have e : (2-C Polynomial.X*t)*D = 2 := by
    rw [sub_mul,mul_assoc,mul_comm t,param_eq, D,←hq,map_mul,map_ofNat]
    ring
  rw [normFactor,←mul_assoc, mul_left_comm (2-C Polynomial.X*t),e,
    mul_comm _ 2,←map_ofNat C,←map_mul,half_eq,map_one,one_mul]

end XXZ.Step65.Series
