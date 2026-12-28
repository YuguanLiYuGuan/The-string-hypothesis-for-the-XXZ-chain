import XXZ.PhaseThreeCenter

/-! Relate the centre map to Mathlib's ordinary polynomial Wronskian. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Auxiliary
variable {p b : ℕ}

def pack (n : ℕ) (v : Seq) : ℂ[X] := ∑ i ∈ range (n+1), C (v i) * X^i

theorem coeff_pack (n : ℕ) (v : Seq) (hv : ∀ i, n < i → v i = 0) (i : ℕ) :
    (pack n v).coeff i = v i := by
  by_cases h : i ≤ n
  · simp [pack,finsetSum_coeff,coeff_C_mul,coeff_X_pow,h]
  · simp [pack,finsetSum_coeff,coeff_C_mul,coeff_X_pow,h,hv i (lt_of_not_ge h)]

def first (x : Idx p b → ℂ) := pack p fun i => MvPolynomial.eval x (P p b i)
def second (c : ℕ → ℕ → ℂ) (x : Idx p b → ℂ) :=
  pack b fun i => MvPolynomial.eval x (S p b (leadS c p b) i)
def scalar (x : Idx p b → ℂ) := MvPolynomial.eval x (A p b)

theorem first_coeff (x : Idx p b → ℂ) (i : ℕ) :
    (first x).coeff i = MvPolynomial.eval x (P p b i) :=
  coeff_pack _ _ (fun j h => by simp [P,h.not_ge,h.ne',show ¬j<p by omega]) _

theorem second_coeff (c : ℕ → ℕ → ℂ) (x : Idx p b → ℂ) (i : ℕ) :
    (second c x).coeff i = MvPolynomial.eval x (S p b (leadS c p b) i) :=
  coeff_pack _ _ (fun j h => by simp [S,show ¬j<b by omega,h.ne']) _

theorem mul_range (P Q : ℂ[X]) (k : ℕ) :
    (P*Q).coeff k = ∑ i ∈ range (k+1), P.coeff i * Q.coeff (k-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * Q.coeff j) k]

theorem log_deriv_coeff (P : ℂ[X]) (i : ℕ) :
    (X * derivative P).coeff i = P.coeff i * i := by
  cases i with
  | zero => simp
  | succ j => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

def centerPolynomial (x : Idx p b → ℂ) : ℂ[X] :=
  C (scalar x) * first x ^ 2 - X * wronskian (first x) (second ordinary x)

theorem wronskian_coeff (P S : ℂ[X]) (k : ℕ) :
    (-X * wronskian P S).coeff k = mixed ordinary S.coeff P.coeff k := by
  rw [show -X * wronskian P S = S * (X * derivative P) - (X * derivative S) * P by
        unfold wronskian; ring, coeff_sub,mul_range,mul_range,← sum_sub_distrib]
  unfold mixed
  refine sum_congr rfl fun i _ => ?_
  rw [log_deriv_coeff,log_deriv_coeff]
  unfold ordinary
  ring

theorem centerPolynomial_coeff (x : Idx p b → ℂ) (l : ℕ) :
    (centerPolynomial x).coeff l = MvPolynomial.eval x (top (fun _ _ => 1) ordinary p b l) := by
  rw [centerPolynomial,sub_eq_add_neg,← neg_mul,coeff_add,wronskian_coeff,
    coeff_C_mul,sq,mul_range,top_eval]
  simp only [mixed,first_coeff,second_coeff,scalar,one_mul]

theorem centerPolynomial_low (x : Idx p b → ℂ) (i : Idx p b) :
    (centerPolynomial x).coeff (eqIndex i) = MvPolynomial.eval x (center i) :=
  centerPolynomial_coeff x _

end XXZ.Step61.Auxiliary

