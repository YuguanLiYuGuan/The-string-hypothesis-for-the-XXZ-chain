import XXZ.FcFiniteMap
import XXZ.FcWeightTopCoeff
import Mathlib.Algebra.MvPolynomial.Funext

/-! Coordinate ring of (F). Finiteness over the output subalgebra is
proved for the genuine free-boundary map, including its lower weights. -/
noncomputable section
open MvPolynomial Finsupp
namespace XXZ.Step37
namespace FcExpr

variable {σ : Type*}
def commutative : FcExpr σ → MvPolynomial σ ℂ
  | .const c => C c
  | .var i => X i
  | .add p q => p.commutative + q.commutative
  | .mul p q => p.commutative * q.commutative

theorem commutative_eval (p : FcExpr σ) (x : σ → ℂ) :
    MvPolynomial.eval x p.commutative = p.eval x := by
  induction p <;> simp_all only [commutative,eval,MvPolynomial.eval_C,
    MvPolynomial.eval_X,map_add,map_mul]
end FcExpr

namespace WeightedMap
variable {σ : Type*}

def substitute (w : σ → ℕ) (x : σ → ℂ) :=
  aeval (R := ℂ) (fun i => Polynomial.X ^ w i * Polynomial.C (x i))

theorem substitute_eval (w : σ → ℕ) (x : σ → ℂ) (p : MvPolynomial σ ℂ) (t : ℂ) :
    (substitute w x p).eval t = eval (fun i => t ^ w i * x i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [substitute]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp,hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X]
    simp [substitute]
    exact Or.inl (mul_comm _ _)

theorem sub_monomial (w : σ → ℕ) (x : σ → ℂ) (d : σ →₀ ℕ) (a : ℂ) :
    substitute w x (monomial d a) =
      Polynomial.C (eval x (monomial d a)) * Polynomial.X ^ (weight w d) := by
  apply Polynomial.funext
  intro t
  simp only [substitute_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, eval_monomial, Finsupp.prod, weight_apply, Finsupp.sum,
    mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  simp only [mul_comm (w _)]
  ring

theorem sub_coeff (w : σ → ℕ) (x : σ → ℂ) (p : MvPolynomial σ ℂ) (k : ℕ) :
    (substitute w x p).coeff k = eval x (weightedHomogeneousComponent w k p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp,hq,map_add,map_add]
  | monomial d a =>
    rw [sub_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have h := isWeightedHomogeneous_monomial w d a rfl
    by_cases hk : k = weight w d
    · subst k
      rw [h.weightedHomogeneousComponent_same, ite_eq_left rfl, mul_one]
    · rw [h.weightedHomogeneousComponent_ne _ hk, map_zero, ite_eq_right hk, mul_zero]
end WeightedMap

namespace FcWronskian
variable {n : ℕ}
def coordinate (z : ℂ) (i : Index n) := (expressions n z i).commutative

theorem coordinate_eval (z : ℂ) (i : Index n) (x : Index n → ℂ) :
    eval x (coordinate z i) = mapCoeff n z x i := by
  rw [coordinate, FcExpr.commutative_eval, mapCoeff_eq]

theorem component_eval (z : ℂ) (i : Index n) (x : Index n → ℂ) (k : ℕ) :
    eval x (weightedHomogeneousComponent inputWeight k (coordinate z i)) =
      (scaledCoeff z x i).coeff k := by
  rw [← WeightedMap.sub_coeff]
  have he : WeightedMap.substitute inputWeight x (coordinate z i) = scaledCoeff z x i := by
    apply Polynomial.funext
    intro t
    rw [WeightedMap.substitute_eval, coordinate_eval, scaledCoeff_eval]
    rfl
  rw [he]

abbrev outputRing (n : ℕ) (z : ℂ) :=
  Algebra.adjoin ℂ (Set.range (coordinate (n := n) z))

theorem finite_coordinate_ring (n : ℕ) {η : ℝ} (hη : 0 < η) :
    Module.Finite (outputRing n (Complex.cosh η)) (MvPolynomial (Index n) ℂ) := by
  apply WeightedMap.finite inputWeight _ outputWeight _
  · intro i k hk
    apply MvPolynomial.funext
    intro x
    rw [component_eval, map_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((scaledCoeff_degree _ _ _).1.trans_lt hk)
  · intro x hx
    exact scaledCoeff_fiber hη x (fun i => (component_eval _ _ _ _).symm.trans (hx i))
  · intro i
    exact (Nat.sub_pos_of_lt (Sum.elim id id i).isLt).ne'
  · intro i
    exact Nat.sub_pos_of_lt (finSumFinEquiv i).isLt
end FcWronskian
end XXZ.Step37
