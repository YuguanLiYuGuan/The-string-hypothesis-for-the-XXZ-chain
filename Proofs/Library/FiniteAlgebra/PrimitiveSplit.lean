import XXZ.PhaseThreePrimitiveBound
import TauCeti.LinearAlgebra.Submodule.Primitive

/-! Step 60, values §1. Saturation gives a polynomial projection onto
the order. The corresponding coordinate functionals specialize at every
rational value of X. This is the same splitting as in ArithmeticTrace. -/

noncomputable section
open Polynomial Matrix Filter
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37

variable {n : ℕ}

abbrev Form (n : ℕ) :=
  Matrix (Word n) (Word n) ℚ[X] →ₗ[ℚ[X]] ℚ[X]

theorem exists_coordinates (a : OrderBasis n) :
    ∃ p : Word n → Form n, ∀ i j, p i (matrices a j) = if j = i then 1 else 0 := by
  obtain ⟨T,hT⟩ := (order n).exists_isCompl_iff_isTorsionFree_quotient.mpr
    ((order n).isTorsionFree_quotient_of_smul_mem
      fun q z hq => grm_saturated (jointAlgebra n) q hq z)
  let P := (order n).projectionOnto T hT
  refine ⟨fun i => (a.coord i).comp P, fun i j => ?_⟩
  simp [P, matrices, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

def value (x : ℚ) (a : OrderBasis n) (i : Word n) :=
  (matrices a i).map (Polynomial.eval x)

def test (q : ℚ) (B : Family n) (i : Word n) :=
  (B i).map fun P => (P.map (Int.castRingHom ℚ)).eval q

def InSpan (a : OrderBasis n) (B : Family n) : Prop :=
  ∀ᶠ q : ℚ in cofinite, ∀ j, test q B j ∈
    Submodule.span ℚ (Set.range (value (q+q⁻¹) a))

def coeffAt (x : ℚ) (p : Form n) (M : Matrix (Word n) (Word n) ℚ) :=
  ∑ i, ∑ j, M i j * (p (Matrix.single i j 1)).eval x

theorem coeffAt_value (x : ℚ) (p : Form n) (a : OrderBasis n) (k : Word n) :
    coeffAt x p (value x a k) = (p (matrices a k)).eval x := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single (matrices a k)]
  simp only [map_sum, eval_finsetSum, coeffAt, value, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← eval_mul, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem coeffAt_span (x : ℚ) {p : Word n → Form n} {a : OrderBasis n}
    (hp : ∀ i j, p i (matrices a j) = if j = i then 1 else 0)
    {M : Matrix (Word n) (Word n) ℚ}
    (hM : M ∈ Submodule.span ℚ (Set.range (value x a))) :
    ∑ i, coeffAt x (p i) M • value x a i = M := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hM
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun b : ℚ => b • value x a i)
  calc
    _ = ∑ j, c j * coeffAt x (p i) (value x a j) := by
      simp only [coeffAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = c i := by simp [coeffAt_value, hp, apply_ite]

end XXZ.Step61.Fixed.Comparison
