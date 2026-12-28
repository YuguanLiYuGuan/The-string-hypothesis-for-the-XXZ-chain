import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import XXZ.PhaseThreeFreeSpecializes
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Centre equations for simple roots in the open XXZ chain

Frozen step 93B, §§7.3 and 8.4. We use the two rectangular products
A C = E Kᵀ and A E = E (1 + X Kᵀ). They give the two expressions for
B directly when the matrices are square. We do not divide by det K.
-/

noncomputable section
open Finset Matrix

namespace XXZ.Paper93B.Centre

variable {ι : Type} {k : ℕ}

/-- The difference-denominator matrix, with arbitrary row set. -/
def C (z : ι → ℂ) (x : Fin k → ℂ) : Matrix ι (Fin k) ℂ :=
  Matrix.of fun i a => (z i - x a)⁻¹

/-- The external input is the specialization to ℂ of
    Matrix.det_cauchySubMatrix_ne_zero (Google DeepMind, formal-papers,
    commit 6fbdced1be1cb1154052f19f5ca64052e32dc819,
    PaperLib/LinearAlgebra/Determinant/Cauchy.lean, lines 384–387).
    It is passed as an argument, since that file is outside our pinned import closure. -/
def CauchyNonzero : Prop :=
  ∀ {n : ℕ} {z x : Fin n → ℂ}, (∀ i a, z i - x a ≠ 0) →
    Function.Injective z → Function.Injective x → (C z x).det ≠ 0

/-- The simple-root expression for the node variables. -/
def u (z : ι → ℂ) (x : Fin k → ℂ) (i : ι) : ℂ :=
  ∑ a, z i * C z x i a

/-- Entry rᵢⱼ. Its diagonal is zero by the convention for inversion at zero. -/
def r (z : ι → ℂ) (i j : ι) : ℂ := z i * (z i - z j)⁻¹

variable [Fintype ι] [DecidableEq ι]

def E (z : ι → ℂ) (x : Fin k → ℂ) : Matrix ι (Fin k) ℂ :=
  diagonal z * C z x

/-- A = dG − diag(u), also the matrix defining B if the nodes are restricted. -/
def A (z w : ι → ℂ) : Matrix ι ι ℂ :=
  diagonal (fun i => w i - ∑ j, r z i j) + Matrix.of (r z)

/-- Mixed matrix of §8.4. With both arguments equal, this is the Jacobian. -/
def M (z w v : ι → ℂ) : Matrix ι ι ℂ := A z (w + v)

/-- Transpose of K in the proof of Lemma 8.4. -/
def KT (z : ι → ℂ) (x : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  diagonal (fun a => (∑ i, C z x i a) + ∑ b, (x a - x b)⁻¹) +
    Matrix.of fun a b => (x a - x b)⁻¹

/-- Residual in §7.3 with the logarithmic derivative of f expanded over its roots. -/
def residual (z : ι → ℂ) (x : Fin k → ℂ) (a : Fin k) : ℂ :=
  (∑ i, (x a - z i)⁻¹) - (x a)⁻¹ - 2 * ∑ b, (x a - x b)⁻¹

def G (z w : ι → ℂ) (i : ι) : ℂ :=
  w i ^ 2 - ∑ j, r z i j * (w i - w j)

theorem A_mul_apply (z w : ι → ℂ) (V : Matrix ι (Fin k) ℂ) (i : ι) (a : Fin k) :
    (A z w * V) i a =
      w i * V i a + ∑ j, r z i j * (V j a - V i a) := by
  rw [A, Matrix.add_mul, Matrix.add_apply, diagonal_mul, sub_mul,
    Matrix.mul_apply, Finset.sum_mul]
  simp only [of_apply, mul_sub, sum_sub_distrib]
  ring

private theorem node_sum {z : ι → ℂ} {x : Fin k → ℂ}
    (hz : Function.Injective z) (hd : ∀ i a, z i - x a ≠ 0)
    (i : ι) (a : Fin k) :
    (∑ j, r z i j * (C z x j a - C z x i a)) =
      z i * C z x i a * (∑ j, C z x j a) - z i * C z x i a * C z x i a := by
  rw [Finset.mul_sum, ← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [sub_self, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := sub_ne_zero.mpr (hz.ne (Finset.mem_erase.mp hj).1.symm)
  have hi := hd i a
  have hj' := hd j a
  simp only [r, C, of_apply]
  field_simp
  <;> ring

private theorem root_sum {z : ι → ℂ} {x : Fin k → ℂ}
    (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
    (i : ι) (a : Fin k) :
    u z x i * C z x i a = z i * C z x i a * C z x i a +
      z i * ∑ b, (C z x i a - C z x i b) * (x a - x b)⁻¹ := by
  rw [u, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    Finset.mul_sum]
  congr 1
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp only [sub_self, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h := sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hb).1.symm)
  have ha := hd i a
  have hb' := hd i b
  simp only [C, of_apply]
  field_simp
  <;> ring

theorem A_mul_C {z : ι → ℂ} {x : Fin k → ℂ}
    (hz : Function.Injective z) (hx : Function.Injective x)
    (hd : ∀ i a, z i - x a ≠ 0) :
    A z (u z x) * C z x = E z x * KT z x := by
  ext i a
  rw [A_mul_apply, node_sum hz hd, root_sum hx hd, KT, Matrix.mul_add,
    Matrix.add_apply, mul_diagonal, Matrix.mul_apply]
  have hn : ∀ b, (x b - x a)⁻¹ = -(x a - x b)⁻¹ := by
    intro b
    rw [neg_inv, neg_sub]
  simp only [E, diagonal_mul, of_apply, hn, mul_neg, sub_mul, sum_sub_distrib,
    sum_neg_distrib, ← Finset.mul_sum, mul_assoc]
  ring

private def ones (ι κ : Type) : Matrix ι κ ℂ := Matrix.of fun _ _ => 1

private theorem E_eq {z : ι → ℂ} {x : Fin k → ℂ} (hd : ∀ i a, z i - x a ≠ 0) :
    E z x = ones ι (Fin k) + C z x * diagonal x := by
  ext i a
  have h := hd i a
  simp only [E, diagonal_mul, Matrix.add_apply, ones, of_apply, mul_diagonal, C]
  field_simp
  <;> ring

private theorem A_mul_ones (z : ι → ℂ) (x : Fin k → ℂ) :
    A z (u z x) * ones ι (Fin k) = E z x * ones (Fin k) (Fin k) := by
  ext i a
  rw [A_mul_apply, Matrix.mul_apply]
  simp [u, E, ones]

private theorem KT_comm {z : ι → ℂ} {x : Fin k → ℂ} (hx : Function.Injective x) :
    ones (Fin k) (Fin k) + KT z x * diagonal x = 1 + diagonal x * KT z x := by
  ext a b
  rw [Matrix.add_apply, Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.one_apply]
  by_cases h : a = b
  · subst b
    simp [ones, mul_comm]
  · have hab := sub_ne_zero.mpr (hx.ne h)
    simp only [if_neg h, ones, of_apply, KT, Matrix.add_apply, diagonal_apply_ne _ h,
      zero_add]
    field_simp
    <;> ring

theorem A_mul_E {z : ι → ℂ} {x : Fin k → ℂ}
    (hz : Function.Injective z) (hx : Function.Injective x)
    (hd : ∀ i a, z i - x a ≠ 0) :
    A z (u z x) * E z x = E z x * (1 + diagonal x * KT z x) := by
  conv_lhs => rw [E_eq hd]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, A_mul_C hz hx hd, A_mul_ones,
    Matrix.mul_assoc, ← Matrix.mul_add, KT_comm hx]

private theorem KT_residual {z : ι → ℂ} {x : Fin k → ℂ} (hx0 : ∀ a, x a ≠ 0)
    (a : Fin k) :
    ((1 + diagonal x * KT z x) *ᵥ (fun _ => 1)) a = -x a * residual z x a := by
  have hs : ∑ i, C z x i a = -(∑ i, (x a - z i)⁻¹) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by simp only [C, of_apply, neg_inv, neg_sub]
  rw [mulVec_apply_eq_sum]
  simp only [Matrix.add_apply, Matrix.one_apply, diagonal_mul, KT, diagonal_apply, of_apply,
    mul_one, sum_add_distrib, ← Finset.mul_sum, hs, residual]
  simp only [Finset.sum_ite_eq, mem_univ, if_true]
  have h := hx0 a
  field_simp
  <;> ring

theorem G_eq_A_mulVec (z w : ι → ℂ) : G z w = A z w *ᵥ w := by
  funext i
  simp only [G, A, mulVec_apply_eq_sum, Matrix.add_apply, diagonal_apply, of_apply,
    add_mul, ite_mul, zero_mul, sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true,
    mul_sub, sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- §7.3, the quadratic equations at a simple-root solution of the residual equations.
    Neither a determinant hypothesis nor an assumption on the relative sizes is needed. -/
theorem G_zero {z : ι → ℂ} {x : Fin k → ℂ}
    (hz : Function.Injective z) (hx : Function.Injective x)
    (hd : ∀ i a, z i - x a ≠ 0) (hx0 : ∀ a, x a ≠ 0)
    (hr : ∀ a, residual z x a = 0) :
    G z (u z x) = 0 := by
  have hu : u z x = E z x *ᵥ (fun _ => 1) := by
    funext i
    simp [u, E, mulVec_apply_eq_sum]
  have h : (1 + diagonal x * KT z x) *ᵥ (fun _ => 1) = 0 := by
    funext a
    rw [KT_residual hx0, hr, mul_zero]
    rfl
  rw [G_eq_A_mulVec]
  calc
    _ = A z (u z x) *ᵥ E z x *ᵥ (fun _ => 1) := congrArg _ hu
    _ = 0 := by
      rw [mulVec_mulVec, A_mul_E hz hx hd, ← mulVec_mulVec, h, mulVec_zero]

private theorem det_product_rows (e : Fin k ≃ ι) (D : Matrix ι ι ℂ)
    (M : Matrix ι (Fin k) ℂ) :
    ((D * M).submatrix e id).det = D.det * (M.submatrix e id).det := by
  rw [← Matrix.submatrix_mul_equiv D M e e id, det_mul, det_submatrix_equiv_self]

private theorem det_product_cols (e : Fin k ≃ ι) (M : Matrix ι (Fin k) ℂ)
    (D : Matrix (Fin k) (Fin k) ℂ) :
    ((M * D).submatrix e id).det = (M.submatrix e id).det * D.det := by
  rw [Matrix.submatrix_mul M D e id id Function.bijective_id, submatrix_id_id, det_mul]

/-- Both expressions for B in §8.4, on any group of k nodes. -/
theorem det_A {z : ι → ℂ} {x : Fin k → ℂ} (hc : CauchyNonzero)
    (e : Fin k ≃ ι) (hz : Function.Injective z) (hx : Function.Injective x)
    (hd : ∀ i a, z i - x a ≠ 0) (hz0 : ∀ i, z i ≠ 0) :
    (A z (u z x)).det = (∏ i, z i) * (KT z x).det ∧
    (A z (u z x)).det = (1 + diagonal x * KT z x).det := by
  have hn : ((C z x).submatrix e id).det ≠ 0 :=
    hc (z := z ∘ e) (x := x) (fun i a => hd (e i) a) (hz.comp e.injective) hx
  have he : ((E z x).submatrix e id).det =
      (∏ i, z i) * ((C z x).submatrix e id).det := by
    rw [E, det_product_rows, det_diagonal]
  have he' : ((E z x).submatrix e id).det ≠ 0 := by
    rw [he]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hz0 i) hn
  constructor
  · apply mul_right_cancel₀ hn
    rw [← det_product_rows, A_mul_C hz hx hd, det_product_cols, he]
    ring
  · apply mul_right_cancel₀ he'
    rw [← det_product_rows, A_mul_E hz hx hd, det_product_cols, mul_comm]

/-- Determinant on the subset I, using its subtype as index set. -/
def B (z w : ι → ℂ) (I : Finset ι) : ℂ :=
  (A (fun i : I => z i) (fun i : I => w i)).det

/-- Product of nodes in I. -/
def L (z : ι → ℂ) (I : Finset ι) : ℂ := ∏ i ∈ I, z i

/-- The constant coefficient of ∏ₐ(t − xₐ). -/
def P0 (x : Fin k → ℂ) : ℂ := ∏ a, -x a

/-- Kᵀ for a subset of the nodes. -/
def KTOn (z : ι → ℂ) (x : Fin k → ℂ) (I : Finset ι) :=
  KT (fun i : I => z i) x

theorem det_B {z : ι → ℂ} {x : Fin k → ℂ} (hc : CauchyNonzero)
    {I : Finset ι} (hI : I.card = k) (hz : Function.Injective z)
    (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0) (hz0 : ∀ i, z i ≠ 0) :
    B z (u z x) I = L z I * (KTOn z x I).det ∧
    B z (u z x) I = (1 + diagonal x * KTOn z x I).det := by
  let e : Fin k ≃ I := Fintype.equivOfCardEq (by simp [hI])
  have h := det_A (z := fun i : I => z i) hc e
    (hz.comp Subtype.val_injective) hx (fun i a => hd i a) (fun i => hz0 i)
  rw [Finset.prod_coe_sort I z] at h
  exact h

theorem KT_complement {z : ι → ℂ} {x : Fin k → ℂ}
    (hx0 : ∀ a, x a ≠ 0) (hr : ∀ a, residual z x a = 0) (I : Finset ι) :
    1 + diagonal x * KTOn z x Iᶜ = diagonal (fun a => -x a) * (KTOn z x I)ᵀ := by
  ext a b
  rw [Matrix.add_apply, Matrix.one_apply, diagonal_mul, diagonal_mul, transpose_apply]
  by_cases hab : a = b
  · subst b
    have hs : (∑ i, (x a - z i)⁻¹) =
        -((∑ i ∈ I, C z x i a) + ∑ i ∈ Iᶜ, C z x i a) := by
      rw [sum_add_sum_compl, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by simp only [C, of_apply, neg_inv, neg_sub]
    have h := hr a
    rw [residual, hs] at h
    simp only [if_true, KTOn, KT, Matrix.add_apply, diagonal_apply_eq, of_apply,
      sub_self, _root_.inv_zero, add_zero]
    change 1 + x a * ((∑ i : ↥(Iᶜ), C z x i a) + ∑ c, (x a - x c)⁻¹) =
      -x a * ((∑ i : I, C z x i a) + ∑ c, (x a - x c)⁻¹)
    rw [Finset.sum_coe_sort Iᶜ (fun i => C z x i a),
      Finset.sum_coe_sort I (fun i => C z x i a)]
    linear_combination -x a * h - mul_inv_cancel₀ (hx0 a)
  · simp only [if_neg hab, KTOn, KT, Matrix.add_apply, diagonal_apply_ne _ hab,
      diagonal_apply_ne _ (Ne.symm hab), of_apply, zero_add]
    rw [show (x b - x a)⁻¹ = -(x a - x b)⁻¹ by rw [neg_inv, neg_sub]]
    ring

/-- §8.4, eq:lim-complement for simple roots disjoint from the nodes.
    This holds for arbitrary complex nodes and does not require det K ≠ 0. -/
theorem B_complement {z : ι → ℂ} {x : Fin k → ℂ} (hc : CauchyNonzero)
    (hn : Fintype.card ι = 2 * k) (hz : Function.Injective z)
    (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
    (hz0 : ∀ i, z i ≠ 0) (hx0 : ∀ a, x a ≠ 0)
    (hr : ∀ a, residual z x a = 0) {I : Finset ι} (hI : I.card = k) :
    B z (u z x) Iᶜ = P0 x * B z (u z x) I / L z I := by
  have hJ : Iᶜ.card = k := by rw [Finset.card_compl, hn, hI, two_mul, Nat.add_sub_cancel]
  have hL : L z I ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hz0 i
  rw [(det_B hc hJ hz hx hd hz0).2, KT_complement hx0 hr, det_mul,
    det_diagonal, det_transpose, (det_B hc hI hz hx hd hz0).1, P0]
  field_simp

end XXZ.Paper93B.Centre
end

/-!
# The centre equation at all preimages with distinct nodes

Frozen step 93B, §7.3. The polynomial divisibility below avoids any
division by P at a node, even if P has a multiple root there. Only the
simple zeros of f are used for interpolation.
-/

noncomputable section
open Finset Polynomial Lagrange Matrix

namespace XXZ.Paper93B.Centre

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

def centre (P S : ℂ[X]) : ℂ[X] :=
  P ^ 2 + X * (derivative P * S - P * derivative S)

def g (P S : ℂ[X]) : ℂ[X] :=
  -(X ^ 2) * (derivative P * derivative (derivative S) -
    derivative (derivative P) * derivative S) + 2 * X * derivative P ^ 2 -
    P * derivative P - X * P * derivative (derivative P)

def weightAt (z : ι → ℂ) (T : ℂ[X]) (i : ι) : ℂ :=
  T.eval (z i) / (derivative (nodal univ z)).eval (z i)

def nodeValues (z : ι → ℂ) (P S : ℂ[X]) := weightAt z (g P S)

private def euler (P : ℂ[X]) := X * derivative P
private def a (P : ℂ[X]) := derivative (euler P)
private def b (P S : ℂ[X]) := 2 * derivative P - a S

private theorem derivative_centre (P S : ℂ[X]) :
    derivative (centre P S) = a P * S + P * b P S := by
  simp only [centre, a, b, euler, pow_two, derivative_add, derivative_mul,
    derivative_sub, derivative_X]
  ring

private theorem g_factor (P S : ℂ[X]) :
    g P S = a P * (euler S - P) + euler P * b P S := by
  simp only [g, b, a, euler, derivative_mul, derivative_X]
  ring

private theorem derivative_g (P S : ℂ[X]) :
    derivative (g P S) =
      derivative (a P) * (euler S - P) + a P * derivative P + euler P * derivative (b P S) := by
  rw [g_factor, derivative_add, derivative_mul, derivative_mul, derivative_sub]
  change derivative (a P) * (euler S - P) + a P * (a S - derivative P) +
    (a P * b P S + euler P * derivative (b P S)) = _
  unfold b
  ring

/-- Polynomial form of the differential equation of §7.3. -/
theorem centre_ode (P S : ℂ[X]) :
    X * centre P S * derivative (derivative P) +
      (centre P S - X * derivative (centre P S)) * derivative P + g P S * P = 0 := by
  rw [derivative_centre, g_factor]
  simp only [centre, b, a, euler, derivative_mul, derivative_X]
  ring

/-- Divisibility needed for the quadratic equations, with no coprimality assumption. -/
theorem centre_dvd (P S : ℂ[X]) :
    centre P S ∣ g P S ^ 2 + X * (derivative (centre P S) * derivative (g P S) -
      derivative (derivative (centre P S)) * g P S) := by
  refine ⟨(X * derivative (b P S) + a P) * a P - X * b P S * derivative (a P), ?_⟩
  rw [derivative_centre, derivative_g, derivative_add, derivative_mul,
    derivative_mul, g_factor]
  unfold centre euler
  ring

private theorem euler_degree (P : ℂ[X]) : (euler P).natDegree ≤ P.natDegree := by
  by_cases h : derivative P = 0
  · simp [euler, h]
  rw [euler, natDegree_X_mul h]
  have hp : P ≠ 0 := by
    intro he
    simp [he] at h
  have h' := degree_derivative_lt hp
  rw [degree_eq_natDegree h, degree_eq_natDegree hp] at h'
  exact Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp h')

theorem g_degree {P S : ℂ[X]} (hk : 0 < k)
    (hp : P.natDegree ≤ k) (hs : S.natDegree ≤ k) :
    (g P S).natDegree < 2 * k := by
  have ha : ∀ T : ℂ[X], T.natDegree ≤ k → (a T).natDegree ≤ k - 1 :=
    fun T h => (natDegree_derivative_le _).trans
      (Nat.sub_le_sub_right ((euler_degree T).trans h) 1)
  have hb : (b P S).natDegree ≤ k - 1 := by
    refine (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans ?_) (ha S hs))
    rw [natDegree_ofNat, zero_add]
    exact (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hp 1)
  have h₁ := Nat.add_le_add (ha P hp)
    ((natDegree_sub_le (euler S) P).trans (max_le ((euler_degree S).trans hs) hp))
  have h₂ := Nat.add_le_add ((euler_degree P).trans hp) hb
  rw [g_factor]
  refine lt_of_le_of_lt (natDegree_add_le ..) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (natDegree_mul_le.trans h₁) (by omega)
  · exact lt_of_le_of_lt (natDegree_mul_le.trans h₂) (by omega)

theorem derivative_node_ne {z : ι → ℂ} (hz : Function.Injective z) (i : ι) :
    (derivative (nodal univ z)).eval (z i) ≠ 0 := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i)]
  exact eval_nodal_not_at_node fun j hj => hz.ne (mem_erase.mp hj).1.symm

private theorem erase_derivative_self {z : ι → ℂ} (hz : Function.Injective z) (i : ι) :
    (derivative (nodal (univ.erase i) z)).eval (z i) =
      (derivative (nodal univ z)).eval (z i) * ∑ j, (z i - z j)⁻¹ := by
  have hn := derivative_node_ne hz i
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i)] at hn ⊢
  have h := XXZ.Step60.Free.nodal_log hn
  rw [sum_erase_eq_sub (mem_univ i), sub_self, _root_.inv_zero, sub_zero] at h
  exact (div_eq_iff hn).mp h |>.trans (mul_comm _ _)

private theorem erase_derivative_other {z : ι → ℂ} (hz : Function.Injective z)
    {i j : ι} (hij : i ≠ j) :
    (derivative (nodal (univ.erase j) z)).eval (z i) =
      (derivative (nodal univ z)).eval (z i) * (z i - z j)⁻¹ := by
  rw [nodal_eq_mul_nodal_erase (v := z) (mem_univ j), derivative_mul,
    derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    eval_nodal_at_node (mem_erase.mpr ⟨hij, mem_univ _⟩), zero_add]
  have h := sub_ne_zero.mpr (hz.ne hij)
  field_simp

theorem second_derivative_node {z : ι → ℂ} (hz : Function.Injective z) (i : ι) :
    (derivative (derivative (nodal univ z))).eval (z i) =
      2 * (derivative (nodal univ z)).eval (z i) * ∑ j, (z i - z j)⁻¹ := by
  rw [mul_assoc, ← erase_derivative_self hz i]
  rw [nodal_eq_mul_nodal_erase (v := z) (mem_univ i)]
  simp only [derivative_mul, derivative_X_sub_C, one_mul, derivative_add, eval_add,
    eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, two_mul]

private theorem expansion {z : ι → ℂ} {T : ℂ[X]} (hz : Function.Injective z)
    (hg : T.degree < (univ : Finset ι).card) :
    T = ∑ i, Polynomial.C (weightAt z T i) * nodal (univ.erase i) z := by
  refine (Lagrange.eq_interpolate (v := z) hz.injOn hg).trans ?_
  rw [interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
  refine sum_congr rfl fun i hi => ?_
  rw [← nodal_erase_eq_nodal_div hi, nodalWeight_eq_eval_derivative_nodal hi,
    weightAt, div_eq_mul_inv, map_mul]
  ring

private theorem derivative_at_node {z : ι → ℂ} {T : ℂ[X]} (hz : Function.Injective z)
    (hg : T.degree < (univ : Finset ι).card) (i : ι) :
    (derivative T).eval (z i) =
      (derivative (nodal univ z)).eval (z i) *
      (weightAt z T i * (∑ j, (z i - z j)⁻¹) +
        ∑ j, weightAt z T j * (z i - z j)⁻¹) := by
  conv_lhs => rw [expansion hz hg, map_sum, eval_finsetSum]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
  rw [← add_sum_erase _ _ (mem_univ i), erase_derivative_self hz i, mul_add]
  congr 1
  · ring
  · conv_rhs => rw [← add_sum_erase _ _ (mem_univ i)]
    rw [sub_self, _root_.inv_zero, mul_zero, zero_add, Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [erase_derivative_other hz (mem_erase.mp hj).1.symm]
    ring

/-- The first assertion of Lemma 7.3, including preimages with P(zᵢ) = 0.
    No separation of x-roots and no information about the fibre length is used. -/
theorem G_nodeValues_zero {z : ι → ℂ} {P S : ℂ[X]} (hn : Fintype.card ι = 2 * k)
    (hz : Function.Injective z) (hp : P.natDegree ≤ k) (hs : S.natDegree ≤ k)
    (hf : centre P S = nodal univ z) :
    G z (nodeValues z P S) = 0 := by
  funext i
  have hk : 0 < k := by
    have h := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
    omega
  have hg : (g P S).degree < (univ : Finset ι).card := by
    rw [card_univ, hn]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (g_degree hk hp hs))
  have hnz := derivative_node_ne hz i
  have hgi : (g P S).eval (z i) =
      nodeValues z P S i * (derivative (nodal univ z)).eval (z i) :=
    (div_mul_cancel₀ _ hnz).symm
  obtain ⟨Q, hQ⟩ := centre_dvd P S
  have he := congrArg (Polynomial.eval (z i)) hQ
  rw [hf] at he
  simp only [eval_add, eval_pow, eval_mul, eval_X, eval_sub, eval_nodal_at_node (mem_univ i),
    zero_mul, second_derivative_node hz i, derivative_at_node hz hg i, hgi] at he
  apply mul_right_cancel₀ (pow_ne_zero 2 hnz)
  rw [Pi.zero_apply, zero_mul, ← he]
  have hh : ∀ j, r z i j * (nodeValues z P S i - nodeValues z P S j) =
      z i * nodeValues z P S i * (z i - z j)⁻¹ -
      z i * (nodeValues z P S j * (z i - z j)⁻¹) := by
    intro j
    unfold r
    ring
  rw [G]
  simp only [hh, sum_sub_distrib, ← Finset.mul_sum]
  unfold nodeValues
  ring

/-- Identification of the variables at nodes away from the roots of P. -/
theorem nodeValues_eq_u {z : ι → ℂ} {x : Fin k → ℂ} {S : ℂ[X]}
    (hz : Function.Injective z) (hd : ∀ i a, z i - x a ≠ 0)
    (hf : centre (nodal univ x) S = nodal univ z) :
    nodeValues z (nodal univ x) S = u z x := by
  funext i
  have hp : (nodal univ x).eval (z i) ≠ 0 :=
    eval_nodal_not_at_node fun a _ => sub_ne_zero.mp (hd i a)
  have he := congrArg (Polynomial.eval (z i)) (centre_ode (nodal univ x) S)
  rw [hf] at he
  simp only [eval_mul, eval_add, eval_X, eval_sub, eval_nodal_at_node (mem_univ i),
    eval_zero, zero_mul, mul_zero, zero_add] at he
  rw [nodeValues, weightAt, u]
  simp only [Centre.C, Matrix.of_apply, ← Finset.mul_sum, ← XXZ.Step60.Free.nodal_log hp]
  have hnz := derivative_node_ne hz i
  field_simp
  <;> linear_combination he

/-- The residual equations follow from the centre equation. -/
theorem residual_zero {z : ι → ℂ} {x : Fin k → ℂ} {S : ℂ[X]}
    (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
    (hx0 : ∀ a, x a ≠ 0) (hf : centre (nodal univ x) S = nodal univ z) (a : Fin k) :
    residual z x a = 0 := by
  have hf0 : (nodal univ z).eval (x a) ≠ 0 :=
    eval_nodal_not_at_node fun i _ => (sub_ne_zero.mp (hd i a)).symm
  have he := congrArg (Polynomial.eval (x a)) (centre_ode (nodal univ x) S)
  rw [hf] at he
  simp only [eval_mul, eval_add, eval_X, eval_sub, eval_nodal_at_node (mem_univ a),
    eval_zero, zero_mul, mul_zero, add_zero, second_derivative_node hx a] at he
  have hdp := derivative_node_ne hx a
  have hxa := hx0 a
  rw [residual, ← XXZ.Step60.Free.nodal_log hf0]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hxa hf0) hdp)
  rw [zero_mul]
  field_simp
  simp only [one_div]
  linear_combination -he


/-- The equation at each node also holds at a common zero of P and f. -/
theorem nodeValues_mul {z : ι → ℂ} {P S : ℂ[X]}
    (hz : Function.Injective z) (hf : centre P S = nodal univ z) (i : ι) :
    nodeValues z P S i * P.eval (z i) = z i * (derivative P).eval (z i) := by
  have he := congrArg (Polynomial.eval (z i)) (centre_ode P S)
  rw [hf] at he
  simp only [eval_mul, eval_add, eval_X, eval_sub, eval_nodal_at_node (mem_univ i),
    eval_zero, zero_mul, mul_zero, zero_add] at he
  have hnz := derivative_node_ne hz i
  rw [nodeValues, weightAt]
  field_simp
  <;> linear_combination he

/-- If there are more nodes than the degree of P, the values
    P(zᵢ)/(zᵢ f′(zᵢ)) give a nonzero vector in the left kernel. -/
theorem det_A_zero {z w : ι → ℂ} {P : ℂ[X]} (hz : Function.Injective z)
    (hz0 : ∀ i, z i ≠ 0) (hp : P ≠ 0) (hd : P.degree < (univ : Finset ι).card)
    (hu : ∀ i, w i * P.eval (z i) = z i * (derivative P).eval (z i)) :
    (A z w).det = 0 := by
  let v : ι → ℂ := fun i => weightAt z P i / z i
  have h : v ᵥ* A z w = 0 := by
    funext i
    have ht (j : ι) : v j * r z j i = -(weightAt z P j * (z i - z j)⁻¹) := by
      rw [r, show (z j - z i)⁻¹ = -(z i - z j)⁻¹ by rw [neg_inv, neg_sub]]
      dsimp [v]
      rw [← mul_assoc, div_mul_cancel₀ _ (hz0 j), mul_neg]
    have hi := derivative_at_node hz hd i
    have he : weightAt z P i * w i =
        z i * (weightAt z P i * (∑ j, (z i - z j)⁻¹) +
          ∑ j, weightAt z P j * (z i - z j)⁻¹) := by
      have hv := hu i
      rw [hi] at hv
      have hnz := derivative_node_ne hz i
      conv_lhs => rw [weightAt]
      rw [div_mul_eq_mul_div, div_eq_iff hnz]
      linear_combination hv
    rw [A, Matrix.vecMul_add, Pi.add_apply, Matrix.vecMul_diagonal,
      Matrix.vecMul_apply_eq_sum, Pi.zero_apply]
    simp only [Matrix.of_apply, ht, sum_neg_distrib]
    rw [show (∑ j, r z i j) = z i * ∑ j, (z i - z j)⁻¹ from (Finset.mul_sum ..).symm]
    dsimp [v]
    have hn := hz0 i
    field_simp
    simp only [div_eq_mul_inv, one_mul] at he ⊢
    linear_combination he
  by_contra hdet
  have hv := Matrix.eq_zero_of_vecMul_eq_zero hdet h
  apply hp
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero univ hz.injOn hd ?_
  intro i _
  have hvi := congrFun hv i
  simpa [v, weightAt, div_eq_zero_iff, hz0 i, derivative_node_ne hz i] using hvi

theorem B_large_zero {z : ι → ℂ} {P S : ℂ[X]} (hz : Function.Injective z)
    (hz0 : ∀ i, z i ≠ 0) (hp : P ≠ 0) (hf : centre P S = nodal univ z)
    {I : Finset ι} (hI : P.natDegree < I.card) :
    B z (nodeValues z P S) I = 0 := by
  refine det_A_zero (z := fun i : I => z i) (hz.comp Subtype.val_injective)
    (fun i => hz0 i) hp ?_ (fun i => nodeValues_mul hz hf i)
  rw [card_univ, Fintype.card_coe]
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hI)


private theorem g_top {P S : ℂ[X]} (hk : 0 < k)
    (hp : P.IsMonicOfDegree k) (hs : S.natDegree ≤ k) :
    (g P S).coeff (2*k-1) = (k : ℂ)^2 := by
  have ha : ∀ T : ℂ[X], T.natDegree ≤ k → (a T).natDegree ≤ k - 1 :=
    fun T h => (natDegree_derivative_le _).trans
      (Nat.sub_le_sub_right ((euler_degree T).trans h) 1)
  have hb : (b P S).natDegree ≤ k - 1 := by
    unfold b
    refine (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans ?_) (ha S hs))
    rw [natDegree_ofNat, zero_add, ← hp.1]
    exact natDegree_derivative_le _
  have hd : (euler S - P).natDegree ≤ k :=
    (natDegree_sub_le ..).trans (max_le ((euler_degree S).trans hs) hp.1.le)
  have he (T : ℂ[X]) : (euler T).coeff k = T.coeff k * k := by
    cases k with
    | zero => omega
    | succ k => rw [euler, coeff_X_mul, coeff_derivative, Nat.cast_succ]
  have hc (T : ℂ[X]) : (derivative T).coeff (k-1) = T.coeff k * k := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.succ_sub_one, coeff_derivative, Nat.cast_succ]
  have hc' : P.coeff k = 1 := by rw [← hp.1, coeff_natDegree, hp.2.leadingCoeff]
  rw [g_factor, coeff_add, show 2*k-1 = (k-1) + k by omega,
    coeff_mul_add_eq_of_natDegree_le (ha P hp.1.le) hd,
    Nat.add_comm (k-1) k, coeff_mul_add_eq_of_natDegree_le ((euler_degree P).trans hp.1.le) hb]
  simp only [coeff_sub, b, coeff_ofNat_mul, a, hc, he, hc']
  ring

theorem sum_nodeValues {z : ι → ℂ} {P S : ℂ[X]} (hn : Fintype.card ι = 2 * k)
    (hk : 0 < k) (hz : Function.Injective z)
    (hp : P.IsMonicOfDegree k) (hs : S.natDegree ≤ k) :
    (∑ i, nodeValues z P S i) = (k : ℂ) ^ 2 := by
  have hd : (g P S).degree < (univ : Finset ι).card := by
    rw [card_univ, hn]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (g_degree hk hp.1.le hs))
  rw [← g_top hk hp hs]
  conv_rhs => rw [expansion hz hd, finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  have hm : (nodal (univ.erase i) z).natDegree = 2 * k - 1 := by
    rw [natDegree_nodal, card_erase_of_mem (mem_univ i), card_univ, hn]
  rw [coeff_C_mul, ← hm, coeff_natDegree, nodal_monic.leadingCoeff, mul_one]
  rfl

end XXZ.Paper93B.Centre
end

/-!
# Complementary subsets and the lower bound in Lemma 8.4

The mixed determinant expansion and factorial sum are internal hypotheses
until their separate proofs are in place. No assumption on the reality
of the input w or the sign of P(0) is made.
-/

noncomputable section
open Finset Matrix
open scoped ComplexConjugate

namespace XXZ.Paper93B.Centre

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

def subsets (ι : Type) [Fintype ι] (k : ℕ) : Finset (Finset ι) :=
  (Finset.univ : Finset ι).powersetCard k

theorem mem_subsets {I : Finset ι} : I ∈ subsets ι k ↔ I.card = k := by
  simp [subsets]

theorem sum_complement (hn : Fintype.card ι = 2 * k) (b : Finset ι → ℂ) :
    (∑ I ∈ subsets ι k, b Iᶜ) = ∑ I ∈ subsets ι k, b I := by
  have hh : ∀ I ∈ subsets ι k, Iᶜ ∈ subsets ι k := by
    intro I hI
    rw [mem_subsets, Finset.card_compl, hn, mem_subsets.mp hI, two_mul, Nat.add_sub_cancel]
  exact sum_bij' (fun I _ => Iᶜ) (fun I _ => Iᶜ) hh hh
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) (fun _ _ => rfl)

/-- §8.4, the second sum, at any nonzero constant coefficient.
    The first sum and complementary relation are displayed as inputs. -/
theorem sum_div_L {p : ℂ} {b : Finset ι → ℂ} {z : ι → ℂ}
    (hn : Fintype.card ι = 2 * k) (hp : p ≠ 0)
    (hb : ∀ I : Finset ι, I.card = k → b Iᶜ = p * b I / L z I)
    (hs : (∑ I ∈ subsets ι k, b I) = (k.factorial : ℂ)) :
    (∑ I ∈ subsets ι k, b I / L z I) = k.factorial / p := by
  apply (eq_div_iff hp).mpr
  rw [Finset.sum_mul, ← hs, ← sum_complement hn b]
  refine sum_congr rfl fun I hI => ?_
  rw [hb I (mem_subsets.mp hI)]
  ring

theorem M_sub (z w v : ι → ℂ) :
    M z w v *ᵥ (w - v) = G z w - G z v := by
  funext i
  simp only [M, A, G, Pi.add_apply, Pi.sub_apply, mulVec_apply_eq_sum, Matrix.add_apply,
    diagonal_apply, of_apply, add_mul, ite_mul, zero_mul, sum_add_distrib, Finset.sum_ite_eq,
    mem_univ, if_true, mul_sub, sum_sub_distrib, ← Finset.sum_mul]
  ring

def bar (w : ι → ℂ) : ι → ℂ := fun i => conj (w i)

theorem G_bar {z : ι → ℂ} (hz : ∀ i, conj (z i) = z i) (w : ι → ℂ) :
    G z (bar w) = bar (G z w) := by
  funext i
  simp [G, r, bar, map_sum, hz]

theorem B_bar {z : ι → ℂ} (hz : ∀ i, conj (z i) = z i) (w : ι → ℂ) (I : Finset ι) :
    B z (bar w) I = conj (B z w I) := by
  rw [B, B, RingHom.map_det]
  congr 1
  ext i j
  change _ = conj (A (fun i : I => z i) (fun i : I => w i) i j)
  simp [A, Matrix.diagonal_apply, r, bar, map_sum, hz, apply_ite]

/-- A common argument of the nodes factors out of every k-fold product. -/
theorem L_arg {z : ι → ℂ} {ε : ℂ} (hε : ∀ i, z i = ε * (‖z i‖ : ℂ))
    {I : Finset ι} (hI : I.card = k) :
    L z I = ε ^ k * (‖L z I‖ : ℂ) := by
  rw [L, Complex.norm_prod, Complex.ofReal_prod]
  calc
    _ = ∏ i ∈ I, ε * (‖z i‖ : ℂ) := prod_congr rfl fun i _ => hε i
    _ = _ := by rw [prod_mul_distrib, prod_const, hI]

theorem real_sign {l : ι → ℝ} (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ i, (l i : ℂ) = ε * (‖(l i : ℂ)‖ : ℂ) := by
  rcases hl with h | h
  · refine ⟨1, norm_one, fun i => ?_⟩
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h i)]
  · refine ⟨-1, by simp, fun i => ?_⟩
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (h i)]

/-- The mixed determinant has a definite phase even before w is known to be real. -/
theorem mixed_det {z w : ι → ℂ} {p ε : ℂ} (hn : Fintype.card ι = 2 * k)
    (hz : ∀ i, conj (z i) = z i) (hε : ∀ i, z i = ε * (‖z i‖ : ℂ))
    (hb : ∀ I : Finset ι, I.card = k → B z w Iᶜ = p * B z w I / L z I)
    (hm : (M z w (bar w)).det =
      ∑ I ∈ subsets ι k, B z w I * B z (bar w) Iᶜ) :
    (M z w (bar w)).det =
      (p / ε ^ k) * ((∑ I ∈ subsets ι k, ‖B z w I‖ ^ 2 / ‖L z I‖ : ℝ) : ℂ) := by
  rw [hm, ← sum_complement hn (fun I => B z w I * B z (bar w) Iᶜ),
    Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl fun I hI => ?_
  have hc := mem_subsets.mp hI
  rw [compl_compl, hb I hc, B_bar hz, Complex.ofReal_div,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  conv_lhs => rw [L_arg hε hc]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem squares_lower {z : ι → ℂ} {b : Finset ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0) (hs : (∑ I ∈ subsets ι k, b I) = (k.factorial : ℂ)) :
    (k.factorial : ℝ) ^ 2 / (∑ I ∈ subsets ι k, ‖L z I‖) ≤
      ∑ I ∈ subsets ι k, ‖b I‖ ^ 2 / ‖L z I‖ := by
  have hd : ∀ I ∈ subsets ι k, 0 < ‖L z I‖ :=
    fun _ _ => norm_pos_iff.mpr (prod_ne_zero_iff.mpr fun i _ => hz0 i)
  have hh : (k.factorial : ℝ) ≤ ∑ I ∈ subsets ι k, ‖b I‖ := by
    rw [← Complex.norm_natCast, ← hs]
    exact norm_sum_le _ _
  refine le_trans ?_ (Finset.sq_sum_div_le_sum_sq_div _ (fun I => ‖b I‖) hd)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
    (sum_nonneg fun I _ => norm_nonneg _)

/-- The last part of Lemma 8.4. The mixed expansion, the complementary relation and
    the factorial sum are internal premises, not external results. For the simple-root
    case the complementary relation follows from B_complement. -/
theorem squares_of_identities {z w : ι → ℂ} {p ε : ℂ} (hn : Fintype.card ι = 2 * k)
    (hz : ∀ i, conj (z i) = z i) (hz0 : ∀ i, z i ≠ 0)
    (hε0 : ‖ε‖ = 1) (hε : ∀ i, z i = ε * (‖z i‖ : ℂ)) (hp : p ≠ 0)
    (hg : G z w = 0)
    (hb : ∀ I : Finset ι, I.card = k → B z w Iᶜ = p * B z w I / L z I)
    (hs : (∑ I ∈ subsets ι k, B z w I) = (k.factorial : ℂ))
    (hm : (M z w (bar w)).det =
      ∑ I ∈ subsets ι k, B z w I * B z (bar w) Iᶜ) :
    w = bar w ∧
    ‖(M z w w).det‖ = ‖p‖ * (∑ I ∈ subsets ι k, ‖B z w I‖ ^ 2 / ‖L z I‖) ∧
    Real.sqrt ‖p ^ 2‖ * (k.factorial : ℝ) ^ 2 / (∑ I ∈ subsets ι k, ‖L z I‖) ≤
      ‖(M z w w).det‖ := by
  have hd : 0 < ∑ I ∈ subsets ι k, ‖L z I‖ := by
    refine sum_pos (fun _ _ => norm_pos_iff.mpr
      (prod_ne_zero_iff.mpr fun i _ => hz0 i)) ?_
    rw [subsets, powersetCard_nonempty, card_univ, hn, two_mul]
    exact Nat.le_add_right _ _
  have hlow := squares_lower hz0 hs
  have hpos : 0 < ∑ I ∈ subsets ι k, ‖B z w I‖ ^ 2 / ‖L z I‖ :=
    lt_of_lt_of_le (div_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) _) hd) hlow
  have hnorm : ‖(M z w (bar w)).det‖ =
      ‖p‖ * (∑ I ∈ subsets ι k, ‖B z w I‖ ^ 2 / ‖L z I‖) := by
    rw [mixed_det hn hz hε hb hm, norm_mul, norm_div, norm_pow, hε0,
      one_pow, div_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hne : (M z w (bar w)).det ≠ 0 := by
    rw [← norm_pos_iff, hnorm]
    exact mul_pos (norm_pos_iff.mpr hp) hpos
  have hw : w = bar w := by
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_mulVec_eq_zero hne
    rw [M_sub, G_bar hz, hg]
    have hz' : bar (0 : ι → ℂ) = 0 := by funext i; simp [bar]
    rw [hz', sub_self]
  rw [← hw] at hnorm
  refine ⟨hw, hnorm, ?_⟩
  rw [hnorm, norm_pow, Real.sqrt_sq (norm_nonneg _), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hlow (norm_nonneg _)

end XXZ.Paper93B.Centre
end

/-!
# The Jacobian and complex node bound, frozen step 93B, Lemma 7.4

To bound a determinant by the product of row sums of absolute values,
we enlarge the permutation sum to all functions between the two index sets.
-/

noncomputable section
open Finset Matrix

namespace XXZ.Paper93B.Centre

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

private theorem A_mulVec (z w v : ι → ℂ) (i : ι) :
    (A z w *ᵥ v) i = w i * v i + (A z 0 *ᵥ v) i := by
  simp only [A, add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.zero_apply]
  ring

/-- Full differential in all node variables at fixed z. -/
theorem hasFDerivAt_G (z w : ι → ℂ) :
    HasFDerivAt (G z) (M z w w).mulVecLin.toContinuousLinearMap w := by
  let L := (A z 0).mulVecLin.toContinuousLinearMap
  have he : G z = id * id + (L : (ι → ℂ) → (ι → ℂ)) := by
    funext v i
    rw [G_eq_A_mulVec, A_mulVec]
    rfl
  rw [he]
  have hi := hasFDerivAt_id (𝕜 := ℂ) w
  convert (hi.mul hi).add L.hasFDerivAt using 1
  ext v i
  change (A z (w + w) *ᵥ v) i =
    (w i * v i + w i * v i) + (A z 0 *ᵥ v) i
  rw [A_mulVec, Pi.add_apply, add_mul]

theorem matrix_fderiv_G (z w : ι → ℂ) :
    LinearMap.toMatrix' (fderiv ℂ (G z) w).toLinearMap = M z w w := by
  rw [(hasFDerivAt_G z w).fderiv]
  exact LinearMap.toMatrix'_toLin' _

private theorem det_rows (D : Matrix ι ι ℂ) :
    ‖D.det‖ ≤ ∏ i, ∑ j, ‖D i j‖ := by
  classical
  let F : (ι → ι) → ℝ := fun f => ∏ i, ‖D i (f i)‖
  let e : Equiv.Perm ι ↪ (ι → ι) :=
    ⟨fun σ => ⇑σ, by intro σ τ h; exact Equiv.ext (congrFun h)⟩
  rw [← det_transpose, det_apply, Fintype.prod_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ f ∈ univ.map e, F f := by
      rw [sum_map]
      refine sum_congr rfl fun σ _ => ?_
      have h : ‖Equiv.Perm.sign σ • ∏ i, Dᵀ (σ i) i‖ = ‖∏ i, Dᵀ (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simp [hs, Units.smul_def]
      rw [h, Complex.norm_prod]
      rfl
    _ ≤ ∑ f, F f := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg fun _ _ => norm_nonneg _)

private theorem row_r {z : ι → ℂ} {Y : ℝ}
    (hy : ∀ i j, i ≠ j → ‖r z i j‖ ≤ Y) (i : ι) :
    ∑ j, ‖r z i j‖ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * Y := by
  rw [← add_sum_erase _ _ (mem_univ i), show r z i i = 0 by simp [r], norm_zero, zero_add]
  refine (sum_le_sum (fun j hj => hy i j (mem_erase.mp hj).1.symm)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ]

theorem component_bound {z w : ι → ℂ} {Y : ℝ} (hg : G z w = 0)
    (hy : ∀ i j, i ≠ j → ‖r z i j‖ ≤ Y) (i : ι) :
    ‖w i‖ ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * Y := by
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun j => ‖w j‖) ⟨i, mem_univ _⟩
  apply (hm i (mem_univ i)).trans
  have eq : w m ^ 2 = ∑ j, r z m j * (w m - w j) :=
    sub_eq_zero.mp (congrFun hg m)
  have t := row_r hy m
  by_cases hw : w m = 0
  · rw [hw, norm_zero, mul_assoc]
    exact mul_nonneg zero_le_two ((sum_nonneg fun _ _ => norm_nonneg _).trans t)
  have hn := norm_pos_iff.mpr hw
  apply le_of_mul_le_mul_right _ hn
  calc
    _ = ‖w m ^ 2‖ := by rw [norm_pow, pow_two]
    _ ≤ ∑ j, ‖r z m j * (w m - w j)‖ := by rw [eq]; exact norm_sum_le _ _
    _ ≤ ∑ j, ‖r z m j‖ * (2 * ‖w m‖) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul, two_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add_right (hm j hj) _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right t (mul_nonneg zero_le_two hn.le)).trans_eq (by ring)

private theorem row_M {z w : ι → ℂ} {Y : ℝ} (hg : G z w = 0)
    (hy : ∀ i j, i ≠ j → ‖r z i j‖ ≤ Y) (i : ι) :
    ∑ j, ‖M z w w i j‖ ≤ 6 * ((Fintype.card ι - 1 : ℕ) : ℝ) * Y := by
  unfold M A
  simp only [Matrix.add_apply, of_apply, Pi.add_apply]
  refine (sum_le_sum (fun j _ => norm_add_le _ _)).trans ?_
  rw [sum_add_distrib]
  simp only [diagonal_apply, apply_ite norm, norm_zero, Finset.sum_ite_eq, mem_univ, if_true]
  have t := row_r hy i
  have h := component_bound hg hy i
  have hh := (norm_sub_le (w i + w i) (∑ j, r z i j)).trans
    (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
  linarith only [h, hh, t]

/-- Lemma 7.4, valid for every nonnegative majorant Y, in particular Y*. -/
theorem jacobian_bound {z w : ι → ℂ} {Y : ℝ} (hn : Fintype.card ι = 2 * k)
    (hg : G z w = 0) (hy0 : 0 ≤ Y) (hy : ∀ i j, i ≠ j → ‖r z i j‖ ≤ Y) :
    ‖(LinearMap.toMatrix' (fderiv ℂ (G z) w).toLinearMap).det‖ ≤
      (12 * (k : ℝ) * (1 + Y)) ^ (2 * k) := by
  rw [matrix_fderiv_G]
  refine (det_rows _).trans ?_
  calc
    _ ≤ ∏ _ : ι, 12 * (k : ℝ) * (1 + Y) := by
      refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
        (fun i _ => (row_M hg hy i).trans ?_)
      have h : (((Fintype.card ι - 1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (Nat.sub_le (Fintype.card ι) 1).trans_eq hn
      nlinarith [mul_le_mul_of_nonneg_right h hy0, Nat.cast_nonneg (α := ℝ) k]
    _ = _ := by rw [prod_const, card_univ, hn]

end XXZ.Paper93B.Centre
end

/-!
# The mixed determinant before restricting the size of the subsets

The expansion here needs no simplicity assumption. Each row is a sum
of weighted differences eᵢ − eⱼ and two copies of eᵢ with weights wᵢ and vᵢ.
In a nonzero term of the determinant expansion, the equations xᵢ = xⱼ,
xᵢ = 1 and xᵢ = 0 specified by those row choices have a unique solution.
Its coordinatewise square solves the same equations, so it is the indicator
of a unique subset. Grouping the terms by this subset gives the two blocks.
-/

noncomputable section
open Finset Matrix

namespace XXZ.Paper93B.Centre

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def basisRow (i : ι) : ι → ℂ := fun j => if j = i then 1 else 0

private def row (i : ι) : ι ⊕ Bool → ι → ℂ
  | .inl j => basisRow i - basisRow j
  | .inr _ => basisRow i

private def rhs : ι ⊕ Bool → ℂ
  | .inl _ => 0
  | .inr b => if b then 1 else 0

private def chosen (f : ι → ι ⊕ Bool) : Matrix ι ι ℂ :=
  Matrix.of fun i => row i (f i)

private def bit (I : Finset ι) : ι → ℂ := fun i => if i ∈ I then 1 else 0

private theorem row_eq (i : ι) (a : ι ⊕ Bool) (x : ι → ℂ) :
    row i a ⬝ᵥ x = rhs a ↔
      Sum.elim (fun j => x i = x j) (fun b => x i = if b then (1:ℂ) else 0) a := by
  cases a with
  | inl j => simp [dotProduct, row, rhs, basisRow, sub_mul, sum_sub_distrib,
      ite_mul, sub_eq_zero]
  | inr b => simp [dotProduct, row, rhs, basisRow, ite_mul]

private theorem unique_subset (f : ι → ι ⊕ Bool) (h : (chosen f).det ≠ 0) :
    ∃! I : Finset ι, ∀ i, row i (f i) ⬝ᵥ bit I = rhs (f i) := by
  have hu : IsUnit (chosen f) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hu
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (fun i => rhs (f i))
  have hx' : (chosen f) *ᵥ (fun i => x i ^ 2) = fun i => rhs (f i) := by
    funext i
    have he : row i (f i) ⬝ᵥ x = rhs (f i) := congrFun hx i
    change row i (f i) ⬝ᵥ (fun j => x j ^ 2) = rhs (f i)
    rw [row_eq] at he ⊢
    cases hfi : f i with
    | inl j => simp only [hfi, Sum.elim_inl] at he; simp [he]
    | inr b => cases b <;> simp [hfi] at he ⊢ <;> simp [he]
  let I : Finset ι := univ.filter (fun i => x i = 1)
  have hxI : bit I = x := by
    funext i
    have hsq : x i ^ 2 = x i := congrFun (hi (hx'.trans hx.symm)) i
    have hfact : x i * (x i - 1) = 0 := by rw [mul_sub, ← pow_two, hsq, mul_one, sub_self]
    rcases mul_eq_zero.mp hfact with he | he
    · simp [bit, I, he]
    · simp [bit, I, sub_eq_zero.mp he]
  refine ⟨I, fun i => ?_, fun J hJ => ?_⟩
  · rw [hxI]
    exact congrFun hx i
  · have hc : (chosen f) *ᵥ bit J = fun i => rhs (f i) := funext hJ
    have he : bit J = bit I := (hi (hc.trans hx.symm)).trans hxI.symm
    ext i
    have hv := congrFun he i
    by_cases hI : i ∈ I <;> by_cases hj : i ∈ J <;> simp [bit, hI, hj] at hv ⊢

private def weight (z w v : ι → ℂ) (i : ι) : ι ⊕ Bool → ℂ
  | .inl j => -r z i j
  | .inr b => if b then w i else v i

private def restricted (z w v : ι → ℂ) (I : Finset ι) (i : ι) (a : ι ⊕ Bool) : ℂ :=
  if row i a ⬝ᵥ bit I = rhs a then weight z w v i a else 0

private def assemble (W : ι → ι ⊕ Bool → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i => ∑ a, W i a • row i a

private theorem assemble_det (W : ι → ι ⊕ Bool → ℂ) :
    (assemble W).det =
      ∑ f : ι → ι ⊕ Bool, (∏ i, W i (f i)) * (chosen f).det := by
  let D := (Matrix.detRowAlternating (R := ℂ) (n := ι)).toMultilinearMap
  have he := D.map_sum (fun i (a : ι ⊕ Bool) => W i a • row i a)
  refine he.trans (sum_congr rfl fun f _ => ?_)
  exact D.map_smul_univ (fun i => W i (f i)) (fun i => row i (f i))

private theorem assemble_weight (z w v : ι → ℂ) :
    assemble (weight z w v) = M z w v := by
  ext i j
  simp only [assemble, Matrix.of_apply, Finset.sum_apply, Fintype.sum_sum_type,
    Fintype.sum_bool, Pi.smul_apply, smul_eq_mul, weight, row, Pi.sub_apply, basisRow,
    Bool.false_eq_true, if_true, if_false, neg_mul, mul_sub, sum_neg_distrib,
    sum_sub_distrib, ← Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    mem_univ, M, A, Matrix.add_apply, diagonal_apply, Pi.add_apply]
  by_cases h : i = j
  · subst j; simp; ring
  · simp [h, Ne.symm h]

private theorem assemble_sum (z w v : ι → ℂ) :
    (M z w v).det = ∑ I : Finset ι, (assemble (restricted z w v I)).det := by
  rw [← assemble_weight, assemble_det]
  simp_rw [assemble_det]
  rw [sum_comm (s := (univ : Finset (Finset ι)))]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : (chosen f).det = 0
  · simp [hf]
  obtain ⟨I, hI, hu⟩ := unique_subset f hf
  rw [sum_eq_single I]
  · simp [restricted, hI]
  · intro J _ hJ
    have hn : ¬ ∀ i, row i (f i) ⬝ᵥ bit J = rhs (f i) := fun hj => hJ (hu J hj)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    rw [prod_eq_zero (mem_univ i) (show restricted z w v J i (f i) = 0 by
      simp [restricted, hi]), zero_mul]
  · simp

private def localEntry (z w : ι → ℂ) (I : Finset ι) (i j : ι) : ℂ :=
  (if i = j then w i - ∑ t ∈ I, r z i t else 0) +
    if j ∈ I then r z i j else 0

private theorem local_row (z w : ι → ℂ) (I : Finset ι) (i j : ι) :
    (∑ t ∈ I, (-r z i t) • (basisRow i - basisRow t)) j +
      (w i • basisRow i) j = localEntry z w I i j := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisRow, Pi.sub_apply,
    Pi.add_apply, Pi.zero_apply, add_zero, neg_mul, mul_sub, sum_neg_distrib,
    sum_sub_distrib, ← Finset.sum_mul, localEntry]
  have he : (∑ t ∈ I, r z i t * (if j = t then 1 else 0)) =
      if j ∈ I then r z i j else 0 := by simp [mul_ite]
  rw [he]
  by_cases h : i = j
  · subst j; simp; ring
  · simp [h, Ne.symm h]

private theorem assemble_mem {z w v : ι → ℂ} {I : Finset ι} {i : ι} (hi : i ∈ I) (j : ι) :
    assemble (restricted z w v I) i j = localEntry z w I i j := by
  have hh (t : ι) : restricted z w v I i (.inl t) =
      if t ∈ I then -r z i t else 0 := by
    by_cases ht : t ∈ I <;> simp [restricted, row_eq, weight, bit, hi, ht]
  have ht : restricted z w v I i (.inr true) = w i := by
    simp [restricted, row_eq, weight, bit, hi]
  have hf : restricted z w v I i (.inr false) = 0 := by
    simp [restricted, row_eq, weight, bit, hi]
  simp only [assemble, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_bool,
    hh, ht, hf, ite_smul, zero_smul, row, zero_add, add_zero, sum_ite_mem, univ_inter,
    Pi.add_apply]
  exact local_row z w I i j

private theorem assemble_notMem {z w v : ι → ℂ} {I : Finset ι} {i : ι} (hi : i ∉ I) (j : ι) :
    assemble (restricted z w v I) i j = localEntry z v Iᶜ i j := by
  have hh (t : ι) : restricted z w v I i (.inl t) =
      if t ∈ Iᶜ then -r z i t else 0 := by
    by_cases ht : t ∈ I <;> simp [restricted, row_eq, weight, bit, hi, ht]
  have ht : restricted z w v I i (.inr true) = 0 := by
    simp [restricted, row_eq, weight, bit, hi]
  have hf : restricted z w v I i (.inr false) = v i := by
    simp [restricted, row_eq, weight, bit, hi]
  simp only [assemble, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_bool,
    hh, ht, hf, ite_smul, zero_smul, row, zero_add, add_zero, sum_ite_mem, univ_inter,
    Pi.add_apply]
  exact local_row z v Iᶜ i j

private theorem local_diag (z w : ι → ℂ) (I : Finset ι) (i j : I) :
    localEntry z w I i j = A (fun i : I => z i) (fun i : I => w i) i j := by
  have he : (∑ a ∈ I, r z i a) = ∑ a : I, r (fun i : I => z i) i a :=
    (sum_coe_sort I (r z i)).symm
  simp only [localEntry, he, if_pos j.property, A, Matrix.add_apply, diagonal_apply,
    Matrix.of_apply, Subtype.val_inj]
  rfl

private theorem block_det (z w v : ι → ℂ) (I : Finset ι) :
    (assemble (restricted z w v I)).det = B z w I * B z v Iᶜ := by
  let e₁ : ↥(Iᶜ) ≃ {i // i ∉ I} := Equiv.subtypeEquivRight fun _ => mem_compl
  let e : ↥I ⊕ ↥(Iᶜ) ≃ ι :=
    (Equiv.sumCongr (Equiv.refl _) e₁).trans (Equiv.sumCompl (· ∈ I))
  have he : (assemble (restricted z w v I)).submatrix e e = Matrix.fromBlocks
      (A (fun i : I => z i) (fun i : I => w i)) 0 0
      (A (fun i : ↥(Iᶜ) => z i) (fun i : ↥(Iᶜ) => v i)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact (assemble_mem i.property _).trans (local_diag z w I i j)
    · change assemble (restricted z w v I) i j = 0
      have hj := mem_compl.mp j.property
      have hij : (i : ι) ≠ j := fun h => hj (h ▸ i.property)
      rw [assemble_mem i.property, localEntry, if_neg hij, if_neg hj, add_zero]
    · change assemble (restricted z w v I) i j = 0
      have hi := mem_compl.mp i.property
      have hj : (j : ι) ∉ Iᶜ := by simp [j.property]
      have hij : (i : ι) ≠ j := fun h => hi (h.symm ▸ j.property)
      rw [assemble_notMem hi, localEntry, if_neg hij, if_neg hj, add_zero]
    · exact (assemble_notMem (mem_compl.mp i.property) _).trans (local_diag z v Iᶜ i j)
  rw [← det_submatrix_equiv_self e, he, det_fromBlocks_zero₂₁]
  rfl

/-- General mixed determinant expansion. All terms with the wrong subset size
    will vanish when the two inputs satisfy the centre equations. -/
theorem mixed_all (z w v : ι → ℂ) :
    (M z w v).det = ∑ I : Finset ι, B z w I * B z v Iᶜ := by
  rw [assemble_sum]
  exact sum_congr rfl fun I _ => block_det z w v I


open Polynomial Lagrange

/-- Equation (eq:lim-mixed) on the complete fibre over f with distinct nonzero
    nodes, even at repeated roots of either input polynomial. -/
theorem mixed_preimages {z : ι → ℂ} {k : ℕ} {P S Q T : ℂ[X]}
    (hn : Fintype.card ι = 2 * k) (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hp : P.IsMonicOfDegree k) (hq : Q.IsMonicOfDegree k)
    (hf : centre P S = nodal univ z) (hf' : centre Q T = nodal univ z) :
    (M z (nodeValues z P S) (nodeValues z Q T)).det =
      ∑ I ∈ subsets ι k, B z (nodeValues z P S) I * B z (nodeValues z Q T) Iᶜ := by
  rw [mixed_all]
  symm
  refine sum_subset (subset_univ _) ?_
  intro I _ hi
  rw [mem_subsets] at hi
  rcases lt_or_gt_of_ne hi with h | h
  · have hc : Q.natDegree < (Iᶜ).card := by rw [hq.1, card_compl, hn]; omega
    rw [B_large_zero hz hz0 hq.2.ne_zero hf' hc, mul_zero]
  · rw [B_large_zero hz hz0 hp.2.ne_zero hf (hp.1.trans_lt h), zero_mul]

end XXZ.Paper93B.Centre
end

/-!
# The two factorials in Lemma 8.4

A rank-one perturbation compares det(t+A) to det(t−1+A).
The argument applies directly to a solution of the quadratic equations.
-/

noncomputable section
open Finset Matrix Polynomial
namespace XXZ.Paper93B.Centre

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

private def shift (z w : ι → ℂ) (t : ℂ) := Matrix.scalar ι t + A z w

private theorem shift_eq (z w : ι → ℂ) (t : ℂ) :
    shift z w t = M z w (fun _ => t) := by
  ext i j
  simp only [shift, M, A, Matrix.scalar_apply, Matrix.add_apply, diagonal_apply, Pi.add_apply]
  by_cases h : i = j <;> simp [h] <;> ring

private theorem shift_one (z w : ι → ℂ) (t : ℂ) :
    shift z w t *ᵥ (fun _ => 1) = fun i => t + w i := by
  funext i
  rw [shift, A, Matrix.scalar_apply, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply,
    mulVec_diagonal, mulVec_diagonal, mulVec_apply_eq_sum]
  simp only [Matrix.of_apply, mul_one]
  ring

private theorem shift_vec {z w : ι → ℂ} (hg : G z w = 0) {t : ℂ} (ht : t ≠ 0) :
    shift z w t *ᵥ (fun i => 1 / t - w i / t ^ 2) = fun _ => 1 := by
  have hw : shift z w t *ᵥ w = t • w := by
    rw [shift, add_mulVec, ← G_eq_A_mulVec, hg, add_zero, Matrix.scalar_apply]
    funext i
    rw [mulVec_diagonal]
    rfl
  have h : (fun i => 1 / t - w i / t ^ 2) =
      (1 / t) • (fun _ => (1 : ℂ)) - (1 / t ^ 2) • w := by
    funext i
    simp [div_eq_mul_inv, mul_comm]
  rw [h, mulVec_sub, mulVec_smul, mulVec_smul, hw, shift_one]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  <;> ring

private theorem shift_Z {z : ι → ℂ} (hz : Function.Injective z) (w : ι → ℂ) (t : ℂ) :
    shift z w (t - 1) * diagonal z =
      diagonal z * (shift z w t - Matrix.of (fun _ _ => 1)) := by
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.sub_apply]
  by_cases h : i = j
  · subst j
    simp only [shift, A, Matrix.scalar_apply, Matrix.add_apply, diagonal_apply_eq, of_apply]
    ring
  · have h' := sub_ne_zero.mpr (hz.ne h)
    simp only [shift, A, Matrix.scalar_apply, Matrix.add_apply, diagonal_apply_ne _ h,
      of_apply, zero_add, r]
    field_simp
    <;> ring

theorem shift_recurrence {z w : ι → ℂ} (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hg : G z w = 0) {t : ℂ} (ht : t ≠ 0) :
    t ^ 2 * (shift z w (t - 1)).det =
      (t ^ 2 - Fintype.card ι * t + ∑ i, w i) * (shift z w t).det := by
  let y : Matrix ι Unit ℂ := Matrix.of fun i _ => 1 / t - w i / t ^ 2
  let l : Matrix Unit ι ℂ := Matrix.of fun _ _ => 1
  have hh : shift z w (t - 1) * diagonal z =
      diagonal z * (shift z w t * (1 - y * l)) := by
    rw [shift_Z hz, Matrix.mul_sub (shift z w t), Matrix.mul_one, ← Matrix.mul_assoc (shift z w t)]
    have he : shift z w t * y * l = Matrix.of (fun _ _ => 1) := by
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply]
      simp only [y, l, of_apply, mul_one]
      exact congrFun (shift_vec hg ht) i
    rw [he]
  have h := congrArg Matrix.det hh
  rw [det_mul, det_mul, det_mul, det_one_sub_mul_comm, det_unique (1 - l * y),
    Matrix.sub_apply, Matrix.one_apply, if_pos rfl, Matrix.mul_apply] at h
  have hdet : (diagonal z).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => hz0 i
  rw [mul_comm _ (diagonal z).det] at h
  have h' := mul_left_cancel₀ hdet h
  simp only [l, y, of_apply, one_mul, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← Finset.sum_div] at h'
  rw [h']
  field_simp
  <;> ring

private def falling (k : ℕ) : ℂ[X] := ∏ j ∈ range k, (X - Polynomial.C (j : ℂ))

private theorem eval_falling (k : ℕ) (t : ℂ) :
    (falling k).eval t = ∏ j ∈ range k, (t - j) := by
  simp [falling, eval_prod]

private theorem falling_step (k : ℕ) (t : ℂ) :
    t * (falling k).eval (t - 1) = (t - k) * (falling k).eval t := by
  simp only [eval_falling]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih, Nat.cast_succ]
    ring

private theorem falling_self (k : ℕ) : (falling k).eval (k : ℂ) = (k.factorial : ℂ) := by
  rw [eval_falling, Finset.prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self]

private theorem monic_recursion {P Q : ℂ[X]} (hp : P.Monic) (hq : Q.Monic)
    (k : ℕ) (R : ℂ → ℂ) (hr : ∀ n : ℕ, R (k + (n : ℂ) + 1) ≠ 0)
    (ha : ∀ t : ℂ, t ≠ 0 → t ^ 2 * P.eval (t - 1) = R t * P.eval t)
    (hb : ∀ t : ℂ, t ≠ 0 → t ^ 2 * Q.eval (t - 1) = R t * Q.eval t) :
    P.eval (k : ℂ) = Q.eval (k : ℂ) := by
  have he (n : ℕ) : P.eval (k + (n : ℂ)) * Q.eval (k : ℂ) =
      Q.eval (k + (n : ℂ)) * P.eval (k : ℂ) := by
    induction n with
    | zero => simp [mul_comm]
    | succ n ih =>
      have hn : (k : ℂ) + n + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (k + n)
      rw [Nat.cast_succ, ← add_assoc]
      apply mul_left_cancel₀ (hr n)
      rw [← mul_assoc, ← mul_assoc, ← ha _ hn, ← hb _ hn, add_sub_cancel_right,
        mul_assoc, mul_assoc, ih]
  have hd : P * Polynomial.C (Q.eval (k : ℂ)) = Q * Polynomial.C (P.eval (k : ℂ)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun n : ℕ => (k : ℂ) + n) := by
      intro a b h
      exact Nat.cast_injective (add_left_cancel h)
    refine (Set.infinite_range_of_injective hi).mono ?_
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_setOf_eq, eval_mul, eval_C]
    exact he n
  have h := congrArg Polynomial.leadingCoeff hd
  simpa only [leadingCoeff_mul, hp.leadingCoeff, hq.leadingCoeff, leadingCoeff_C,
    one_mul] using h.symm

theorem shift_factorial {z w : ι → ℂ} (hn : Fintype.card ι = 2 * k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0) (hg : G z w = 0)
    (hs : (∑ i, w i) = (k : ℂ) ^ 2) :
    (shift z w k).det = (k.factorial : ℂ) ^ 2 := by
  have he (t : ℂ) : (-A z w).charpoly.eval t = (shift z w t).det := by
    rw [eval_charpoly, sub_neg_eq_add, shift]
  rw [← he, ← falling_self k, ← eval_pow]
  have hm : (falling k).Monic := monic_prod_X_sub_C (fun j : ℕ => (j : ℂ)) (range k)
  refine monic_recursion (Matrix.charpoly_monic _) (hm.pow 2) k (fun t => (t-k)^2) ?_ ?_ ?_
  · intro n
    rw [show (k:ℂ) + n + 1 - k = n + (1:ℂ) by ring]
    exact pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n)
  · intro t ht
    rw [he, he, shift_recurrence hz hz0 hg ht, hn, hs, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · intro t _
    rw [eval_pow, eval_pow, ← mul_pow, falling_step, mul_pow]

theorem constant_factorial {z : ι → ℂ} (hn : Fintype.card ι = k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0) :
    (A z (fun _ => (k : ℂ))).det = (k.factorial : ℂ) := by
  have he (t : ℂ) : (-A z 0).charpoly.eval t = (shift z 0 t).det := by
    rw [eval_charpoly, sub_neg_eq_add, shift]
  have hg : G z 0 = 0 := by funext i; simp [G]
  have hs : (A z (fun _ => (k : ℂ))).det = (shift z 0 k).det := by
    rw [shift_eq, M, zero_add]
  rw [hs, ← he, ← falling_self k]
  have hm : (falling k).Monic := monic_prod_X_sub_C (fun j : ℕ => (j : ℂ)) (range k)
  refine monic_recursion (Matrix.charpoly_monic _) hm k (fun t => t*(t-k)) ?_ ?_ ?_
  · intro n
    rw [show (k:ℂ) + n + 1 - k = n + (1:ℂ) by ring]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (k+n))
      (by exact_mod_cast Nat.succ_ne_zero n)
  · intro t ht
    rw [he, he, shift_recurrence hz hz0 hg ht, hn]
    simp only [Pi.zero_apply, sum_const_zero]
    ring
  · intro t _
    rw [pow_two, mul_assoc, falling_step, mul_assoc]

private theorem const_large {z : ι → ℂ} (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    {I : Finset ι} (hI : k < I.card) :
    B z (fun _ => (k : ℂ)) I = 0 := by
  refine det_A_zero (z := fun i : I => z i) (P := X ^ k) (hz.comp Subtype.val_injective)
    (fun i => hz0 i) (pow_ne_zero _ X_ne_zero) ?_ ?_
  · rw [card_univ, Fintype.card_coe, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hI
  · intro i
    by_cases h : k = 0
    · simp [h]
    rw [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_pow, eval_X]
    push_cast
    rw [show (z i)^k = (z i)^(k-1) * z i by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k by omega)]]
    ring

theorem sum_B_factorial {z : ι → ℂ} {P S : ℂ[X]} (hn : Fintype.card ι = 2 * k)
    (hk : 0 < k) (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hp : P.IsMonicOfDegree k) (hs : S.natDegree ≤ k)
    (hf : centre P S = Lagrange.nodal univ z) :
    (∑ I ∈ subsets ι k, B z (nodeValues z P S) I) = (k.factorial : ℂ) := by
  have hg := G_nodeValues_zero hn hz hp.1.le hs hf
  have hh := shift_factorial hn hz hz0 hg (sum_nodeValues (S := S) hn hk hz hp hs)
  rw [shift_eq, mixed_all] at hh
  apply mul_right_cancel₀ (show (k.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k)
  rw [← pow_two, ← hh, Finset.sum_mul]
  refine Eq.trans ?_ (sum_subset (subset_univ (subsets ι k)) ?_)
  · refine sum_congr rfl fun I hi => ?_
    have hc : Fintype.card ↥(Iᶜ) = k := by
      rw [Fintype.card_coe, card_compl, mem_subsets.mp hi, hn, two_mul, Nat.add_sub_cancel]
    exact congrArg (fun a => B z (nodeValues z P S) I * a)
      (constant_factorial (z := fun i : ↥(Iᶜ) => z i)
        hc (hz.comp Subtype.val_injective) (fun i => hz0 i)).symm
  · intro I _ hi
    rw [mem_subsets] at hi
    rcases lt_or_gt_of_ne hi with h | h
    · rw [const_large (k := k) (I := Iᶜ) hz hz0 (by rw [card_compl, hn]; omega), mul_zero]
    · rw [B_large_zero hz hz0 hp.2.ne_zero hf (hp.1.trans_lt h), zero_mul]

end XXZ.Paper93B.Centre
end

/-!
# Assembly for the original centre map
-/
noncomputable section
open Finset Matrix Polynomial Lagrange
open scoped ComplexConjugate
namespace XXZ.Paper93B.Centre
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem eval_centre_zero {P S : ℂ[X]} :
    (centre P S).eval 0 = P.eval 0 ^ 2 := by simp [centre]

theorem constant_ne_zero {z : ι → ℂ} {P S : ℂ[X]} (hz0 : ∀ i, z i ≠ 0)
    (hf : centre P S = nodal univ z) : P.eval 0 ≠ 0 := by
  have h : (nodal univ z).eval 0 ≠ 0 :=
    eval_nodal_not_at_node fun i _ => (hz0 i).symm
  rw [← hf, eval_centre_zero] at h
  exact fun he => h (by rw [he]; norm_num)

/-- Lemma 7.4 with the original centre equation as input. -/
theorem preimage_upper {z : ι → ℂ} {P S : ℂ[X]} {Y : ℝ}
    (hn : Fintype.card ι = 2 * k) (hz : Function.Injective z)
    (hp : P.natDegree ≤ k) (hs : S.natDegree ≤ k) (hf : centre P S = nodal univ z)
    (hy0 : 0 ≤ Y) (hy : ∀ i j, i ≠ j → ‖r z i j‖ ≤ Y) :
    ‖(LinearMap.toMatrix' (fderiv ℂ (G z) (nodeValues z P S)).toLinearMap).det‖ ≤
      (12 * (k : ℝ) * (1 + Y)) ^ (2 * k) :=
  jacobian_bound hn (G_nodeValues_zero hn hz hp hs hf) hy0 hy

theorem mixed_conjugate {z : ι → ℂ} {P S : ℂ[X]}
    (hn : Fintype.card ι = 2 * k) (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hzr : ∀ i, conj (z i) = z i) (hp : P.IsMonicOfDegree k)
    (hf : centre P S = nodal univ z) :
    (M z (nodeValues z P S) (bar (nodeValues z P S))).det =
      ∑ I ∈ subsets ι k, B z (nodeValues z P S) I * B z (bar (nodeValues z P S)) Iᶜ := by
  rw [mixed_all]
  symm
  refine sum_subset (subset_univ _) ?_
  intro I _ hi
  rw [mem_subsets] at hi
  rcases lt_or_gt_of_ne hi with h | h
  · have hc : P.natDegree < (Iᶜ).card := by rw [hp.1, card_compl, hn]; omega
    rw [B_bar hzr, B_large_zero hz hz0 hp.2.ne_zero hf hc, map_zero, mul_zero]
  · rw [B_large_zero hz hz0 hp.2.ne_zero hf (hp.1.trans_lt h), zero_mul]

/-- The general case of Lemma 8.4 reduced to the complementary relation alone.
    The relation is internal and will need a proof at exceptional preimages. -/
theorem squares_of_complement {z : ι → ℂ} {P S : ℂ[X]}
    (hn : Fintype.card ι = 2 * k) (hk : 0 < k) (hz : Function.Injective z)
    (hz0 : ∀ i, z i ≠ 0) (hzr : ∀ i, conj (z i) = z i)
    (hsgn : ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ i, z i = ε * (‖z i‖ : ℂ))
    (hp : P.IsMonicOfDegree k) (hs : S.natDegree ≤ k)
    (hf : centre P S = nodal univ z)
    (hc : ∀ I : Finset ι, I.card = k → B z (nodeValues z P S) Iᶜ =
      P.eval 0 * B z (nodeValues z P S) I / L z I) :
    ‖(LinearMap.toMatrix' (fderiv ℂ (G z) (nodeValues z P S)).toLinearMap).det‖ =
      ‖P.eval 0‖ * (∑ I ∈ subsets ι k, ‖B z (nodeValues z P S) I‖ ^ 2 / ‖L z I‖) ∧
    Real.sqrt ‖(centre P S).eval 0‖ * (k.factorial : ℝ) ^ 2 / (∑ I ∈ subsets ι k, ‖L z I‖) ≤
      ‖(LinearMap.toMatrix' (fderiv ℂ (G z) (nodeValues z P S)).toLinearMap).det‖ := by
  obtain ⟨ε, hε, hh⟩ := hsgn
  rw [matrix_fderiv_G, eval_centre_zero]
  exact (squares_of_identities hn hzr hz0 hε hh (constant_ne_zero hz0 hf)
    (G_nodeValues_zero hn hz hp.1.le hs hf) hc (sum_B_factorial hn hk hz hz0 hp hs hf)
    (mixed_conjugate hn hz hz0 hzr hp hf)).2

/-- Complementary relation for an actual centre preimage on the simple-root locus. -/
theorem complement_nodal {z : ι → ℂ} {x : Fin k → ℂ} {S : ℂ[X]}
    (hc : CauchyNonzero) (hn : Fintype.card ι = 2 * k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
    (hf : centre (nodal univ x) S = nodal univ z)
    (I : Finset ι) (hI : I.card = k) :
    B z (nodeValues z (nodal univ x) S) Iᶜ =
      (nodal univ x).eval 0 * B z (nodeValues z (nodal univ x) S) I / L z I := by
  have hx0 : ∀ a, x a ≠ 0 := by
    intro a ha
    apply constant_ne_zero hz0 hf
    simpa only [ha] using eval_nodal_at_node (v := x) (mem_univ a)
  have h0 : (nodal univ x).eval 0 = P0 x := by simp [eval_nodal, P0]
  rw [nodeValues_eq_u hz hd hf, h0]
  exact B_complement hc hn hz hx hd hz0 hx0 (residual_zero hx hd hx0 hf) hI

end XXZ.Paper93B.Centre
end
