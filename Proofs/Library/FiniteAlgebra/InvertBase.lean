import XXZ.PhaseThreeReduce
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Change of spectral parameter in step14_degree.md.  The identity for the
opposite parameter uses the same denominator as the identity for u. -/

noncomputable section
open Polynomial Finset Complex
namespace XXZ.Step37.Reduce

variable {ι : Type*}

private theorem one_sub_degree (x : ℂ) : (1 - C x * X).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans_eq natDegree_X))

theorem kappa_degree (x : ℂ) : (kappa x).natDegree ≤ 2 :=
  (natDegree_add_le _ _).trans
    (max_le ((one_sub_degree _).trans (by decide)) (natDegree_X_pow_le 2))

private theorem term_degree {q : ℂ[X]} (hq : q.natDegree ≤ 2) {L j : ℕ} (hj : j ≤ L)
    (x c : ℂ) : (q^j * kappa x ^ (L-j) * C c).natDegree ≤ 2*L := by
  apply natDegree_mul_le.trans
  rw [natDegree_C, Nat.add_zero]
  exact (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_pow_le_of_le _ hq) (natDegree_pow_le_of_le _ (kappa_degree x)))).trans (by omega)

theorem forward_degree (L : ℕ) (x : ℂ) (B : ℕ → Matrix ι ι ℂ) (a b : ι) :
    (forward L x B a b).natDegree ≤ 2*L := by
  simp only [forward, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact term_degree (by simp) (Nat.le_of_lt_succ (mem_range.mp hj)) x _

theorem backward_degree (L : ℕ) (x : ℂ) (B : ℕ → Matrix ι ι ℂ) (a b : ι) :
    (backward L x B a b).natDegree ≤ 2*L := by
  have hq : (-X * (1 - C x * X)).natDegree ≤ 2 :=
    natDegree_mul_le.trans (Nat.add_le_add (by simp : (-X : ℂ[X]).natDegree ≤ 1) (one_sub_degree x))
  simp only [backward, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact term_degree hq (Nat.le_of_lt_succ (mem_range.mp hj)) x _

theorem inversion_degree [Fintype ι] (L : ℕ) (x : ℂ) (B : ℕ → Matrix ι ι ℂ) (a b : ι) :
    ((backward L x B * forward L x B) a b).natDegree ≤ 4*L := by
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_mul_le.trans
    (Nat.add_le_add (backward_degree L x B a i) (forward_degree L x B i b))).trans_eq (by omega)

def t (η u : ℝ) : ℂ := sinh u / sinh ((u : ℂ) + η)

theorem kappa_eval_sinh {η u : ℂ} (hd : sinh (u+η) ≠ 0) :
    (kappa (2 * cosh η)).eval (sinh u / sinh (u+η)) = (sinh η / sinh (u+η))^2 := by
  simp only [kappa, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
  symm
  field_simp
  rw [sinh_add]
  linear_combination (sinh u)^2 * cosh_sq_sub_sinh_sq η - (sinh η)^2 * cosh_sq_sub_sinh_sq u

private theorem diff_cosh (u η : ℂ) :
    cosh (2*u+η) - cosh η = 2*sinh u*sinh (u+η) := by
  have h₁ := cosh_add (u+η) u
  have h₂ := cosh_sub (u+η) u
  rw [show u+η+u=2*u+η by ring] at h₁
  rw [add_sub_cancel_left] at h₂
  linear_combination h₁-h₂

private theorem forward_arg {η u : ℂ} (hd : sinh (u+η) ≠ 0) :
    (2*sinh η^2) * (sinh u / sinh (u+η)) =
      (kappa (2 * cosh η)).eval (sinh u / sinh (u+η)) * (cosh (2*u+η) - cosh η) := by
  rw [kappa_eval_sinh hd, diff_cosh]
  field_simp

private theorem backward_arg {η u : ℂ} (hd : sinh (u+η) ≠ 0) :
    (2*sinh η^2) * (-(sinh u / sinh (u+η)) * (1 - 2 * cosh η * (sinh u / sinh (u+η)))) =
      (kappa (2 * cosh η)).eval (sinh u / sinh (u+η)) * (cosh (2*(-u)+η) - cosh η) := by
  have h : sinh (-u+η) = sinh (u+η) - 2*cosh η*sinh u := by
    rw [sinh_add, sinh_add, sinh_neg, cosh_neg]
    ring
  rw [kappa_eval_sinh hd, diff_cosh, h, sinh_neg]
  field_simp

/-- The coefficients of the polynomial in cosh(2u+η), translated by cosh η
and scaled by 2 sinh² η. -/
def crossingCoeffs (η : ℂ) (T : Matrix ι ι ℂ[X]) (j : ℕ) : Matrix ι ι ℂ :=
  (2*sinh η^2)^j • T.map (fun p => (taylor (cosh η) p).coeff j)

private theorem scaled_eval {L : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ L)
    {r k c a y : ℂ} (h : a*r = k*(y-c)) :
    (∑ j ∈ range (L+1), r^j*k^(L-j) * (a^j * (taylor c p).coeff j)) =
      k^L * p.eval y := by
  have hn : (taylor c p).natDegree < L+1 := by rw [natDegree_taylor]; omega
  rw [← taylor_eval_sub c p y, eval_eq_sum_range' hn, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hpow : k^(L-j)*k^j = k^L := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))]
  calc
    _ = k^(L-j)*(a*r)^j*(taylor c p).coeff j := by rw [mul_pow]; ring
    _ = _ := by rw [h, mul_pow, ← mul_assoc, hpow]; ring

theorem forward_eval {η u : ℂ} (hd : sinh (u+η) ≠ 0)
    {L : ℕ} {T : Matrix ι ι ℂ[X]} (ht : ∀ a b, (T a b).natDegree ≤ L) :
    (forward L (2 * cosh η) (crossingCoeffs η T)).map (evalRingHom (sinh u / sinh (u+η))) =
      (kappa (2 * cosh η)).eval (sinh u / sinh (u+η)) ^ L •
        T.map (evalRingHom (cosh (2*u+η))) := by
  ext a b
  simp only [forward, crossingCoeffs, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, coe_evalRingHom, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C]
  exact scaled_eval (ht a b) (forward_arg hd)

theorem backward_eval {η u : ℂ} (hd : sinh (u+η) ≠ 0)
    {L : ℕ} {T : Matrix ι ι ℂ[X]} (ht : ∀ a b, (T a b).natDegree ≤ L) :
    (backward L (2 * cosh η) (crossingCoeffs η T)).map (evalRingHom (sinh u / sinh (u+η))) =
      (kappa (2 * cosh η)).eval (sinh u / sinh (u+η)) ^ L •
        T.map (evalRingHom (cosh (2*(-u)+η))) := by
  ext a b
  simp only [backward, crossingCoeffs, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, coe_evalRingHom, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C,
    eval_neg, eval_sub, eval_one]
  exact scaled_eval (ht a b) (backward_arg hd)

end XXZ.Step37.Reduce
