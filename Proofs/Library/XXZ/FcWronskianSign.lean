import XXZ.FcWronskianArguments
import Mathlib.Tactic.FieldSimp

/-! The reciprocal polynomial A and the endpoint square in the paragraph
immediately after (F). The sign is not chosen by the square identity. -/

noncomputable section
open Polynomial Complex
namespace XXZ.Step37.FcWronskian

private def homogenize : (n : ℕ) → (Fin n → ℂ) → ℂ[X]
  | 0, _ => 1
  | n+1, u =>
    (X - C 1)^2 * homogenize n (fun i => u i.succ) + C (u 0) * (C 4 * X)^(n+1)

/-- Clear the denominator in the substitution (Y−1)²/(4Y) in Q. -/
def A (n : ℕ) (x : Index n → ℂ) : ℂ[X] := homogenize n (x ∘ Sum.inl)

private theorem homogenize_eval (n : ℕ) (u : Fin n → ℂ) {y : ℂ} (hy : y ≠ 0) :
    (homogenize n u).eval y =
      (4*y)^n * (input n 1 u).eval ((y-1)^2/(4*y)) := by
  induction n with
  | zero => simp [homogenize, input]
  | succ n ih =>
    rw [homogenize, input]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_sub, eval_X, ih, pow_succ]
    field_simp

theorem A_eval (n : ℕ) (x : Index n → ℂ) {y : ℂ} (hy : y ≠ 0) :
    (A n x).eval y = (4*y)^n * (Q n x).eval ((y-1)^2/(4*y)) :=
  homogenize_eval n _ hy

private theorem homogenize_leading (n : ℕ) (u : Fin n → ℂ) :
    (homogenize n u).Monic ∧ (homogenize n u).natDegree = 2*n ∧
    (homogenize n u).eval 0 = 1 := by
  induction n with
  | zero => simp [homogenize]
  | succ n ih =>
    obtain ⟨hm,hd,h0⟩ := ih (fun i => u i.succ)
    have he : ((X - C 1)^2 * homogenize n (fun i => u i.succ)).natDegree = 2*(n+1) := by
      rw [((monic_X_sub_C _).pow 2).natDegree_mul hm, (monic_X_sub_C _).natDegree_pow,
        natDegree_X_sub_C, hd]
      omega
    have ht : (C (u 0) * (C 4 * X : ℂ[X])^(n+1)).natDegree <
        ((X - C 1)^2 * homogenize n (fun i => u i.succ)).natDegree := by
      rw [he]
      refine lt_of_le_of_lt (natDegree_C_mul_le ..) ?_
      refine lt_of_le_of_lt (natDegree_pow_le_of_le _ ((natDegree_C_mul_le ..).trans
        natDegree_X_le)) ?_
      omega
    rw [homogenize]
    refine ⟨(((monic_X_sub_C _).pow 2).mul hm).add_of_left (degree_lt_degree ht),
      (natDegree_add_eq_left_of_natDegree_lt ht).trans he, ?_⟩
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_sub, eval_pow, h0, mul_zero,
      zero_pow (Nat.succ_ne_zero _), add_zero, mul_one]
    ring

theorem A_leading (n : ℕ) (x : Index n → ℂ) :
    (A n x).Monic ∧ (A n x).natDegree = 2*n ∧ (A n x).coeff 0 = 1 := by
  obtain ⟨hm,hd,h0⟩ := homogenize_leading n (x ∘ Sum.inl)
  exact ⟨hm,hd,(coeff_zero_eq_eval_zero _).trans h0⟩

theorem A_neg_q_sq (n : ℕ) (x : Index n → ℂ) {z q : ℂ}
    (hq : q ≠ 0) (hz : 2*z = q + q⁻¹) :
    ((A n x).eval (-q))^2 = (4*q)^(2*n) * (site n z x).eval (-1) := by
  have h : (-q-1)^2 / (4*(-q)) = -(1+z)/2 := by
    have hz' : z = (q + q⁻¹) / 2 := by rw [← hz]; ring
    rw [hz']
    field_simp
    ring
  rw [A_eval n x (neg_ne_zero.mpr hq), h, site_neg_one, mul_pow, mul_neg,
    ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul, neg_sq]

theorem A_neg_exp_sq (n : ℕ) (x : Index n → ℂ) (η : ℂ) :
    ((A n x).eval (-exp (-η)))^2 =
      (4*exp (-η))^(2*n) * (site n (cosh η) x).eval (-1) := by
  apply A_neg_q_sq n x (exp_ne_zero _)
  rw [two_cosh, ← exp_neg, neg_neg, add_comm]

theorem A_homogeneous_sq (n : ℕ) (x : Index n → ℂ) (η : ℂ)
    (h : site n (cosh η) x = X^(2*n)) :
    ((A n x).eval (-exp (-η)))^2 = (4*exp (-η))^(2*n) := by
  rw [A_neg_exp_sq, h, eval_pow, eval_X, pow_mul (-1 : ℂ)]
  simp

end XXZ.Step37.FcWronskian
