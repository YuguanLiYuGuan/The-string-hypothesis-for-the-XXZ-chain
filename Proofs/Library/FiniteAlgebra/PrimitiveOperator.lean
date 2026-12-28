import XXZ.PhaseThreePrimitiveRay
import XXZ.PhaseThreePrimitiveLineEquation

/-! The full normalized operator equation for positive real η.
As in PhysicalOperatorBaxterEquation.of_common_basis, the polynomial
identity is checked separately on each simultaneous eigenline. -/

noncomputable section
open Polynomial Matrix Complex Finset
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 Step60.Fusion

variable {n : ℕ} {q : ℂ} {Q : ℂ[X]} {v : Word n → ℂ}

theorem residual_of_ray (η : ℝ)
    (hr : ∀ u : FcParameter, OnLine n q v Q (ray η u.val)) :
    ∀ s, residual q v Q s = 0 := by
  intro s
  apply eq_of_infinite_eval_eq
  apply (ray_infinite η).mono
  rintro _ ⟨u,rfl⟩
  change Polynomial.eval _ _ = Polynomial.eval _ _
  rw [residual_eval, eval_zero, sub_eq_zero]
  exact congrFun (hr u) s

theorem onLine_of_residual (hr : ∀ s, residual q v Q s = 0) (y : ℂ) :
    OnLine n q v Q y := by
  unfold OnLine
  funext s
  have e := residual_eval q y v Q s
  rw [hr, eval_zero] at e
  exact sub_eq_zero.mp e.symm

theorem reconstructed_value (hq : q ≠ 0) (h : ‖q‖ < 1)
    (hr : ∀ s, residual q v Q s = 0) (hd : Q.natDegree ≤ 2*n) (y : ℂ) :
    Q.coeff 0 • (A n q y *ᵥ v) = Q.eval y • v := by
  rw [A, sum_mulVec, Finset.smul_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_mulVec, smul_comm (Q.coeff 0),
    reconstructed_eigen hq h hr (Nat.le_of_lt_succ (mem_range.mp hj)),
    smul_smul, mul_comm]

theorem full_on_line (hq : q ≠ 0) (h : ‖q‖ < 1)
    (hr : ∀ s, residual q v Q s = 0) (hv : v ≠ 0)
    (hQ : Q ≠ 0) (hd : Q.natDegree ≤ 2*n) (y : ℂ) :
    (S n q y * A n q (q^2*y)) *ᵥ v =
      ((leftFactor (2*n) q).eval y • A n q y +
       (rightFactor (2*n) q).eval y • A n q (q^4*y)) *ᵥ v := by
  have hn := residual_constant_ne hq h hr hv hQ hd
  apply smul_right_injective _ hn
  have he := reconstructed_value hq h hr hd
  dsimp only
  rw [← mulVec_mulVec, ← mulVec_smul, he, mulVec_smul,
    add_mulVec, smul_mulVec, smul_mulVec, smul_add,
    smul_comm (Q.coeff 0), he, smul_comm (Q.coeff 0), he, smul_smul, smul_smul,
    ← add_smul]
  exact onLine_of_residual hr y

theorem norm_exp_small {η : ℝ} (hη : 0 < η) : ‖exp (-(η:ℂ))‖ < 1 := by
  rw [norm_exp, neg_re, ofReal_re, Real.exp_lt_one_iff]
  exact neg_neg_of_pos hη

theorem normalized_full (n : ℕ) {η : ℝ} (hη : 0 < η) :
    FullEquation n (exp (-(η:ℂ))) := by
  let q := exp (-(η:ℂ))
  have hq : q ≠ 0 := exp_ne_zero _
  have h : ‖q‖ < 1 := norm_exp_small hη
  obtain ⟨v,τ,P,hP⟩ := real_basis_baxter n hη
  let R := fun i => centered n (P i)
  have hr (i : Word n) : ∀ s, residual q (v i) (R i) s = 0 :=
    residual_of_ray η (onLine_ray hη (hP i).2.1 (hP i).2.2.1 (hP i).2.2.2)
  have hd (i) : (R i).natDegree ≤ 2*n := centered_degree n (P i)
  have hn (i) : R i ≠ 0 := centered_ne (hP i).1 (hP i).2.1
  have hb (M N : Sq n ℂ) (he : ∀ i, M *ᵥ v i = N *ᵥ v i) : M = N := by
    apply sub_eq_zero.mp
    apply zero_of_span _ v v.span_eq
    intro i
    rw [sub_mulVec, he, sub_self]
  refine ⟨normalizedBaxter_zero n q, ?_, ?_⟩
  · intro k hk
    apply hb
    intro i
    apply smul_right_injective _
      (residual_constant_ne hq h (hr i) (v.ne_zero i) (hn i) (hd i))
    dsimp only
    rw [reconstructed_eigen hq h (hr i) (Nat.sub_le _ _),
      reconstructed_eigen hq h (hr i) hk]
    exact congrArg (· • v i) (centered_coeff (hP i).2.1 hk)
  · intro y
    exact hb _ _ fun i => full_on_line hq h (hr i) (v.ne_zero i) (hn i) (hd i) y

end XXZ.Step61.Fixed.Comparison
