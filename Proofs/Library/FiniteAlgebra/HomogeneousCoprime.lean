import XXZ.FcWronskianDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Step 65, factor §1, last paragraph following (4). The variables
are z = Δ and Y = sinh(v)^2. This proof includes a drop in the
degree of T, and does not require the fibre to be reduced. -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Homogeneous
open Step37.FcWronskian
variable {n : ℕ} {z a : ℂ} {x : Index n → ℂ}

/-- At coincident shifted arguments the divided difference still vanishes:
use the two affine remainders, not division by their argument difference. -/
theorem image_zero (H : site n z x = X^(2*n))
    (hq : (Q n x).eval a = 0) (ht : (T n x).eval a = 0)
    {b : ℂ} (hp : (b-(z-1)/2)^2 = a * (2*z*b+(z-1)-a)) : b = 0 := by
  let w := 2*z*b+(z-1)-a
  have hs : (argSum z).eval b = a+w := by
    simp only [argSum,eval_add,eval_mul,eval_C,eval_X,w]
    ring
  have hprod : (argProd z).eval b = a*w := by
    simpa only [argProd,eval_pow,eval_sub,eval_X,eval_C] using hp
  rw [Q,reduce_spec hs hprod] at hq
  rw [T,reduce_spec hs hprod] at ht
  have he := congrArg (fun p : ℂ[X] => p.eval b) H
  dsimp only [site] at he
  rw [eval_add, eval_mul, product_spec hs hprod, reduce_spec hs hprod, hq,
    zero_mul,zero_add,eval_pow,eval_X] at he
  have hd : (divided (reduce z n 0 (x ∘ Sum.inr))
      (reduce z n 1 (x ∘ Sum.inl))).eval b = 0 := by
    rw [divided,eval_sub,eval_mul,eval_mul]
    linear_combination (reduce z n 0 (x ∘ Sum.inr)).1.eval b * hq -
      (reduce z n 1 (x ∘ Sum.inl)).1.eval b * ht
  rw [hd,mul_zero] at he
  exact eq_zero_of_pow_eq_zero he.symm

theorem no_common (hz : z^2 ≠ 1) (H : site n z x = X^(2*n))
    (hq : (Q n x).eval a = 0) (ht : (T n x).eval a = 0) : False := by
  let c := (z-1)/2 + z*a
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (c^2-(a-(z-1)/2)^2) (by decide : 0<2)
  have h1 : c+w = 0 := by
    apply image_zero H hq ht
    unfold c at *
    linear_combination hw
  have he : (a-(z-1)/2)^2 = 0 := by
    linear_combination hw + (c-w)*h1
  have ha := sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)
  have h2 : z^2-1 = 0 := by
    apply image_zero H hq ht
    rw [ha]
    ring
  exact hz (sub_eq_zero.mp h2)

theorem coprime (hz : z^2 ≠ 1) (H : site n z x = X^(2*n)) :
    IsCoprime (Q n x) (T n x) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro a
  by_cases h : (Q n x).eval a = 0
  · right
    exact fun h' => no_common hz H h (by simpa using h')
  · left; simpa using h

theorem det_sylvester (hz : z^2 ≠ 1) (H : site n z x = X^(2*n)) :
    (sylvester (Q n x) (T n x) n n).det =
      resultant (Q n x) (T n x) (Q n x).natDegree (T n x).natDegree ∧
    (sylvester (Q n x) (T n x) n n).det ≠ 0 := by
  obtain ⟨hm,hd⟩ := Q_leading n x
  have ht : (T n x).natDegree ≤ n := natDegree_le_of_degree_le (T_degree_lt n x).le
  have hc : (Q n x).coeff n = 1 := input_top _ _ _
  have he : resultant (Q n x) (T n x) n n =
      resultant (Q n x) (T n x) (Q n x).natDegree (T n x).natDegree := by
    have h := resultant_add_right_deg (Q n x) (T n x) n (T n x).natDegree
      (n - (T n x).natDegree) le_rfl
    rw [Nat.add_sub_of_le ht, hc, one_pow, one_mul] at h
    rw [hd]
    exact h
  exact ⟨he,fun h => resultant_ne_zero _ _ (coprime hz H) (he.symm.trans h)⟩

end XXZ.Step65.Homogeneous
