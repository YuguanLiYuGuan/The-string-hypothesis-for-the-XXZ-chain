import ProofLimitLeading
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-! §2, line 232. A drop of k powers of exp(2u) multiplies one shift
factor by q^(2k) and the other by its inverse. The exceptional sets
for all such drops lie in one proper algebraic set. -/
noncomputable section
namespace XXZ.Annals55.RegularLimit

open MvPolynomial

def changes (a b q : ℂ) (k : ℕ) : Prop :=
  a+b ≠ a * q^(2*k) + b / q^(2*k)

private theorem change_of_ne {a b q : ℂ} {k : ℕ} (hq : q ≠ 0)
    (h : (q^(2*k)-1)*(a*q^(2*k)-b) ≠ 0) : changes a b q k := by
  intro he
  apply h
  have hz : (a+b)*q^(2*k) = a*q^(2*k)*q^(2*k)+b := by
    rw [he,add_mul,div_mul_cancel₀ _ (pow_ne_zero _ hq)]
  linear_combination -hz

private theorem two_pow {k : ℕ} (hk : 0 < k) : (2:ℂ)^(2*k)-1 ≠ 0 := by
  apply sub_ne_zero.mpr
  exact_mod_cast (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (show 2*k ≠ 0 by omega)).ne'

private abbrev Ring4 := MvPolynomial (Fin 4) ℂ

private def diff (a b : Ring4) (k : ℕ) :=
  ((X 0)^(2*k)-1)*(a*(X 0)^(2*k)-b)

private def prodDiff (a b : Ring4) (M : ℕ) :=
  ∏ k ∈ Finset.range M, diff a b (k+1)

private theorem well (a b : Ring4) (M : ℕ) (y : Fin 4 → ℂ)
    (hy : eval y (prodDiff a b M) ≠ 0) (hq : y 0 ≠ 0) :
    ∀ k, 1 ≤ k → k ≤ M → changes (eval y a) (eval y b) (y 0) k := by
  rw [prodDiff,map_prod,Finset.prod_ne_zero_iff] at hy
  rintro (_|k) hk hM
  · omega
  apply change_of_ne hq
  simpa only [diff,map_mul,map_sub,map_pow,map_one,eval_X] using hy k (Finset.mem_range.mpr hM)

private theorem regular (a b : Ring4) (M : ℕ) (y : Fin 4 → ℂ)
    (hq : y 0 = 2) (ha : eval y a ≠ 0) (hb : eval y b = 0) :
    eval y (prodDiff a b M) ≠ 0 := by
  rw [prodDiff,map_prod,Finset.prod_ne_zero_iff]
  intro k _
  simp only [diff,map_mul,map_sub,map_pow,map_one,eval_X,hq,hb,sub_zero]
  exact mul_ne_zero (two_pow (Nat.succ_pos k)) (mul_ne_zero ha (pow_ne_zero _ two_ne_zero))

/-- Coordinates are exp η, twist, and the two boundary ratios.
The same nonzero polynomial excludes every collision in both sectors. -/
theorem degree_changes (L M : ℕ) :
    ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧ ∀ y : Fin 4 → ℂ, eval y p ≠ 0 →
      ∀ k, 1 ≤ k → k ≤ M →
        changes (y 0 ^ (L-M)) (y 1 * y 0 ^ M) (y 0) k ∧
        changes (boundaryCoeff (y 2) (y 3) * y 0 ^ (2*(L-M)))
          (boundaryCoeff (-(y 2)) (-(y 3)) * y 0 ^ (2*M)) (y 0) k := by
  let a : Ring4 := X 0 ^ (L-M)
  let b : Ring4 := X 1 * X 0 ^ M
  let c : Ring4 := ((1+X 2)*(1+X 3)*C (4:ℂ)⁻¹) * X 0 ^ (2*(L-M))
  let d : Ring4 := ((1+ -X 2)*(1+ -X 3)*C (4:ℂ)⁻¹) * X 0 ^ (2*M)
  let p : Ring4 := X 0 * prodDiff a b M * prodDiff c d M
  refine ⟨p,?_,?_⟩
  · let y : Fin 4 → ℂ := ![2,0,1,1]
    have hq : y 0 = 2 := by simp [y]
    have ha : eval y a ≠ 0 := by simp [a,hq]
    have hb : eval y b = 0 := by simp [b,y]
    have hc : eval y c ≠ 0 := by norm_num [c,y]
    have hd : eval y d = 0 := by norm_num [d,y]
    have hp : eval y p ≠ 0 := by
      simp only [p,map_mul,eval_X]
      exact mul_ne_zero (mul_ne_zero (hq.trans_ne two_ne_zero) (regular a b M y hq ha hb))
        (regular c d M y hq hc hd)
    intro he
    exact hp (by rw [he,map_zero])
  intro y hy k hk hM
  simp only [p,map_mul,eval_X,ne_eq,mul_eq_zero,not_or] at hy
  have h₁ := well a b M y hy.1.2 hy.1.1 k hk hM
  have h₂ := well c d M y hy.2 hy.1.1 k hk hM
  simpa only [a,b,c,d,map_add,map_mul,map_pow,map_one,map_neg,eval_X,eval_C,
    boundaryCoeff,div_eq_mul_inv] using And.intro h₁ h₂

#print axioms degree_changes

end XXZ.Annals55.RegularLimit

