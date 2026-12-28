import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! §2, the constant in the Wronskian relation. In exponential
coordinates cancel the common reflection factor BEFORE translating.
The two remaining factors at shifts zero and one are coprime,
including at the primitive second root. -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open Polynomial
variable {p d : ℂ[X]} {a : ℂ} {n : ℕ}

def base (n : ℕ) : ℂ[X] := (X-C 1)^n

def scale (a : ℂ) (p : ℂ[X]) := p.comp (C a * X)

theorem eval_scale (a x : ℂ) (p : ℂ[X]) :
    (scale a p).eval x = p.eval (a*x) := by simp [scale,eval_comp]

theorem coprime (ha : a ≠ 1) (n : ℕ) : IsCoprime (base n) (scale a (base n)) := by
  unfold base scale
  rw [pow_comp,sub_comp,X_comp,C_comp]
  apply IsCoprime.pow
  refine ⟨-C ((a-1)⁻¹) * C a,C ((a-1)⁻¹),?_⟩
  have h : C (R:=ℂ) ((a-1)⁻¹) * (C a - C 1) = 1 := by
    rw [← map_sub,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ha),map_one]
  exact Eq.trans (by simp only [map_one]; ring) h

theorem eq_scale (p d : ℂ[X]) (a : ℂ)
    (he : ∀ x : ℂ, x ≠ 0 → p.eval x * d.eval (a*x) = p.eval (a*x) * d.eval x) :
    p * scale a d = scale a p * d := by
  letI : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono ?_
  intro x hx
  change _ = _
  simp only [eval_mul,eval_scale]
  exact he x hx.2

theorem of_shift (ha : a ≠ 1) (hp : p.natDegree ≤ n)
    (he : p * scale a (base n) = scale a p * base n) :
    ∃ c : ℂ, p = base n * C c := by
  obtain ⟨q,rfl⟩ := (coprime ha n).dvd_of_dvd_mul_right (y := p)
    (he.symm ▸ dvd_mul_left _ _)
  by_cases hq : q = 0
  · exact ⟨0,by rw [hq,map_zero]⟩
  have hn : base n ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [natDegree_mul hn hq,base,natDegree_pow,natDegree_X_sub_C,mul_one] at hp
  exact ⟨_,congrArg (base n * ·) (eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0))⟩

def reflect : ℂ[X] := (X-C 1)*(X-C (-1))

theorem cancel_reflect (ha : a ≠ 1) (hp : p.natDegree ≤ n+2)
    (h₁ : p.eval 1 = 0) (h₂ : p.eval (-1) = 0)
    (he : p * scale a (reflect * base n) = scale a p * (reflect * base n)) :
    ∃ c : ℂ, p = (reflect * base n) * C c := by
  obtain ⟨r,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot p 1 from h₁)
  rw [eval_mul,eval_sub,eval_X,eval_C] at h₂
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot r (-1) from
    (mul_eq_zero.mp h₂).resolve_left (by norm_num))
  rw [← mul_assoc] at hp he ⊢
  change (reflect*q).natDegree ≤ n+2 at hp
  change reflect*q * scale a (reflect*base n) = scale a (reflect*q)*(reflect*base n) at he
  have hr : reflect ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hq : q.natDegree ≤ n := by
    by_cases h : q = 0
    · simp [h]
    rw [natDegree_mul hr h,reflect,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C,natDegree_X_sub_C] at hp
    omega
  have hz : scale a reflect ≠ 0 := by
    intro h
    have h' := eval_scale a 0 reflect
    rw [h,eval_zero,mul_zero] at h'
    norm_num [reflect] at h'
  have hc : q * scale a (base n) = scale a q * base n := by
    have sm (x y : ℂ[X]) : scale a (x*y) = scale a x * scale a y := mul_comp _ _ _
    rw [sm,sm] at he
    apply mul_left_cancel₀ (mul_ne_zero hr hz)
    linear_combination he
  obtain ⟨c,rfl⟩ := of_shift ha hq hc
  exact ⟨c,(mul_assoc ..).symm⟩

#print axioms coprime
#print axioms eq_scale
#print axioms of_shift
#print axioms cancel_reflect
end XXZ.StringsIX.Wronskian
end
