import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! In the variable X = exp(2u) both Baxter conventions have a
polynomial bound with the two ends controlled by a single degree.
Use an existential representation, so there is no need to choose roots. -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open Polynomial Complex Finset
variable {n m : ℕ} {f g : ℂ → ℂ}
set_option maxHeartbeats 1000000

def Span (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ u : ℂ, p.eval (exp (2*u)) = exp u ^ n * f u

theorem Span.const (c : ℂ) : Span 0 (fun _ => c) :=
  ⟨C c, by simp, by simp⟩

theorem Span.zero (n : ℕ) : Span n (fun _ => 0) :=
  ⟨0, by simp, by simp⟩

theorem Span.mul (hf : Span n f) (hg : Span m g) : Span (n+m) (fun u => f u * g u) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hg⟩ := hg
  refine ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun u => ?_⟩
  rw [eval_mul,he,hg,pow_add]
  ring

theorem Span.smul (hf : Span n f) (c : ℂ) : Span n (fun u => c * f u) := by
  simpa only [zero_add] using (Span.const c).mul hf

theorem Span.add (hf : Span n f) (hg : Span n g) : Span n (fun u => f u + g u) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hg⟩ := hg
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),
    fun u => by rw [eval_add,he,hg,mul_add]⟩

theorem Span.sub (hf : Span n f) (hg : Span n g) : Span n (fun u => f u - g u) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem Span.pow (hf : Span n f) (k : ℕ) : Span (k*n) (fun u => f u ^ k) := by
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨p^k,natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp),fun u => ?_⟩
  rw [eval_pow,he,mul_pow,← pow_mul,Nat.mul_comm n]

theorem Span.sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, Span n (F i)) : Span n (fun u => ∑ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Span.zero n)
  | @insert i s hi ih =>
    have ha := (h i (mem_insert_self ..)).add (ih fun k hk => h k (mem_insert_of_mem hk))
    simpa only [sum_insert hi] using ha

theorem Span.shift (hf : Span n f) (c : ℂ) : Span n (fun u => f (u+c)) := by
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨C ((exp c ^ n)⁻¹) * p.comp (C (exp (2*c)) * X),?_,fun u => ?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add,natDegree_comp]
    have hd : (C (exp (2*c)) * X).natDegree ≤ 1 := by
      apply natDegree_mul_le.trans
      simp
    exact (Nat.mul_le_mul hp hd).trans_eq (mul_one _)
  rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,← exp_add,add_comm (2*c),
    ← mul_add,he,exp_add,mul_pow]
  field_simp

theorem Span.sinh : Span 1 Complex.sinh := by
  refine ⟨(X-C 1)*C (1/2),?_,fun u => ?_⟩
  · apply natDegree_mul_le.trans
    simp only [natDegree_X_sub_C,natDegree_X_add_C,natDegree_C,add_zero,le_refl]
  have h : exp u * exp (-u) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  rw [eval_mul,eval_sub,eval_X,eval_C,eval_C,two_mul,exp_add,pow_one,Complex.sinh]
  linear_combination h/2

theorem Span.cosh : Span 1 Complex.cosh := by
  refine ⟨(X+C 1)*C (1/2),?_,fun u => ?_⟩
  · apply natDegree_mul_le.trans
    simp only [natDegree_X_sub_C,natDegree_X_add_C,natDegree_C,add_zero,le_refl]
  have h : exp u * exp (-u) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  rw [eval_mul,eval_add,eval_X,eval_C,eval_C,two_mul,exp_add,pow_one,Complex.cosh]
  linear_combination -h/2

#print axioms Span.mul
#print axioms Span.pow
#print axioms Span.sum
#print axioms Span.shift
#print axioms Span.sinh
#print axioms Span.cosh
end XXZ.StringsIX.Wronskian
end
