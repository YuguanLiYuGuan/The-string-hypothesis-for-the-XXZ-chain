import StringsIX.SourceIXVertex

/-! The four one-spin-change entries in RLL. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1250000

variable (c : Resonance.Model) {n : ℕ}


def equation (e u v : ℂ) (x y a b : Bool) : Prop :=
    (if x=y then sinh (u-v+c.eta 0) • (step c e u x a * step c e v y b)
     else sinh (u-v) • (step c e u x a * step c e v y b) +
       sinh (c.eta 0) • (step c e u y a * step c e v x b)) =
    (if a=b then sinh (u-v+c.eta 0) • (step c e v y b * step c e u x a)
     else sinh (u-v) • (step c e v y b * step c e u x a) +
       sinh (c.eta 0) • (step c e v y a * step c e u x b))

theorem out1 (e u v : ℂ) (x : Bool) :
    equation c e u v x x x (!x) := by
  have hn : x ≠ !x := by cases x <;> decide
  simp only [equation,eq_self,ite_true,ite_eq_right hn,diag]
  ext i k
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Ends.flip]
  by_cases h : (levels c x i).val = (levels c x k).val+1
  · obtain ⟨h₁,h₂⟩ := band_change c e x i k h
    simp only [ite_eq_left h]
    rw [h₁]
    simp only [← add_assoc]
    linear_combination sinh (position c e x i) * first_identity u v (point c e x i) (c.eta 0)
  simp [h]

theorem out2 (e u v : ℂ) (x : Bool) :
    equation c e u v x x (!x) x := by
  have hn : x ≠ !x := by cases x <;> decide
  simp only [equation,eq_self,ite_true,ite_eq_right hn.symm,diag]
  ext i k
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Ends.flip]
  by_cases h : (levels c x i).val = (levels c x k).val+1
  · obtain ⟨h₁,h₂⟩ := band_change c e x i k h
    simp only [ite_eq_left h]
    rw [h₁]
    simp only [← add_assoc]
    linear_combination sinh (position c e x i) * second_identity u v (point c e x i) (c.eta 0)
  simp [h]

theorem in1 (e u v : ℂ) (x : Bool) :
    equation c e u v x (!x) (!x) (!x) := by
  have hn : x ≠ !x := by cases x <;> decide
  simp only [equation,eq_self,ite_true,ite_eq_right hn,diag]
  ext i k
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Ends.flip]
  by_cases h : (levels c x i).val = (levels c x k).val+1
  · obtain ⟨h₁,h₂⟩ := band_change c e x i k h
    simp only [ite_eq_left h]
    rw [show point c e (!x) i=point c e (!x) k+c.eta 0 by rw [h₂,sub_add_cancel]]
    simp only [← add_assoc]
    linear_combination -sinh (position c e x i) * second_identity u v (point c e (!x) k) (c.eta 0)
  simp [h]

theorem in2 (e u v : ℂ) (x : Bool) :
    equation c e u v (!x) x (!x) (!x) := by
  have hn : x ≠ !x := by cases x <;> decide
  simp only [equation,eq_self,ite_true,ite_eq_right hn.symm,diag]
  ext i k
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Ends.flip]
  by_cases h : (levels c x i).val = (levels c x k).val+1
  · obtain ⟨h₁,h₂⟩ := band_change c e x i k h
    simp only [ite_eq_left h]
    rw [show point c e (!x) i=point c e (!x) k+c.eta 0 by rw [h₂,sub_add_cancel]]
    simp only [← add_assoc]
    linear_combination -sinh (position c e x i) * first_identity u v (point c e (!x) k) (c.eta 0)
  simp [h]

#print axioms out1
#print axioms out2
#print axioms in1
#print axioms in2
end XXZ.StringsIX.Highest.Exchange
end
