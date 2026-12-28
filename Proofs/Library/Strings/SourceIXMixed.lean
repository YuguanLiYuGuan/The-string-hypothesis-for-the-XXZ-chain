import StringsIX.SourceIXChanges

/-! Opposite spin changes. Both cutoffs have already been incorporated
into the products bc and cb. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


theorem exchange_pair (v u a b η : ℂ) :
    sinh (u-v) * (sinh a * sinh (b+η)) + sinh η * (sinh (u+a) * sinh (v+b)) =
    sinh (u-v) * (sinh b * sinh (a+η)) + sinh η * (sinh (v+a) * sinh (u+b)) := by
  have h := Spin.difference a b η
  have k := Spin.difference (u+b) (v+b) (a-b)
  rw [show u+b+(a-b)=u+a by ring, show v+b+(a-b)=v+a by ring,
    add_sub_add_right_eq_sub] at k
  linear_combination sinh (u-v)*h - sinh η*k

theorem mixed (e u v : ℂ) (x : Bool) :
    equation c e u v x (!x) (!x) x := by
  have hn : x ≠ !x := by cases x <;> decide
  simp only [equation,ite_eq_right hn,ite_eq_right hn.symm]
  have h (i : Fin c.s) := exchange_pair v u (i.val*c.eta 0)
    (e/2-i.val*c.eta 0) (c.eta 0)
  cases x <;> simp only [Bool.not_false,Bool.not_true,bc,cb,Ends.a,Ends.d]
  all_goals
    ext i k
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_mul,Matrix.diagonal_apply,
      smul_eq_mul,show e/2+c.eta 0-i.val*c.eta 0=e/2-i.val*c.eta 0+c.eta 0 by ring,
      show u+e/2-i.val*c.eta 0=u+(e/2-i.val*c.eta 0) by ring,
      show v+e/2-i.val*c.eta 0=v+(e/2-i.val*c.eta 0) by ring]
    by_cases he : i=k
    · simp only [ite_eq_left he]
      first | linear_combination h i | linear_combination -(h i)
    simp [he]

#print axioms exchange_pair
#print axioms mixed
end XXZ.StringsIX.Highest.Exchange
end
