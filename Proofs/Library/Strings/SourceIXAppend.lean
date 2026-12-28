import StringsIX.SourceIXLocal

/-! Adding the fundamental auxiliary space on the right in the order of the fusion recursion. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


theorem append_one (e v : ℂ) (xs : List Bool) (y : Bool) (j : ℕ) :
    word c e false (xs++[y]) v j =
      word c e false xs v j * step c e (v+xs.length*c.eta 0) y false +
      if j=0 then 0 else
        word c e false xs v (j-1) * step c e (v+xs.length*c.eta 0) y true := by
  induction xs generalizing v j with
  | nil =>
    have hw (t : ℂ) (k : ℕ) : word c e false [] t k = if k=0 then 1 else 0 := rfl
    simp only [List.nil_append,word_cons,Ends.act,hw,List.length_nil]
    cases j <;> simp [ite_mul]
  | cons x xs ih =>
    have h : v+((x::xs).length:ℂ)*c.eta 0 = v+c.eta 0+xs.length*c.eta 0 := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    rw [List.cons_append,word_cons,word_cons,h]
    cases j with
    | zero =>
      simp only [Ends.act,ite_true,ih,add_zero,Matrix.mul_assoc]
    | succ j =>
      simp only [Ends.act,ih,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
      split <;> simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,
        Matrix.zero_mul,Matrix.mul_zero] <;> abel

def blockEntry (e v : ℂ) (m k : ℕ) := Ends.entry c e v (m-k) k

theorem output (e v : ℂ) (m k : ℕ) (hk : k ≤ m) (b : Bool) (j : ℕ) :
    blockEntry c e v (m+1) (k+b.toNat) j =
    blockEntry c e v m k j * step c e (v+m*c.eta 0) b false +
    if j=0 then 0 else
      blockEntry c e v m k (j-1) * step c e (v+m*c.eta 0) b true := by
  have hl : (Ends.basis (m-k) k).length = m := by simp [Ends.basis]; omega
  have hp : (Ends.basis (m+1-(k+b.toNat)) (k+b.toNat)).Perm
      (Ends.basis (m-k) k ++ [b]) := by
    cases b
    · rw [Bool.toNat_false,Nat.add_zero k,show m+1-k=m-k+1 by omega]
      simp only [Ends.basis,List.replicate_succ,List.cons_append]
      exact (List.perm_append_singleton _ _).symm
    · rw [Bool.toNat_true, Nat.add_sub_add_right]
      simp only [Ends.basis,List.replicate_succ]
      rw [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_singleton _ _).symm
  unfold blockEntry Ends.entry
  rw [Ends.perm c e false hp v,append_one,hl]

theorem outside (e v : ℂ) (m k : ℕ) (hk : k ≤ m) :
    blockEntry c e v m k (m+1) = 0 := by
  exact absent c e v _ _ (by simp [Ends.basis];omega)

#print axioms append_one
#print axioms output
#print axioms outside
end XXZ.StringsIX.Highest.Join
end
