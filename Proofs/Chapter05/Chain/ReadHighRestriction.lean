import ReadHighSplit

/-! Explicit product on all auxiliary words, left to right with increasing
argument. The restricted action uses the unnormalised symmetric basis.
The same E occurs in every factor. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 1400000
variable (c : Resonance.Model)

open Bethe
variable {n : ℕ}

def fullR (e v : ℂ) (x y : Fin n → Bool) : Mat c.s :=
  (List.ofFn fun j : Fin n => step c e (v+j.val*c.eta 0) (x j) (y j)).prod

theorem fullR_cons (e v : ℂ) (x y : Fin n → Bool) (a b : Bool) :
    fullR c e v (Fin.cons a x : Fin (n+1) → Bool) (Fin.cons b y) =
      step c e v a b * fullR c e (v+c.eta 0) x y := by
  have h (i : ℕ) : v+((i+1:ℕ):ℂ)*c.eta 0 = v+c.eta 0+i*c.eta 0 := by push_cast; ring
  simp only [fullR,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    Nat.cast_zero,zero_mul,add_zero,h,List.prod_cons]

theorem down_cons (x : Fin n → Bool) (a : Bool) :
    Spin.down (Fin.cons a x : Fin (n+1) → Bool) = total a (Spin.down x) := by
  apply Fin.ext
  change numberDown (Fin.cons a x : Fin (n+1) → Bool) = numberDown x + a.toNat
  rw [numberDown,Fin.sum_univ_succ]
  cases a <;> simp [numberDown,add_comm]

theorem high_restriction (e v : ℂ) (x : Fin n → Bool) (f : Fin (n+1) → Mat c.s) :
    (∑ y : Fin n → Bool, fullR c e v x y * f (Spin.down y)) =
    ∑ j, R c e v n (Spin.down x) j * f j := by
  induction n generalizing v with
  | zero =>
    have hd (z : Fin 0 → Bool) : Spin.down z = 0 := by apply Fin.ext; simp
    simp [fullR,hd,R_zero]
  | succ n ih =>
    obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective x
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,fullR_cons,down_cons,Matrix.mul_assoc,← Finset.mul_sum]
    have ht := congrFun (congrFun (congrFun (split_auxiliary c e v (fun _ => f)) a)
      false) (Spin.down x)
    refine Eq.trans ?_ ht.symm
    simp only [firstR,separate,auxiliary]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact congrArg (step c e v a b * ·) (ih (v+c.eta 0) x (fun i => f (total b i)))

#print axioms high_restriction
end XXZ.StringsIX.Highest.Ends.Reading
end
