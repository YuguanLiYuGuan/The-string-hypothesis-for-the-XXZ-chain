import StringsIX.HighestIXSymmetric

/-! On input height zero the last down output must receive a down
input. Strip it off without dividing by any spectral factor. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

theorem at_zero (e v : ℂ) (y : Bool) (i : Fin c.s) :
    step c e v true y i c.topHeight =
    if y then if i=c.topHeight then sinh v else 0 else 0 := by
  cases y
  · rw [lower]
    exact ite_eq_right (by change ¬ 0 = i.val+1;omega)
  rw [d,Matrix.diagonal_apply]
  by_cases h : i=c.topHeight
  · subst i; simp [Resonance.Model.topHeight]
  simp [h]

def shiftedEnd (v : ℂ) (xs : List Bool) := sinh (v+xs.length*c.eta 0)

theorem snoc (e : ℂ) (xs : List Bool) (v : ℂ) (j : ℕ) (i : Fin c.s) :
    word c e false (xs++[true]) v j i c.topHeight =
    if j=0 then 0 else shiftedEnd c v xs * word c e false xs v (j-1) i c.topHeight := by
  induction xs generalizing v i j with
  | nil =>
    simp only [List.nil_append,word_cons,act,show ∀ t k, word c e false [] t k =
        if k=0 then 1 else 0 from fun _ _ => rfl]
    cases j with
    | zero => simp [at_zero]
    | succ j =>
      cases j with
      | zero => simp [at_zero,shiftedEnd,Matrix.one_apply]
      | succ j => simp
  | cons x xs ih =>
    have hs : shiftedEnd c v (x::xs)=shiftedEnd c (v+c.eta 0) xs := by
      simp only [shiftedEnd,List.length_cons,Nat.cast_add,Nat.cast_one]
      congr 1; ring
    rw [List.cons_append,word_cons,word_cons,act,act,hs]
    cases j with
    | zero =>
      simp [Matrix.mul_apply,ih]
    | succ j =>
      cases j with
      | zero =>
        simp [Matrix.mul_apply,ih,mul_left_comm (shiftedEnd c (v+c.eta 0) xs),mul_sum]
      | succ j =>
        simp [Matrix.mul_apply,ih,mul_left_comm (shiftedEnd c (v+c.eta 0) xs),mul_sum,mul_add]

theorem strip (e v : ℂ) (a b j : ℕ) (i : Fin c.s) :
    word c e false (List.replicate a false ++ List.replicate b true) v j i c.topHeight =
      if b ≤ j then seg (c.eta 0) (v+a*c.eta 0) b *
        fused c e v false a (j-b) i c.topHeight else 0 := by
  induction b generalizing j with
  | zero => simp [seg,constant_word]
  | succ b ih =>
    rw [List.replicate_succ',←List.append_assoc,snoc]
    cases j with
    | zero => simp
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero j),Nat.add_sub_cancel,ih,seg_next]
      simp only [shiftedEnd,List.length_append,List.length_replicate,Nat.cast_add,
        add_mul,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
      split <;> ring

#print axioms snoc
#print axioms strip
end XXZ.StringsIX.Highest.Ends
end
