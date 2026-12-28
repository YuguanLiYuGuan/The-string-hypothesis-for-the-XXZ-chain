import StringsIX.HighestIXSmaller

/-! Equality on the generating height and nonvanishing of each
successive raising coefficient. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

theorem absent (e v : ℂ) (xs : List Bool) (j : ℕ) (h : xs.length < j) :
    word c e false xs v j = 0 := by
  induction xs generalizing v j with
  | nil => exact ite_eq_right (by omega : ¬ j=0)
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [word_cons,act,ih _ _ (by omega),ih _ _ (by omega)]
    simp

def agrees (T U : Family c) (k : Fin c.s) : Prop :=
  ∀ a b, a+b+2=c.s → ∀ j i, T a b j i k = U a b j i k

theorem first (hp : c.p.Coprime c.s) (e v : ℂ) :
    agrees c (original c e v) (smaller c e v) c.topHeight := by
  intro a b hs j i
  by_cases hj : j+1<c.s
  · exact first_column c hp e v hs hj i
  have hx : entry c e (v+c.eta 0) a b j = 0 := by
    apply absent
    simp [basis];omega
  rw [smaller,hx,smul_zero,original]
  by_cases h : j+1=c.s
  · rw [h,Spin.p,c.last_zero,zero_smul]
  have hy : entry c e v (a+1) (b+1) (j+1) = 0 := by
    apply absent
    simp [basis];omega
  rw [hy,smul_zero]

variable {c}

theorem next_column (hp : c.p.Coprime c.s) {k l : Fin c.s} (hl : l.val=k.val+1) (M : Mat c.s)
    (i : Fin c.s) : (M * B c) i k = M i l * sinh (l.val*c.eta 0) ∧
      sinh (l.val*c.eta 0) ≠ 0 := by
  constructor
  · rw [Matrix.mul_apply,sum_eq_single l]
    · rw [B,b,ite_eq_left hl]
    · intro m _ hm
      rw [B,b,ite_eq_right (by exact fun h => hm (Fin.ext (h.trans hl.symm)) :
        ¬ m.val=k.val+1),mul_zero]
    simp
  rw [hl]
  exact c.midWeight_ne hp ⟨k.val,by omega⟩

#print axioms first
#print axioms next_column
end XXZ.StringsIX.Highest.Ends
end
