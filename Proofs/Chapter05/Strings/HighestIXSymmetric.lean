import StringsIX.HighestIXExterior
import StringsIX.HighestIXQuotient

/-! Contraction of the symmetric input preserves the symmetric
subspace. Relative Hamming weight is counted from either input
endpoint. We can therefore read both endpoint outputs directly. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

def act (e v : ℂ) (o x : Bool) (w : ℕ → Mat c.s) (j : ℕ) :=
  step c e v x o * w j + if j=0 then 0 else step c e v x (!o) * w (j-1)

theorem swap (e v : ℂ) (o : Bool) (w : ℕ → Mat c.s) (j : ℕ) :
    act c e v o true (act c e (v+c.eta 0) o false w) j =
    act c e v o false (act c e (v+c.eta 0) o true w) j := by
  have h := equal_pair c e v o
  have h' := equal_pair c e v (!o)
  have ha : diff c e v o (!o) + diff c e v (!o) o = 0 := by
    cases o <;> simp [du,ud]
  unfold diff at h h' ha
  have hb := sub_eq_zero.mp h
  have hc := sub_eq_zero.mp h'
  cases j with
  | zero =>
    simp only [act,ite_true,add_zero,← Matrix.mul_assoc,hb]
  | succ j =>
    have hm := congrArg (fun M : Mat c.s => M * w j) ha
    simp only [add_mul,sub_mul,zero_mul] at hm
    cases j with
    | zero =>
      simp only [act,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,add_zero,
        mul_add,← Matrix.mul_assoc,hb]
      linear_combination (norm:=abel) hm
    | succ j =>
      simp only [act,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,mul_add,
        ← Matrix.mul_assoc,hb,hc]
      linear_combination (norm:=abel) hm

def word (e : ℂ) (o : Bool) (xs : List Bool) : ℂ → ℕ → Mat c.s :=
  xs.foldr (fun x rest v => act c e v o x (rest (v+c.eta 0)))
    (fun _ j => if j = 0 then 1 else 0)

theorem word_cons (e v : ℂ) (o x : Bool) (xs : List Bool) :
    word c e o (x::xs) v = act c e v o x (word c e o xs (v+c.eta 0)) := rfl

theorem perm (e : ℂ) (o : Bool) {xs ys : List Bool} (h : xs.Perm ys) (v : ℂ) :
    word c e o xs v = word c e o ys v := by
  induction h generalizing v with
  | nil => rfl
  | cons x _ ih => rw [word_cons,word_cons,ih]
  | swap x y l =>
    rw [word_cons,word_cons,word_cons,word_cons]
    funext j
    cases x <;> cases y
    · rfl
    · exact swap c e v o _ j
    · exact (swap c e v o _ j).symm
    rfl
  | trans _ _ iu iv => exact (iu v).trans (iv v)

theorem constant_word (e v : ℂ) (x : Bool) (m j : ℕ) :
    word c e x (List.replicate m x) v j = fused c e v x m j := by
  induction m generalizing v j with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, word_cons,act,ih,ih,fused_next]

theorem endpoint (hp : c.p.Coprime c.s) (e v : ℂ) (x : Bool) (j : ℕ) :
    word c e x (List.replicate c.s x) v j =
      if j = 0 then Matrix.diagonal (fun i : Fin c.s => c.phase^i.val * vacuum c e v x)
      else 0 := by rw [constant_word,extreme c hp]

#print axioms perm
#print axioms endpoint
end XXZ.StringsIX.Highest.Ends
end
