import StringsIX.HighestIXIterate

/-! Apply the local relation to all output words. Symmetry allows
us to choose the ordering with all up spins preceding down spins. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

theorem head_up (e v : ℂ) (a b : ℕ) : entry c e v (a+1) b =
    act c e v false false (entry c e (v+c.eta 0) a b) := by
  simp only [entry,basis,List.replicate_succ,List.cons_append,word_cons]

theorem head_down (e v : ℂ) (b : ℕ) : entry c e v 0 (b+1) =
    act c e v false true (entry c e (v+c.eta 0) 0 b) := by
  simp only [entry,basis,List.replicate_zero,List.nil_append,List.replicate_succ,word_cons]

theorem second_down (e v : ℂ) (b : ℕ) : entry c e v 1 (b+1) =
    act c e v false true (entry c e (v+c.eta 0) 1 b) := by
  have h := perm c e false (List.Perm.swap true false (List.replicate b true)) v
  simpa only [entry,basis,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
    word_cons] using h

theorem down_line (e v : ℂ) (b : ℕ) :
    satisfies c e v 1 (entry c e v 0 b)
      (fun j => mlt c b • entry c e v 1 (b-1) j) := by
  induction b generalizing v with
  | zero =>
    intro j
    have he : ∀ k, entry c e v 0 0 k = if k=0 then 1 else 0 := fun k => rfl
    cases j <;> simp [he,rhs]
  | succ b ih =>
    have h := advance c true (ih (v+c.eta 0))
    rw [show (1:ℂ)*r c true=1 by simp [r],← head_down,act_smul] at h
    convert h using 1
    funext j
    rw [Nat.add_sub_cancel,mlt_succ,qt_next,head_up c e v 0 b]
    cases b with
    | zero => simp [w]
    | succ b =>
      rw [Nat.add_sub_cancel,← second_down]
      simp only [t,w,ite_true,smul_smul,add_smul]
      exact add_comm _ _

theorem all_lines (e v : ℂ) (a b : ℕ) :
    satisfies c e v (q c^a) (entry c e v a b)
      (fun j => mlt c b • entry c e v (a+1) (b-1) j) := by
  induction a generalizing v with
  | zero => rw [pow_zero]; exact down_line c e v b
  | succ a ih =>
    have h := advance c false (ih (v+c.eta 0))
    rw [pow_succ]
    simp only [show w c false = (0:ℂ) from rfl,show t c false = (1:ℂ) from rfl,
      show r c false = q c from rfl,one_pow,one_smul,zero_smul,add_zero] at h
    rw [act_smul,← head_up c e v a b,← head_up c e v (a+1) (b-1)] at h
    exact h

#print axioms all_lines
end XXZ.StringsIX.Highest.Ends
end
