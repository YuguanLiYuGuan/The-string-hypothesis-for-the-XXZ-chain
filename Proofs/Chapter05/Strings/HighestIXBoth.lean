import StringsIX.HighestIXInterior

/-! Return to a single convention on the symmetric basis, namely
the number of down input spins, at both endpoint outputs. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

theorem beyond_down (e v : ℂ) (xs : List Bool) (j : ℕ) (h : xs.length < j) :
    word c e true xs v j = 0 := by
  induction xs generalizing v j with
  | nil => exact ite_eq_right (by omega : ¬ j=0)
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [word_cons,act,ih _ _ (by omega),ih _ _ (by omega)]
    simp

theorem complement (e v : ℂ) (xs : List Bool) (j k : ℕ) (h : j+k=xs.length) :
    word c e false xs v j = word c e true xs v k := by
  induction xs generalizing j k v with
  | nil =>
    rw [List.length_nil] at h
    obtain ⟨rfl,rfl⟩ : j=0 ∧ k=0 := by omega
    rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [word_cons,word_cons,act,act]
    cases j <;> cases k
    · omega
    · rename_i k
      rw [beyond_down c e _ _ _ (by omega),ih _ 0 k (by omega)]
      simp
    · rename_i j
      rw [absent c e _ _ _ (by omega),Nat.add_sub_cancel,ih _ j 0 (by omega)]
      simp
    · rename_i j k
      rw [ite_eq_right (Nat.succ_ne_zero j),ite_eq_right (Nat.succ_ne_zero k),
        Nat.add_sub_cancel,Nat.add_sub_cancel,ih _ j (k+1) (by omega),
        ih _ (j+1) k (by omega)]
      exact add_comm _ _

theorem top (hp : c.p.Coprime c.s) (e v : ℂ) (j : ℕ) :
    entry c e v c.s 0 j =
      if j=0 then Matrix.diagonal (fun i : Fin c.s => c.phase^i.val * vacuum c e v false)
      else 0 := by
  rw [entry,basis,List.replicate_zero,List.append_nil,endpoint c hp]

theorem bottom (hp : c.p.Coprime c.s) (e v : ℂ) (j : ℕ) :
    entry c e v 0 c.s j =
      if j=c.s then Matrix.diagonal (fun i : Fin c.s => c.phase^i.val * vacuum c e v true)
      else 0 := by
  rw [entry,basis,List.replicate_zero,List.nil_append]
  by_cases h : j≤c.s
  · rw [complement c e v _ _ (c.s-j) (by rw [List.length_replicate];omega),endpoint c hp]
    split_ifs <;> first | rfl | omega
  rw [absent c e v _ _ (by rw [List.length_replicate];omega),ite_eq_right (by omega : ¬j=c.s)]

theorem restriction (hp : c.p.Coprime c.s) (e v : ℂ) {a b j : ℕ} (hs : a+b+2=c.s)
    (hj : j+1<c.s) :
    (Spin.p (c.eta 0) 1 / Spin.p (c.eta 0) (b+1)) • entry c e v (a+1) (b+1) (j+1) =
    (Spin.p (c.eta 0) 1 / Spin.p (c.eta 0) (j+1)) •
      (factor c e v • entry c e (v+c.eta 0) a b j) := by
  have hb : Spin.p (c.eta 0) (b+1) ≠ 0 := c.midWeight_ne hp ⟨b,by omega⟩
  have hn : Spin.p (c.eta 0) (j+1) ≠ 0 := c.midWeight_ne hp ⟨j,by omega⟩
  have h := congrArg (fun M => (Spin.p (c.eta 0) 1 / Spin.p (c.eta 0) (j+1) /
    Spin.p (c.eta 0) (b+1)) • M) (interior hp e v hs j)
  simp only [smul_smul] at h ⊢
  rw [show Spin.p (c.eta 0) 1 / Spin.p (c.eta 0) (j+1) /
        Spin.p (c.eta 0) (b+1)*Spin.p (c.eta 0) (j+1) =
        Spin.p (c.eta 0) 1 / Spin.p (c.eta 0) (b+1) by field_simp,
      show Spin.p (c.eta 0) 1 / Spin.p (c.eta 0) (j+1) /
        Spin.p (c.eta 0) (b+1)*(Spin.p (c.eta 0) (b+1)*factor c e v) =
        Spin.p (c.eta 0) 1 / Spin.p (c.eta 0) (j+1) * factor c e v by field_simp] at h
  exact h

#print axioms top
#print axioms bottom
#print axioms restriction
end XXZ.StringsIX.Highest.Ends
end
