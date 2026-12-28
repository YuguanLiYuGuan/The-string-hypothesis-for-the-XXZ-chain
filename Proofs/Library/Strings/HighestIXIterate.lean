import StringsIX.HighestIXCombine

/-! The commutation relation for an arbitrary output word. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

def before (T : ℕ → Mat c.s) (j : ℕ) := if j=0 then 0 else T (j-1)

def satisfies (e v h : ℂ) (T U : ℕ → Mat c.s) : Prop :=
  ∀ j, q c ^ j • (T j * B c) = rhs c e v h (qt c j) (T j) (U j) (T (j+1))

theorem previous {e v h : ℂ} {T U : ℕ → Mat c.s} (he : satisfies c e v h T U) (j : ℕ) :
    q c ^ j • (before c T j * B c) =
    q c • rhs c e v h (mlt c j) (before c T j) (before c U j) (T j) := by
  cases j with
  | zero => simp [before,rhs]
  | succ j =>
    rw [pow_succ',← smul_smul,mlt_succ]
    simp only [before,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,he j]

theorem unfold_act (e v : ℂ) (x : Bool) (T : ℕ → Mat c.s) (j : ℕ) :
    act c e v false x T j = row c e v x (T j) (before c T j) := by
  cases j <;> simp [act,row,before]

theorem advance {e v h : ℂ} {T U : ℕ → Mat c.s} (x : Bool)
    (he : satisfies c e (v+c.eta 0) h T U) :
    satisfies c e v (h*r c x) (act c e v false x T)
      (fun j => t c x^2 • act c e v false x U j +
        w c x • act c e v false false T j) := by
  intro j
  have hn : before c T (j+1)=T j := by simp [before]
  have hr := previous c he j
  simp only [unfold_act,hn]
  have hc := combine c e v h x j (T j) (before c T j) (U j) (before c U j) (T (j+1))
  rw [← hc,← he j,← hr]
  simp only [row,Matrix.add_mul,Matrix.mul_assoc,smul_add,mul_smul_comm]

theorem act_smul (e v : ℂ) (x : Bool) (T : ℕ → Mat c.s) (k : ℂ) :
    act c e v false x (fun j => k • T j) = fun j => k • act c e v false x T j := by
  funext j
  cases j <;> simp [act,mul_smul_comm,smul_add]

#print axioms advance
#print axioms act_smul
end XXZ.StringsIX.Highest.Ends
end
