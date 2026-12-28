import StringsIX.HighestIXWord

/-! The predicted interior restriction satisfies the same
raising identity as the original coefficient after multiplying
the input and output by quantum integers. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

abbrev Family := ℕ → ℕ → ℕ → Mat c.s

def original (e v : ℂ) : Family c := fun a b j =>
  Spin.p (c.eta 0) (j+1) • entry c e v (a+1) (b+1) (j+1)

def smaller (e v : ℂ) : Family c := fun a b j =>
  (Spin.p (c.eta 0) (b+1) * factor c e v) • entry c e (v+c.eta 0) a b j

def tail (T : Family c) (a b j : ℕ) : Mat c.s :=
  if b=0 then 0 else (q c^(b-1)*Spin.p (c.eta 0) (b+1)) • T (a+1) (b-1) j

theorem scale {e v h : ℂ} {T U : ℕ → Mat c.s} (r : ℂ)
    (he : satisfies c e v h T U) :
    satisfies c e v h (fun j => r • T j) (fun j => r • U j) := by
  intro j
  have t := congrArg (fun M => r • M) (he j)
  simp only [rhs,mul_smul_comm,smul_mul_assoc] at t ⊢
  linear_combination (norm:=module) t

theorem smaller_law (e v : ℂ) (a b : ℕ) :
    satisfies c e (v+c.eta 0) (q c^a) (smaller c e v a b)
      (tail c (smaller c e v) a b) := by
  have h := scale c (Spin.p (c.eta 0) (b+1)*factor c e v) (all_lines c e (v+c.eta 0) a b)
  unfold smaller
  refine (congrArg (satisfies c e (v+c.eta 0) (q c^a) _) ?_).mpr h
  funext j
  cases b with
  | zero => simp [tail]
  | succ b =>
    simp only [tail,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,mlt]
    module

#print axioms smaller_law
end XXZ.StringsIX.Highest.Ends
end
