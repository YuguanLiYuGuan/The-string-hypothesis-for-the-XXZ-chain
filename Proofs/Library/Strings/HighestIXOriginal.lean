import StringsIX.HighestIXSmaller

/-! The original interior matrix satisfies the same relation.
The only term outside the interior has output height zero, and
its vanishing follows from the endpoint computation. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 1600000

variable (c : Resonance.Model)

theorem shifted_tail (hp : c.p.Coprime c.s) (e v : ℂ) (a b j : ℕ)
    (hs : a+b+2=c.s) :
    q c • tail c (original c e v) a b j =
    Spin.p (c.eta 0) (j+1) • (mlt c (b+1) • entry c e v (a+2) b (j+1)) := by
  cases b with
  | zero =>
    have h : entry c e v (a+2) 0 (j+1) = 0 := by
      rw [entry,basis,List.replicate_zero,List.append_nil,show a+2=c.s by omega,endpoint c hp]
      simp
    simp [h,tail]
  | succ b =>
    simp only [tail,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,original,mlt,
      pow_succ]
    module

theorem original_law (hp : c.p.Coprime c.s) (e v : ℂ) {a b : ℕ}
    (hs : a+b+2=c.s) :
    satisfies c e (v+c.eta 0) (q c^a) (original c e v a b)
      (tail c (original c e v) a b) := by
  intro j
  have h := all_lines c e v (a+1) (b+1) (j+1)
  have ht := congrArg (fun M => Z c * M) (shifted_tail c hp e v a b j hs)
  have he : exp (v+c.eta 0+e/2)=exp (v+e/2)*q c := by
    rw [q,← exp_add]; congr 1;ring
  have hv : exp (v+c.eta 0) = exp v*q c := exp_add _ _
  apply smul_right_injective _ (q_ne c)
  simp only [rhs,show original c e v a b = fun l =>
    Spin.p (c.eta 0) (l+1) • entry c e v (a+1) (b+1) (l+1) from rfl,
    qt,smul_mul_assoc,mul_smul_comm,he,hv,pow_succ,Nat.add_sub_cancel] at h ht ⊢
  linear_combination (norm:=module)
    Spin.p (c.eta 0) (j+1) • h - (q c * q c^a * exp v) • ht

#print axioms original_law
end XXZ.StringsIX.Highest.Ends
end
