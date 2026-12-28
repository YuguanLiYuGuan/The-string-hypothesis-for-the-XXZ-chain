import StringsIX.HighestIXInterior
import StringsIX.TerminalOdd

/-! The two endpoint products of Proposition 5.6 and the
normalization of the interior factor. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

open Terminal
variable (c : Resonance.Model)

def base (r e : ℂ) := (r - ((c.s:ℂ)-1)*c.eta 0 - e)/2

theorem product (η r : ℂ) (m : ℕ) :
    seg η ((r-((m:ℂ)-1)*η)/2) m = orbit m η r := by
  refine prod_congr rfl fun j _ => ?_
  apply congrArg sinh
  ring

theorem up_orbit (r e : ℂ) :
    vacuum c e (base c r e) false = orbit c.s (c.eta 0) r := by
  change seg _ (base _ _ _+e/2) _ = _
  rw [base,← product]
  congr 1
  ring

theorem down_orbit (r e : ℂ) :
    vacuum c e (base c r e) true = orbit c.s (c.eta 0) (r-e) := by
  change seg _ (base _ _ _) _ = _
  rw [base,← product]
  congr 1
  ring

theorem two_ends (r : ℂ) :
    orbit c.s (c.eta 0) r =
      sinh (base c r 0) * orbit (c.s-2) (c.eta 0) r *
      sinh (arg0 c.s (c.eta 0) r) := by
  have hn := c.two_le
  have h := seg_next (c.eta 0) (base c r 0) (c.s-1)
  rw [Nat.sub_add_cancel c.hs] at h
  have h' := seg_first (c.eta 0) (base c r 0) (c.s-2)
  rw [show c.s-2+1=c.s-1 by omega] at h'
  have ha : base c r 0+((c.s-1:ℕ):ℂ)*c.eta 0=arg0 c.s (c.eta 0) r := by
    rw [base,arg0,Nat.cast_sub c.hs,Nat.cast_one];ring
  have hb : base c r 0+c.eta 0=(r-(((c.s-2:ℕ):ℂ)-1)*c.eta 0)/2 := by
    rw [base,Nat.cast_sub hn];push_cast;ring
  rw [ha,h',hb,product] at h
  rw [show orbit c.s (c.eta 0) r = seg (c.eta 0) (base c r 0) c.s by
    rw [base,sub_zero,product],h]

def quotient (r e : ℂ) := sinh (arg0 c.s (c.eta 0) (r-e))/sinh (arg0 c.s (c.eta 0) r)

theorem factor_eq (r e : ℂ) :
    factor c e (base c r e) =
      sinh (arg0 c.s (c.eta 0) (r-e))*sinh (base c r 0) := by
  rw [factor,base,base,arg0]
  ring_nf

theorem normalized (r e : ℂ) (h : orbit c.s (c.eta 0) r ≠ 0) :
    factor c e (base c r e) / orbit c.s (c.eta 0) r =
    quotient c r e / orbit (c.s-2) (c.eta 0) r := by
  rw [two_ends] at h
  have hn := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  rw [two_ends,factor_eq,quotient]
  field_simp

#print axioms up_orbit
#print axioms down_orbit
#print axioms two_ends
#print axioms normalized
end XXZ.StringsIX.Highest.Ends
end
