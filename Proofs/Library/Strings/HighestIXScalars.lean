import StringsIX.HighestIXCorner
import StringsIX.HighestIXExterior

/-! Scalar identities used to commute the one-step height increase
through the fused word. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

def q := exp (c.eta 0)
def qt (j : ℕ) := (q c)^j * Spin.p (c.eta 0) (j+1)
def mlt (j : ℕ) := (q c)^(j-1) * Spin.p (c.eta 0) j

theorem q_ne : q c ≠ 0 := exp_ne_zero _
theorem qt_0 : qt c 0 = sinh (c.eta 0) := by simp [qt,Spin.p]
@[simp] theorem mlt_0 : mlt c 0 = 0 := by simp [mlt,Spin.p]
theorem mlt_succ (j : ℕ) : mlt c (j+1) = qt c j := by rw [mlt,Nat.add_sub_cancel,qt]

theorem diff_mid (x y : ℂ) :
    exp x * sinh y - exp y * sinh x = sinh (y-x) := by
  rw [sinh,sinh,sinh]
  simp only [← mul_div_assoc,mul_sub,← exp_add]
  ring_nf

theorem qt_next (j : ℕ) : qt c j = qt c 0 + q c ^ 2 * mlt c j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [mlt_succ,qt_0,qt,qt,q,Spin.p,Spin.p]
    have h := diff_mid (((j+1:ℕ):ℂ)*c.eta 0) (((j+1+1:ℕ):ℂ)*c.eta 0)
    rw [show ((j+1+1:ℕ):ℂ)*c.eta 0-((j+1:ℕ):ℂ)*c.eta 0=c.eta 0 by push_cast;ring,
      exp_nat_mul,exp_nat_mul,pow_succ _ (j+1),pow_succ _ j] at h
    rw [pow_succ]
    linear_combination h

theorem diff_lo (x y : ℂ) :
    exp y * sinh (x+y) = sinh x + exp (x+y) * sinh y := by
  have h := diff_mid y (x+y)
  rw [add_sub_cancel_right] at h
  linear_combination h

#print axioms qt_next
#print axioms diff_lo
#print axioms diff_mid
end XXZ.StringsIX.Highest.Ends
end
