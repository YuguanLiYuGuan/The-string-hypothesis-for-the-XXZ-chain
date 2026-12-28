import StringsIX.ImpCharge

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Pass
namespace Charge
def linearGate (m : ℕ) (i : Bool) (a : ℂ) (X : Aux Bool) :=
  localAction id m Complex.I a i X

theorem linear_shift (m : ℕ) (i : Bool) (a t : ℂ) (X : Aux Bool) :
    linearGate m i (t+a) X = t • X + linearGate m i a X := by
  funext j x
  unfold linearGate localAction
  cases hi : x i <;> simp only [id_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    hi,Bool.false_eq_true,↓reduceIte] <;> ring

theorem gate_add (m : ℕ) (i : Bool) (a t : ℂ) (X Y : Aux Bool) :
    linearGate m i a (t • X + Y) = t • linearGate m i a X + linearGate m i a Y := by
  funext j x
  simp only [linearGate,localAction,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split <;> split <;> ring

def quadratic (m : ℕ) (s f t : ℂ) (X : Aux Bool) :=
  linearGate m false (t+s+f) (linearGate m true (t+s-f) X)

theorem gate_shift (m : ℕ) (s f t : ℂ) (X : Aux Bool) :
    quadratic m s f t X =
      t^2 • X + t • (linearGate m false s X + linearGate m true s X) +
        quadratic m s f 0 X := by
  unfold quadratic
  rw [add_assoc,add_sub_assoc,zero_add,linear_shift,linear_shift m true,
    gate_add,show s-f = -f+s by ring,show s+f = f+s by ring,
    linear_shift m false s f X,linear_shift m true s (-f) X]
  module

#print axioms linear_shift
#print axioms gate_add
#print axioms gate_shift
end Charge
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
