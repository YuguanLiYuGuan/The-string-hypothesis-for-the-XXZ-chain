import StringsIX.SourceIXFirst
import StringsIX.SourceIXLine

/-! Match a translated fundamental operator with the column acting on the selected vector. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Step61.Site.Fusion.Spin hiding localAction
open Matrix

def along (b : Variables n) (t : ℂ) (i : Sites n) :=
  ColumnTrace.shift (weights c) b i/2 + t

def slices (f : Vec c n) (i : Fin c.s) (y : Singlet.State n) := f (i,y)

def dressed (z : ℝ) (p : Param n) (m : ℕ) (t : ℂ) (w : Vec c n) : Vec c n :=
  fun i => fundamental c p.1 (t+Exchange.offset c p.1) (along c p.2 t) (pairs n) m
    (exp z) (slices c w) i.1 i.2

theorem weight_ratio (z : ℝ) :
    Highest.weight z true = Highest.weight z false * exp z := by
  simp only [Highest.weight,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_exp,← exp_add]
  congr 1
  push_cast
  ring

theorem whole (z : ℝ) (p : Param n) (m : ℕ) (t : ℂ) (w : Vec c n)
    (r : Highest.Space c n) :
    Exchange.column c z p (-2*(t+m*c.eta 0)-c.eta 0) w r =
      (Highest.weight z false * (c.scale p.1)⁻¹ / normPair c n) *
      dressed c z p m t w r := by
  have hu : shifted (weights c) (ColumnTrace.shift (weights c) p.2) 1
      (-2*(t+m*c.eta 0)-c.eta 0) = fun i => along c p.2 t i+m*c.eta 0 := by
    funext i
    simp only [shifted,along,shift_eta]
    push_cast
    ring
  have hv : (c.w-p.1-(-2*(t+m*c.eta 0)-c.eta 0))/2 =
      t+Exchange.offset c p.1+m*c.eta 0 := by unfold Exchange.offset;ring
  have hpass (l : List (Sites n)) (f : Sites n → ℂ) (w : Aux (Sites n)) :
      ordered (weights c).s 1 (c.eta 0) f l w =
      Step61.Site.Fusion.pass 1 (c.eta 0) f l w := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [Step61.Site.Fusion.pass,←ih]
      rfl
  unfold Exchange.column
  rw [hu,hv,shift_eta]
  simp only [dressed,fundamental,attachStep,indexAction,Pi.add_apply,Pi.smul_apply,
    Finset.sum_apply,Fintype.sum_bool,smul_eq_mul,←sum_add_distrib,Finset.mul_sum,
    baseStep,propagate,hpass,weight_ratio]
  unfold slices
  refine sum_congr rfl fun i _ => ?_
  ring

#print axioms weight_ratio
#print axioms whole
end XXZ.StringsIX.Highest.Join
end
