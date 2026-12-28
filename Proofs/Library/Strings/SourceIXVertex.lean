import StringsIX.HighestIXBoth

/-! RTT at the variable highest weight. For either choice of the
auxiliary spin, a permitted change of spin shifts the argument in
the diagonal entry by exactly eta. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


def point (e : ℂ) (x : Bool) (i : Fin c.s) := e/2-position c e x i

theorem reverse (e : ℂ) (x : Bool) (i : Fin c.s) :
    point c e (!x) i = position c e x i := by
  cases x <;> simp [point,up,down]

theorem band_change (e : ℂ) (x : Bool) (i k : Fin c.s)
    (h : (levels c x i).val = (levels c x k).val+1) :
    point c e x k = point c e x i+c.eta 0 ∧
    point c e (!x) k = point c e (!x) i-c.eta 0 := by
  rw [reverse,reverse,point,point,position,position,h]
  push_cast
  constructor <;> ring

theorem diag (e v : ℂ) (x : Bool) :
    step c e v x x = Matrix.diagonal (fun i => sinh (v+point c e x i)) := by
  ext i k
  rw [same,Matrix.diagonal_apply,point,add_sub_assoc]

theorem off (e u v : ℂ) (x : Bool) :
    step c e u x (!x) = step c e v x (!x) := by
  ext i k
  rw [Ends.flip,Ends.flip]

theorem first_identity (u v t η : ℂ) :
    sinh (u-v+η)*sinh (u+t) =
      sinh (u-v)*sinh (u+t+η)+sinh η*sinh (v+t) := by
  have h := Spin.difference (u+t) (u-v) η
  rw [show u+t-(u-v)=v+t by ring] at h
  linear_combination h

theorem second_identity (u v t η : ℂ) :
    sinh (u-v+η)*sinh (v+t+η) =
      sinh (u-v)*sinh (v+t)+sinh η*sinh (u+t+η) := by
  have h := Spin.difference (u-v+η) (-(v+t)) (-η)
  rw [show u-v+η+ -η=u-v by ring,show -(v+t)+ -η = -(v+t+η) by ring,
    show u-v+η- -(v+t)=u+t+η by ring,sinh_neg,sinh_neg,sinh_neg] at h
  linear_combination -h

#print axioms band_change
#print axioms diag
#print axioms off
#print axioms first_identity
#print axioms second_identity
end XXZ.StringsIX.Highest.Exchange
end
