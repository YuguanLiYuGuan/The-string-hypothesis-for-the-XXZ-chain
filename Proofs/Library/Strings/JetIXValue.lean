import StringsIX.JetIXDouble
import StringsIX.JetIXDenom

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Pass
namespace Charge.Fast
variable {A : ℂ} {W : Q.Weights} {m : ℕ}
open Q.Generic.ABA.Limit (s)
theorem entry_limit (ha : A ≠ 0) (he : W.s = s A) (m j k : ℕ) (x u : Pair) :
    Jet (fun r a => B W m (along A r) j k x u a)
      (leading W A m j x * slot k (Pi.single u 1) j x) 0 := by
  have hd (r : ℝ) : damping A r ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) ha) (Complex.exp_ne_zero _))
  refine ((both ha he m (slot k (Pi.single u 1)) j x).mul
    (reciprocal ha he (m+1))).adjust ?_ (by simp) (by simp)
  intro r a
  have eg : B W m (along A r) j k x u a =
      gates W A m (slot k (Pi.single u 1)) r a j x / gFactor W (m+1) (along A r) := by
    simp only [gates,B,ordered,List.foldr_cons,List.foldr_nil,Bool.false_eq_true,ite_false,ite_true]
  rw [eg,←div_eq_mul_inv,mul_div_mul_left _ _ (hd r)]

def top (W : Q.Weights) (A : ℂ) (m : ℕ) (j k : Fin (m+1)) : Block :=
  Matrix.diagonal (fun x => if j = k then leading W A m j x else 0)

theorem block_lim (ha : A ≠ 0) (he : W.s = s A) (j k : Fin (m+1)) :
    Tendsto (fun r => sectionB W (along A r) 0 j k) atTop (𝓝 (top W A m j k)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro u
  have h := (entry_limit ha he m j k x u).value
  have ht : leading W A m j x * slot k (Pi.single u 1) j x = top W A m j k x u := by
    by_cases e : j=k <;> by_cases t : x=u <;>
      simp [e,t,top,Matrix.diagonal_apply,slot,Pi.single_apply,Fin.val_inj]
  rw [ht] at h
  exact h

theorem block_first (ha : A ≠ 0) (he : W.s = s A) (j k : Fin (m+1)) :
    Tendsto (fun r => dot (fun a => sectionB W (along A r) a j k)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro u
  exact (entry_limit ha he m j k x u).first

#print axioms entry_limit
#print axioms block_lim
#print axioms block_first
end Charge.Fast
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
