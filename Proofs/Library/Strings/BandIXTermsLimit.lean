import StringsIX.BandIXPerturb
import StringsIX.BandIXDisk
import StringsIX.BandIXSplit
import StringsIX.BandIXDecay

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}
variable {U V : ℝ → ℕ → ℂ} {v : Fin d → ℂ}

def term (Δ z : ℝ) (v : Fin d → ℂ) (H : JointOp d) (n : ℕ) (X : JointOp d) (t : ℝ) (R : ℕ) :=
  iteratedDeriv n (scalar (eval (freeExponent t z Δ) v R) (base d Δ R) (H R) (X R)) 0

theorem step (t : ℝ) (R : ℕ) :
    term Δ z v H (n+1) X t R = term Δ z v H n (X*H-base d Δ*X) t R := by
  simp only [term,iteratedDeriv_succ',scalar_step,Pi.sub_apply,Pi.mul_apply]

theorem term_congr (e : X m = Y m) :
    term Δ z v H n X b m = term Δ z v H n Y b m := by rw [term,term,e]

theorem term_add :
    term Δ z v H n (X+Y) b m = term Δ z v H n X b m + term Δ z v H n Y b m := by
  induction n generalizing X Y with
  | zero => simp [term,scalar,sandwich]
  | succ n ih => rw [step,step,step,add_mul,mul_add,add_sub_add_comm,ih]

theorem term_bound (hp : Ends b z Δ ρ K) (hK : 0 ≤ K) (v : Fin d → ℂ)
    (hh : Bound 1 (H - base d Δ) y) (n : ℕ) (hk : 0 < k) (hx : Bound k X x) :
    Disk b ρ (term Δ z v H n X)
      (x * (weight (y + 4*pairCost Δ) K n k * costWeight v)) := by
  induction n generalizing k X x with
  | zero =>
    rw [weight_zero]
    refine (zero_grade hp hK v hx).replace ?_ le_rfl
    intro t
    filter_upwards with R
    simp only [term,iteratedDeriv_zero,scalar,sandwich,zero_smul,NormedSpace.exp_zero,
      Matrix.one_mul,Matrix.mul_one]
  | succ n ih =>
    obtain ⟨A,B,ha,hb,h⟩ := derivative_bound hx hk hh
    refine ((ih hk ha).add (ih (by omega) hb)).replace ?_ ?_
    · intro t
      filter_upwards [h] with R hr
      rw [step,term_congr hr,term_add]
    · have wt := weight_next (add_nonneg hh.nonneg
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (pairCost_pos Δ))) hK n k
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right wt (show 0 ≤ costWeight v by unfold costWeight; positivity))
        hx.nonneg)
      ring

#print axioms step
#print axioms term_congr
#print axioms term_add
#print axioms term_bound
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
