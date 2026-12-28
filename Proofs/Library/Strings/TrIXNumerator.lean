import StringsIX.TrIXBasic
import StringsIX.TrIXBorder
import StringsIX.TrIXWeights

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd

def cost (C d : ℝ) := C * Real.exp (128*d) * Real.exp d

theorem cost_bound (hd : 0 < d) (hC : 2 ≤ C) (k : ℕ) :
    2*1*Real.exp d ≤ cost C d * Real.exp (12*d*k) := by
  have hc : 0 < C := by linarith
  have hu := Real.one_le_exp_iff.mpr (show 0 ≤ 128*d by positivity)
  have hv := Real.one_le_exp_iff.mpr (show 0 ≤ 12*d*k by positivity)
  exact le_trans (mul_le_mul (mul_le_mul hC hu zero_le_one (by linarith)) le_rfl
    (Real.exp_pos _).le (by positivity))
    (le_mul_of_one_le_right (by positivity) hv)

theorem Interval.num_fast (h : Interval b z Δ ε d C) (hp : Word ι k P) (hk : 0 < k) :
    Fast (part b z Δ ε) (numerator b z Δ ε P) d (cost C d * Real.exp (12*d*k)) := by
  have hd := h.pos
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) h.coeff
  refine ⟨by unfold cost; positivity,delta_diff (diff_num b z Δ ε 1) (diff_num b z Δ ε P),
    fast_disk hd le_rfl h.norm_part (fun n w hw => by
      rw [one_mul]; exact norm_num b z h.scale (hp.norm_le n) hw)
      (cost_bound hd h.coeff k),?_⟩
  intro n x hx
  have ht : ‖(x:ℂ)‖ ≤ 1 := by simpa using hx
  rw [delta,num_real,num_real,mul_assoc,mul_assoc _ (part b z Δ ε n x),mul_comm (part b z Δ ε n x),
    ←sub_mul,norm_mul,norm_mul]
  refine (mul_le_mul (h.gap hx hp hk n) (mul_le_mul
    (h.norm_part (n+1) x ht) (h.norm_part n x ht) (norm_nonneg _) (Real.exp_pos _).le)
      (by positivity) (by positivity)).trans ?_
  unfold cost
  push_cast
  simp only [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.exp_le_exp]
  nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms cost_bound
#print axioms Interval.num_fast
end XXZ.StringsIX.TraceLimit
end
