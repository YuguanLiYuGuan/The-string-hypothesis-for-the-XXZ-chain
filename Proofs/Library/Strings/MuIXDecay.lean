import StringsIX.MuIXGap
import StringsIX.MuIXBound
import StringsIX.TrIXBasic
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
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}


def spend (B C d : ℝ) := (2*B + B*bulkCost C d) * Real.exp d * Real.exp (12*d)

theorem Interval.both (h : Interval b z Δ ε d C) (hB : 0 < B) :
    2*B*Real.exp d ≤ spend B C d ∧ B * bulkCost C d * Real.exp d ≤ spend B C d := by
  have hd := h.pos
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) h.coeff
  have hc : 0 < bulkCost C d := by unfold bulkCost Cluster.cost; positivity
  have he : 1 ≤ Real.exp (12*d) := Real.one_le_exp_iff.mpr (by positivity)
  have hf := le_mul_of_one_le_right
    (by positivity : 0 ≤ (2*B+B*bulkCost C d)*Real.exp d) he
  unfold spend
  constructor <;> refine le_trans ?_ hf <;> rw [add_mul] <;> linarith [mul_pos (mul_pos hB hc)
    (Real.exp_pos d),mul_pos hB (Real.exp_pos d)]

theorem Interval.disk_center (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (k n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖delta (part b z Δ ε) (numerator b z Δ ε (middle U k)) n w‖ ≤
      (2*B*Real.exp d) * Real.exp (-δ*k) * Real.exp (3*d*n) := by
  apply fast_disk h.pos le_rfl h.norm_part (h.small_num a hB k) _ n w hw
  exact le_of_eq (by ring)

theorem Interval.long (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (k n : ℕ) (hx : |x| ≤ 1) (hn : 2*(k+1) ≤ n) :
    ‖delta (part b z Δ ε) (numerator b z Δ ε (middle U k)) n x‖ ≤
      spend B C d * Real.exp (-d*k) * Real.exp (-9*d*n) := by
  have hd := h.pos
  have ht : ‖(x:ℂ)‖ ≤ 1 := by simpa using hx
  rw [delta,num_real,num_real,mul_assoc,mul_assoc _ (part b z Δ ε n x),mul_comm (part b z Δ ε n x),
    ←sub_mul,norm_mul,norm_mul]
  have hc := h.middle_gap hx hB (middle_bound a k) hn
  have hz := (h.both hB).2
  refine (mul_le_mul hc (mul_le_mul (h.norm_part (n+1) x ht)
    (h.norm_part n x ht) (norm_nonneg _) (Real.exp_pos _).le) (by positivity)
      ((norm_nonneg _).trans hc)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hz (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) h.coeff
  have hb : 0 < bulkCost C d := by unfold bulkCost Cluster.cost; positivity
  push_cast
  simp only [mul_assoc,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hb.le) hB.le
  rw [Real.exp_le_exp]
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms Interval.both
#print axioms Interval.disk_center
#print axioms Interval.long
end XXZ.StringsIX.TraceLimit
end
