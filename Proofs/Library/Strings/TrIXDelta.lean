import StringsIX.TrIXReal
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

theorem Interval.real_delta (h : Interval b z Δ ε d C) (n : ℕ) (hx : |x| ≤ 1) :
    ‖delta (part b z Δ ε) (nextZ (part b z Δ ε)) n (x:ℂ)‖ ≤
    |diffLog z Δ n (b+ε*x) - diffLog z Δ n b| * (Real.exp (2*d)*Real.exp (2*d*n)) := by
  let f (i : ℕ) := freeLog (b+ε*x) z Δ i - freeLog b z Δ i
  have he (i j : ℕ) : part b z Δ ε i (x:ℂ) * part b z Δ ε j (x:ℂ) =
      (Real.exp (f i+f j) : ℂ) := by rw [part_real,part_real,Real.exp_add,Complex.ofReal_mul]
  have hl (i j : ℕ) (hij : i+j=n+1+n+1) :
      Real.exp (f i+f j) ≤ Real.exp (2*d)*Real.exp (2*d*n) := by
    have ht := h.two n i j hij x (by simpa using hx)
    rwa [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at ht
  have hd : diffLog z Δ n (b+ε*x) - diffLog z Δ n b =
      f (n+2)+f n - (f (n+1)+f (n+1)) := by unfold diffLog f;ring
  rw [delta,nextZ,nextZ,he,he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hd]
  exact real_exp_gap (hl _ _ (by omega)) (hl _ _ (by omega))

def zCost (d C Δ : ℝ) := (2 + amplitude d C Δ)*Real.exp (2*d)

theorem Interval.next_fast (h : Interval b z Δ ε d C) :
    Fast (part b z Δ ε) (nextZ (part b z Δ ε)) d (zCost d C Δ) := by
  have hd := h.pos
  have hu := amplitude_nonneg hd h.coeff Δ
  have hr : 2*Real.exp d*Real.exp d ≤ zCost d C Δ := by
    unfold zCost
    rw [mul_assoc,←Real.exp_add,←two_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hu) (Real.exp_pos _).le
  have hf := fast_disk hd le_rfl h.norm_part h.norm_next hr
  refine ⟨lt_of_lt_of_le (by positivity) hr,delta_diff (diff_num b z Δ ε 1)
    (fun n => diff_num b z Δ ε 1 (n+1)),hf,?_⟩
  rintro (_|n) x hx
  · simpa using hf 0 x (by simpa using hx)
  refine (h.real_delta (n+1) hx).trans ((mul_le_mul_of_nonneg_right
    (h.raw hx n) (by positivity : 0 ≤ Real.exp (2*d)*Real.exp (2*d*↑(n+1:ℕ)))).trans ?_)
  unfold zCost
  rw [mul_mul_mul_comm (amplitude ..),←Real.exp_add]
  push_cast
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · rw [Real.exp_le_exp]
    nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms Interval.real_delta
#print axioms Interval.next_fast
end XXZ.StringsIX.TraceLimit
end
