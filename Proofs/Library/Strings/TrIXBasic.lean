import StringsIX.TrIXLinks
import StringsIX.TrIXSpread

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
open SeriesEnd
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}

theorem delta_diff (hz : ∀ n, Differentiable ℂ (Z n))
    (ha : ∀ n, Differentiable ℂ (A n)) (n : ℕ) :
    Differentiable ℂ (delta Z A n) :=
  ((ha _).mul (hz _)).sub ((ha _).mul (hz _))

theorem Interval.norm_part (h : Interval b z Δ ε d C) (n : ℕ) (t : ℂ) (ht : ‖t‖ ≤ 1) :
    ‖part b z Δ ε n t‖ ≤ Real.exp (d*n) :=
  norm_num b z h.scale (P:=1) (Word.norm_le (.one (r:=false) (k:=0)) n) ht

theorem Interval.norm_next (h : Interval b z Δ ε d C) (n : ℕ) (t : ℂ) (ht : ‖t‖ ≤ 1) :
    ‖nextZ (part b z Δ ε) n t‖ ≤ Real.exp d * Real.exp (d*n) := by
  rw [←Real.exp_add,show d+d*n = d*((n+1:ℕ):ℝ) by push_cast;ring]
  exact h.norm_part _ _ ht

theorem Interval.two (h : Interval b z Δ ε d C) (n i j : ℕ) (hij : i+j = n+1+n+1)
    (t : ℂ) (ht : ‖t‖ ≤ 1) :
    ‖part b z Δ ε i t * part b z Δ ε j t‖ ≤ Real.exp (2*d) * Real.exp (2*d*n) := by
  rw [norm_mul]
  refine (mul_le_mul (h.norm_part i t ht) (h.norm_part j t ht)
    (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,←mul_add,← Nat.cast_add,hij]
  apply le_of_eq
  push_cast
  congr 1
  ring

theorem real_exp_gap (ha : Real.exp x ≤ B) (hb : Real.exp y ≤ B) :
    |Real.exp x - Real.exp y| ≤ |x-y| * B := by
  have h {u v : ℝ} (hu : Real.exp u ≤ B) : Real.exp u - Real.exp v ≤ |u-v| * B := by
    have hf := Real.add_one_le_exp (v-u)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hf
    exact (show Real.exp u - Real.exp v ≤ (u-v)*Real.exp u by linarith).trans
      (mul_le_mul (le_abs_self _) hu (Real.exp_pos u).le (abs_nonneg _))
  exact abs_sub_le_iff.mpr ⟨h ha,by rw [abs_sub_comm x]; exact h hb⟩

#print axioms delta_diff
#print axioms Interval.norm_part
#print axioms Interval.norm_next
#print axioms Interval.two
#print axioms real_exp_gap
end XXZ.StringsIX.TraceLimit
end
