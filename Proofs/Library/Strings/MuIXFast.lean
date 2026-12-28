import StringsIX.MuIXDecay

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


theorem small_span (hd : 0 < d) (hδ : 64*d ≤ δ) (hB : 0 < B) (hA : B * Real.exp (12*d) ≤ x)
    (hk : n < 2*(k+1)) :
    B * Real.exp (-δ*k) * Real.exp (3*d*n) ≤ x * Real.exp (-d*k) * Real.exp (-9*d*n) := by
  have hn : (n:ℝ) ≤ 2*k+1 := by exact_mod_cast (show n ≤ 2*k+1 by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA
    (Real.exp_pos _).le) (Real.exp_pos _).le)
  simp only [mul_assoc,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le
  nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) k)]

theorem Interval.middle_fast (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (hδ : 64*d ≤ δ) (k : ℕ) :
    Fast (part b z Δ ε) (numerator b z Δ ε (middle U k)) d
      (spend B C d * Real.exp (-d*k)) := by
  have hd := h.pos
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) h.coeff
  have hc : 0 < bulkCost C d := by unfold bulkCost Cluster.cost; positivity
  have hA : 2*B*Real.exp d*Real.exp (12*d) ≤ spend B C d := by
    unfold spend
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le) (Real.exp_pos _).le
  refine ⟨by unfold spend; positivity,
    delta_diff (diff_num b z Δ ε 1) (diff_num b z Δ ε (middle U k)),?_,?_⟩
  · intro n t ht
    refine (h.disk_center a hB k n t ht).trans ?_
    have hx : Real.exp (-δ*k) ≤ Real.exp (-d*k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul (h.both hB).1 hx
      (Real.exp_pos _).le (by unfold spend; positivity)) (Real.exp_pos _).le
  intro n x hx
  by_cases hk : 2*(k+1) ≤ n
  · exact h.long a hB k n hx hk
  exact (h.disk_center a hB k n x (by simpa using hx)).trans
    (small_span hd hδ (by positivity) hA (lt_of_not_ge hk))

#print axioms small_span
#print axioms Interval.middle_fast
end XXZ.StringsIX.TraceLimit
end
