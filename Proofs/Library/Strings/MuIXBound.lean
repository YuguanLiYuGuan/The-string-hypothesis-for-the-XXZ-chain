import StringsIX.MuIXMiddle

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


theorem left_norm (H : Product.State) (n : ℕ) (Y X : Physical n) :
    freeNorm (Gibbs.root H) (Y*X) ≤ ‖Y‖ * freeNorm (Gibbs.root H) X := by
  unfold freeNorm
  refine (Real.sqrt_le_sqrt (multiply_free Y X _)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem Interval.small_num (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (k n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖numerator b z Δ ε (middle U k) n w‖ ≤
    B*Real.exp (-δ*k)*Real.exp (d*n) := by
  let W := NormedSpace.exp ((ε*w) • Energy.bonds Δ n)
  have hs : ‖W‖ ≤ Real.exp (d*n) := by
    refine (exp_operator_bound _).trans ?_
    rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.exp_le_exp]
    refine (mul_le_mul (mul_le_of_le_one_right (abs_nonneg ε) hw) (bonds_norm Δ n)
      (norm_nonneg _) (abs_nonneg _)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h.scale (Nat.cast_nonneg _)
  rw [mul_comm (B * _)]
  exact (mean_le_freeNorm (free_self b z Δ n) (W * middle U k n)).trans
    ((left_norm _ _ _ _).trans (mul_le_mul hs (middle_return a hB k n)
      (Real.sqrt_nonneg _) (Real.exp_pos _).le))

#print axioms left_norm
#print axioms Interval.small_num
end XXZ.StringsIX.TraceLimit
end
