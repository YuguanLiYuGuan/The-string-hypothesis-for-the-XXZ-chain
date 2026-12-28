import StringsIX.TrIXLinks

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


theorem Interval.shrink (h : Interval b z Δ ε d C) (hδ : 0 < δ) :
    ∃ η a, Interval b z Δ η a C ∧ 64*a ≤ δ := by
  let a := min d (δ/64)
  have ha : 0 < a := lt_min h.pos (by positivity)
  have h1 : a ≤ d := min_le_left ..
  have h2 : a ≤ δ/64 := min_le_right ..
  let η := ε*a/d
  have ht : 0 < η := div_pos (mul_pos h.small ha) h.pos
  have he : η ≤ ε := (div_le_iff₀ h.pos).mpr (mul_le_mul_of_nonneg_left h1 h.small.le)
  refine ⟨η,a,⟨ha,h.coeff,ht,he.trans h.unit,?_,?_⟩,by linarith⟩
  · have hs := h.scale
    rw [abs_of_pos h.small] at hs
    rw [abs_of_pos ht,show η = ε*a/d from rfl,div_mul_eq_mul_div, div_le_iff₀ h.pos]
    nlinarith [mul_le_mul_of_nonneg_right hs ha.le]
  · intro t hu r k X hk i j m
    have hg := h.bulk t ⟨by linarith [hu.1],by linarith [hu.2]⟩ r k X hk i j m
    have hv : C * ‖X‖ * Real.exp (-(128*d)*m) ≤ C * ‖X‖ * Real.exp (-(128*a)*m) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_trans (by norm_num) h.coeff) (norm_nonneg _))
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact ⟨fun hi P hP => (hg.1 hi P hP).trans hv,fun hj Q hQ => (hg.2 hj Q hQ).trans hv⟩

#print axioms Interval.shrink
end XXZ.StringsIX.TraceLimit
end
