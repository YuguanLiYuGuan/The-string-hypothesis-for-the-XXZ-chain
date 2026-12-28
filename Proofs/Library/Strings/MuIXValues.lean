import StringsIX.MuIXDisk
import StringsIX.TrIXSummable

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


def evalAt (b z Δ ε : ℝ) (U : (k : ℕ) → Physical (k+1)) (k n : ℕ) (w : ℂ) :=
    ratios (part b z Δ ε) (numerator b z Δ ε (middle U k)) n (shift b ε w)

def evalLimit (b z Δ ε : ℝ) (U : (k : ℕ) → Physical (k+1)) (k : ℕ) (w : ℂ) :=
    value (part b z Δ ε) (numerator b z Δ ε (middle U k)) (shift b ε w)

theorem Interval.values (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (hδ : 64*d ≤ δ)
    (hr : r ≤ 1/16) (hl : Lower b z Δ ε d r) (k n : ℕ) :
    DifferentiableOn ℂ (evalAt b z Δ ε U k n) (ball (b:ℂ) (ε*r)) ∧
    ∀ w ∈ ball (b:ℂ) (ε*r),
      ‖evalAt b z Δ ε U k n w‖ ≤ spend B C d * overhead d * Real.exp (-d*k) ∧
      Tendsto (fun j => evalAt b z Δ ε U k j w) atTop (𝓝 (evalLimit b z Δ ε U k w)) := by
  have ht := h.middle_fast a hB hδ k
  have he := shift_ball h.small b r
  constructor
  · have hn : DifferentiableOn ℂ
        (ratios (part b z Δ ε) (numerator b z Δ ε (middle U k)) n) (ball 0 r) :=
      fun t hw => ((diff_num b z Δ ε (middle U k) n t).div (diff_num b z Δ ε 1 n t)
        (norm_pos_iff.mp ((pow_pos (Real.exp_pos _) _).trans_le (hl _ hw n)))).differentiableWithinAt
    exact hn.comp (by unfold shift; fun_prop) he
  intro w hw
  have hu := he hw
  have hv := (mem_ball_zero_iff.mp hu).le.trans hr
  rw [mul_right_comm (spend ..)]
  exact ⟨ht.finite h.pos hv (hl _ hu) (empty_mean ..) n,
    (ht.point h.pos hv (hl _ hu) (by rw [empty_mean,norm_zero];norm_num)).1⟩

theorem evaluation (h : 0 < ε) (u z Δ : ℝ) (k n : ℕ) :
    evalAt b z Δ ε U k n u = mean (freeExponent u z Δ n) (middle U k n) := by
  have he : b+ε*((u-b)/ε) = u := by rw [mul_div_cancel₀ _ h.ne'];ring
  rw [evalAt,shift,←Complex.ofReal_sub,←Complex.ofReal_div,ratios,num_real,he,
    mul_div_cancel_right₀]
  rw [part_real]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

#print axioms Interval.values
#print axioms evaluation
end XXZ.StringsIX.TraceLimit
end
