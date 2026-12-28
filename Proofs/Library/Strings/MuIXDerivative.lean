import StringsIX.MuIXValues
import StringsIX.MuIXSum
import StringsIX.TrIXJets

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


/-- Any length schedule for which each fixed insertion recedes from
both ends is allowed here. The operator is centred by middle. -/
theorem Interval.middle_derivative (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (hδ : 64*d ≤ δ)
    {s : ℕ → ℕ → ℕ} {l : ℕ → ℕ}
    (hs : ∀ k, Tendsto (s k) atTop atTop) (hl : Tendsto l atTop atTop) (m : ℕ) :
    Tendsto (fun n => iteratedDeriv m (fun t =>
        ∑ k ∈ range (l n), mean (freeExponent t z Δ (s k n)) (middle U k (s k n))) b)
      atTop (𝓝 (iteratedDeriv m (fun t =>
        ∑' k, bulkMean (freeExponent t z Δ) (translates false U) k) b)) := by
  obtain ⟨r,hr,hr',hZ⟩ := h.lower
  have hv := h.values a hB hδ hr' hZ
  let K (k : ℕ) := spend B C d * overhead d * Real.exp (-d*k)
  have hK : Summable K := (geoms h.pos (spend B C d * overhead d) 0).summable
  have h0 := mem_ball_self (x:=(b:ℂ)) (mul_pos h.small hr)
  have hk (k : ℕ) : 0 ≤ K k := (norm_nonneg _).trans ((hv k 0).2 b h0).1
  let F := fun k n => evalAt b z Δ ε U k (s k n)
  obtain ⟨hd,ht⟩ := truncated (F:=F) (g:=evalLimit b z Δ ε U) isOpen_ball hl hK hk
    (fun k n => (hv k (s k n)).1)
    (fun k n w hw => ((hv k (s k n)).2 w hw).1)
    (fun k w hw => (((hv k 0).2 w hw).2).comp (hs k))
  refine jets isOpen_ball h0 ht hd ?_ ?_ m
  · intro n
    refine Eventually.of_forall fun u => sum_congr rfl fun k _ => ?_
    exact (evaluation h.small u z Δ k (s k n)).symm
  filter_upwards [(Complex.continuous_ofReal.tendsto b)
    (ball_mem_nhds (b:ℂ) (mul_pos h.small hr))] with u hu
  have hw := shift_ball h.small b r hu
  rw [mem_ball_zero_iff,shift,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.norm_real,
    Real.norm_eq_abs] at hw
  have hu' := h.inside (show |(u-b)/ε| ≤ 1 by linarith)
  rw [mul_div_cancel₀ _ h.small.ne',show b+(u-b)=u by ring] at hu'
  refine tsum_congr fun k => tendsto_nhds_unique (middle_tendsto hu'
    (by linarith [h.coeff]) (by have hd' := h.pos; positivity) k) ?_
  exact (((hv k 0).2 u hu).2).congr fun n => evaluation h.small u z Δ k n

#print axioms Interval.middle_derivative
end XXZ.StringsIX.TraceLimit
end
