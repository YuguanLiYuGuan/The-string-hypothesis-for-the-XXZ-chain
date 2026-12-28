import StringsIX.MuIXDisk
import StringsIX.MuIXShrink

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


theorem analytic_bulk (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (hδ : 64*d ≤ δ) :
    AnalyticAt ℝ (fun u : ℝ =>
      ∑' k, bulkMean (freeExponent u z Δ) (translates false U) k) b := by
  obtain ⟨r,hr,hr',hl⟩ := h.lower
  have hv := h.middle_disk a hB hδ hr' hl
  simp only [Disk] at hv
  choose f df bf tf using hv
  let v := fun u => ∑' k, f k u
  have he := h.small
  have hp := mul_pos he hr
  have hs : DifferentiableOn ℂ v (ball (b:ℂ) (ε*r)) :=
    Complex.differentiableOn_tsum_of_summable_norm (F:=f)
      (geoms h.pos (spend B C d * overhead d) 0).summable df isOpen_ball bf
  have ht := hs.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hp))
  refine (ht.restrictScalars.comp (Complex.ofRealCLM.analyticAt _)).congr ?_
  filter_upwards [(Complex.continuous_ofReal.tendsto b)
    (ball_mem_nhds (b:ℂ) hp)] with u hu
  change v (u:ℂ) = _
  apply tsum_congr
  intro k
  have hw := shift_ball he b r hu
  rw [mem_ball_zero_iff,shift,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.norm_real,
    Real.norm_eq_abs] at hw
  have hu' := h.inside (show |(u-b)/ε| ≤ 1 by linarith)
  rw [mul_div_cancel₀ _ he.ne',show b + (u-b) = u by ring] at hu'
  exact tendsto_nhds_unique (tf k u hu) (middle_tendsto hu'
    (by linarith [h.coeff]) (by have hd := h.pos; positivity) k)

theorem analytic_local
    (hl : LocalReturns (freeExponent b z Δ) U B δ)
    (hB : 0 < B) (hd : 0 < δ)
    (hc : BergamaschiChen (linkTemperature b z Δ)) :
    AnalyticAt ℝ (fun u : ℝ =>
      ∑' k, bulkMean (freeExponent u z Δ) (translates false U) k) b := by
  have hp := cutConstant_pos (16*Bond.size b z Δ)
  have ha := hl.translates (free_self b z Δ) hB.le hp (xxz_cut le_rfl) false
  obtain ⟨ε,d,C,h⟩ := links hc
  obtain ⟨η,a,hi,hs⟩ := h.shrink hd
  exact analytic_bulk hi ha (by positivity) hs

theorem analytic_mu {c : XXZ.StringsIX.Resonance.Model} (h : c.strip) (a : Bool)
    (hc : BergamaschiChen (linkTemperature b z Δ)) :
    AnalyticAt ℝ (fun t => c.mu a t z Δ) b := by
  obtain ⟨T,γ,hT,hg,ha⟩ := uniform_returns h false a b z Δ
  unfold mu localSeries
  rw [translated_array]
  exact analytic_local ha.self_of_nhds hT hg hc

#print axioms analytic_bulk
#print axioms analytic_local
#print axioms analytic_mu
end XXZ.StringsIX.TraceLimit
end
