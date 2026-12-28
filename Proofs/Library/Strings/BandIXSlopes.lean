import StringsIX.BandIXComplex

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}
variable {U V : ℝ → ℕ → ℂ} {v : Fin d → ℂ}

open scoped Classical in
theorem FreeAnalytic.slope (h : FreeAnalytic z Δ) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hy : Good W (m+1) a) (b : ℝ) :
    AnalyticAt ℂ (fun y => deriv (fun t => Z W z t (m+1) y) b) a := by
  obtain ⟨ρ,K,hr,hk,hp⟩ := h b
  obtain ⟨e,he,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((regular_open W _).mem_nhds hy)
  obtain ⟨r,C,hr',hc⟩ := ratio hp hk hr hW hw hΔ m (isCompact_closedBall a e)
    (fun _ hz => hs hz)
  let F (t : ℝ) (w : ℂ) := if (t:ℂ) ∈ ball (b:ℂ) r then
    _root_.slope (fun u => Z W z u (m+1) w) b t else 0
  let A := fun y => deriv (fun t => Z W z t (m+1) y) b
  have hd (t : ℝ) : DifferentiableOn ℂ (F t) (ball a e) := by
    by_cases ht : (t:ℂ) ∈ ball (b:ℂ) r
    · simp only [F,ite_eq_left ht,slope_def_module]
      intro w hw'
      have ha (u : ℝ) := ((h.spectral hW hw hΔ u m).2 w
        (hs (ball_subset_closedBall hw'))).differentiableAt
      exact ((ha t).sub (ha b)).const_smul _ |>.differentiableWithinAt
    simp only [F,ite_eq_right ht]
    exact differentiableOn_const _
  have hbd (w : ℂ) (hw' : w ∈ ball a e) :
      ∃ B, ∀ᶠ u in 𝓝 w, ∀ t, ‖F t u‖ ≤ B := by
    refine ⟨max 0 ((C+C)/r),?_⟩
    filter_upwards [isOpen_ball.mem_nhds hw'] with u hu t
    unfold F
    split
    · exact le_max_of_le_right ((hc _ (ball_subset_closedBall hu)).slope_bound hr'
        (fun q => (h.regular hW hw hΔ (hs (ball_subset_closedBall hu)) q).2) (by assumption))
    exact le_max_of_le_left (norm_zero.le)
  have ht (w : ℂ) (hw' : w ∈ ball a e) : Tendsto (fun t => F t w) (𝓝[≠] b) (𝓝 (A w)) := by
    have ha := (h.regular hW hw hΔ (hs (ball_subset_closedBall hw')) b).1
    refine (hasDerivAt_iff_tendsto_slope.mp ha.differentiableAt.hasDerivAt).congr' ?_
    filter_upwards [(show ∀ᶠ t : ℝ in 𝓝 b, (t:ℂ) ∈ ball (b:ℂ) r from
      Complex.continuous_ofReal.continuousAt (ball_mem_nhds (b:ℂ) hr')).filter_mono nhdsWithin_le_nhds] with t ht'
    exact (ite_eq_left ht').symm
  exact (XXZ.StringsIX.locally_of_pointwise (F:=F) (f:=A) isOpen_ball hd hbd ht).2.analyticAt
    (ball_mem_nhds _ he)

#print axioms FreeAnalytic.slope
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
