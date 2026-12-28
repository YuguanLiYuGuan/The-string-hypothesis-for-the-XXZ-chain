import StringsIX.EndIXBound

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

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

/-- Any rapidity specialization for which the boundary perturbation tends
to zero. No interchange of the two limits and no continuation in b. -/
theorem Z_tiny {α : Type} {l : Filter α} {y : α → ℂ} (hW : Physical W)
    (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ) (hc : ∀ j y, Good W (j+1) y →
      Tendsto (fun R => Chain.ratio (model W) z R (j+1) y b) atTop (𝓝 (Z W z b (j+1) y)))
    (hy : ∀ᶠ r in l, Good W (m+1) (y r))
    (hs : Tendsto (fun r => perturbation (d:=m+1) W (y r)) l (𝓝 0)) :
    Tendsto (fun r => Z W z b (m+1) (y r)) l
      (𝓝 (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hp,hδ,hc'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ nearCost Δ b z m * δ < ε := by
    have hh : Tendsto (fun x : ℝ => nearCost Δ b z m * x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (nearCost Δ b z m)
    have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := eventually_mem_nhdsWithin
    have hq : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 :=
      (show ∀ᶠ d : ℝ in 𝓝 0, d < 1 from gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    exact (hp.and (hq.and (hh.eventually (gt_mem_nhds hε)))).exists
  filter_upwards [hy,hs.eventually (ball_mem_nhds _ hp)] with a hg hV
  rw [dist_zero_right] at hV
  have ht := (hc m _ hg).dist
    (tendsto_const_nhds (x:=(XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)))
  exact lt_of_le_of_lt (le_of_tendsto ht ((eventually_ge_atTop 2).mono
    fun R hR => estimate_at hW hw hΔ b z hR hg hp hδ hV.le)) hc'

theorem nonzero_tiny {α : Type} {l : Filter α} [l.NeBot] {y : α → ℂ} (hW : Physical W)
    (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ) (hc : ∀ j y, Good W (j+1) y →
      Tendsto (fun R => Chain.ratio (model W) z R (j+1) y b) atTop (𝓝 (Z W z b (j+1) y)))
    (hy : ∀ m, ∀ᶠ r in l, Good W (m+1) (y r))
    (hs : ∀ m, Tendsto (fun r => perturbation (d:=m+1) W (y r)) l (𝓝 0)) :
    Nonvanishing W z b := by
  intro m
  have hn := Z_ne_zero W z m 0
  rw [Z_atZero] at hn
  obtain ⟨a,hg,hh⟩ := ((hy m).and ((Z_tiny hW hw hΔ hc (hy m) (hs m)).eventually
    (eventually_ne_nhds hn))).exists
  exact ⟨y a,hg,hh⟩

#print axioms Z_tiny
#print axioms nonzero_tiny
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
