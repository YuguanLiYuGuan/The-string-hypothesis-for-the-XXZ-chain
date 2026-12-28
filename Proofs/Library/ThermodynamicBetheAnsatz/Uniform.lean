import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
Holomorphic families in the uniform norm.

If z ↦ f z a is holomorphic on a fixed disc for every a, with a bound that
does not depend on a, then z ↦ f z is holomorphic as a map into the bounded
continuous functions.  Two applications of the Schwarz lemma bound the second
difference quotients uniformly in a.  This is the only passage from pointwise
analyticity to analyticity in the uniform norm used for the infinite tables.
-/

open Metric Filter Set Complex
open scoped Topology BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

/-- The difference quotient at the centre is Lipschitz with a constant that
depends only on the radius and on the bound. -/
theorem slope_lipschitz {g : ℂ → ℂ} {z₀ z : ℂ} {r M : ℝ}
    (hg : DifferentiableOn ℂ g (ball z₀ r)) (hM : ∀ w ∈ ball z₀ r, ‖g w‖ ≤ M)
    (hz : z ∈ ball z₀ r) :
    dist (dslope g z₀ z) (deriv g z₀) ≤
      (2 * ((2 * M + 1) / r) + 1) / r * dist z z₀ := by
  have hr : 0 < r := pos_of_mem_ball hz
  have hc : z₀ ∈ ball z₀ r := mem_ball_self hr
  have h₁ : MapsTo g (ball z₀ r) (ball (g z₀) (2 * M + 1)) := by
    intro w hw
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le (g w) (g z₀), hM w hw, hM z₀ hc]
  have hs : ∀ w ∈ ball z₀ r, ‖dslope g z₀ w‖ ≤ (2 * M + 1) / r := fun w hw =>
    norm_dslope_le_div_of_mapsTo_ball hg (h₁.mono_right ball_subset_closedBall) hw
  have hd : DifferentiableOn ℂ (dslope g z₀) (ball z₀ r) :=
    (differentiableOn_dslope (ball_mem_nhds _ hr)).2 hg
  have h₂ : MapsTo (dslope g z₀) (ball z₀ r)
      (ball (dslope g z₀ z₀) (2 * ((2 * M + 1) / r) + 1)) := by
    intro w hw
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le (dslope g z₀ w) (dslope g z₀ z₀), hs w hw, hs z₀ hc]
  have h := dist_le_div_mul_dist_of_mapsTo_ball hd (h₂.mono_right ball_subset_closedBall) hz
  rwa [dslope_same] at h

variable {α : Type*} [TopologicalSpace α]

theorem differentiableAt_uniform {f : ℂ → α →ᵇ ℂ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ ball z₀ r, ‖f z‖ ≤ M)
    (hf : ∀ a, DifferentiableOn ℂ (fun z => f z a) (ball z₀ r)) :
    DifferentiableAt ℂ f z₀ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₀ (mem_ball_self hr))
  set K := (2 * ((2 * M + 1) / r) + 1) / r with hK
  have hKpos : 0 < K := by positivity
  have key : ∀ z ∈ ball z₀ r, z ≠ z₀ → ∀ a,
      ‖slope f z₀ z a - deriv (fun z => f z a) z₀‖ ≤ K * dist z z₀ := by
    intro z hz hne a
    have h := slope_lipschitz (hf a)
      (fun w hw => ((f w).norm_coe_le_norm a).trans (hM w hw)) hz
    rw [dslope_of_ne _ hne, dist_eq_norm] at h
    simpa [slope_def_module] using h
  have hC : Cauchy (map (slope f z₀) (𝓝[≠] z₀)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    set δ := min r (ε / (4 * K)) with hδ
    have hδ0 : 0 < δ := lt_min hr (by positivity)
    refine ⟨slope f z₀ '' (ball z₀ δ \ {z₀}), image_mem_map ?_, ?_⟩
    · rw [sdiff_eq, inter_comm]
      exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hδ0)
    rintro _ ⟨z, ⟨hz, hzn⟩, rfl⟩ _ ⟨w, ⟨hw, hwn⟩, rfl⟩
    have hb : ∀ v ∈ ball z₀ δ, v ≠ z₀ → ∀ a,
        ‖slope f z₀ v a - deriv (fun z => f z a) z₀‖ ≤ ε / 4 := by
      intro v hv hvn a
      refine (key v (ball_subset_ball (min_le_left _ _) hv) hvn a).trans ?_
      have : dist v z₀ ≤ ε / (4 * K) := (mem_ball.1 hv).le.trans (min_le_right _ _)
      calc K * dist v z₀ ≤ K * (ε / (4 * K)) := by gcongr
        _ = ε / 4 := by field_simp
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ ε / 2)).2
      fun a => ?_) (half_lt_self hε)
    rw [dist_eq_norm]
    have h := norm_sub_le (slope f z₀ z a - deriv (fun z => f z a) z₀)
      (slope f z₀ w a - deriv (fun z => f z a) z₀)
    rw [sub_sub_sub_cancel_right] at h
    linarith [hb z hz hzn a, hb w hw hwn a]
  obtain ⟨f', h'⟩ := cauchy_map_iff_exists_tendsto.1 hC
  exact (hasDerivAt_iff_tendsto_slope.2 h').differentiableAt

/-- Local bounds that are uniform in the parameter suffice on an open set. -/
theorem differentiableOn_uniform {f : ℂ → α →ᵇ ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hb : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ M)
    (hf : ∀ a, DifferentiableOn ℂ (fun z => f z a) U) : DifferentiableOn ℂ f U := by
  intro z hz
  obtain ⟨M, hM⟩ := hb z hz
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hM.and (hU.mem_nhds hz))
  exact (differentiableAt_uniform hr (fun w hw => (h w hw).1)
    (fun a => (hf a).mono fun w hw => (h w hw).2)).differentiableWithinAt

theorem hasDerivAt_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : 𝕜 → α →ᵇ F} {f' : α →ᵇ F}
    {z : 𝕜} (h : HasDerivAt f f' z) (a : α) : HasDerivAt (fun w => f w a) (f' a) z :=
  ((BoundedContinuousFunction.evalCLM 𝕜 a : (α →ᵇ F) →L[𝕜] F).hasFDerivAt).comp_hasDerivAt z h

#print axioms slope_lipschitz
#print axioms differentiableAt_uniform
#print axioms differentiableOn_uniform
#print axioms hasDerivAt_eval
end XXZ.AnnalsGibbs.TBA
