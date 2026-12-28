import StringsIX.CoreIXActualBounds
import StringsIX.LocalUniform

/-! Holomorphy of the scalar functions μ₀, μₛ in the spectral strip.
The proof requires only existence of the central limits at each spectral
point. We give both the finite-interval limit and the locally uniform sum
over return lengths, with its derivative. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable {c : Model} {b z Δ : ℝ} {a : Bool} {u : ℂ}
  (hc : c.p.Coprime c.s)
  (hl : ∀ u ∈ c.returnRegion, (c.returnModel u).ReturnLimit a b z Δ)

include hc hl in
theorem spectral_terms_compact {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ c.returnRegion) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ u ∈ K,
      (∀ k, ‖(c.returnModel u).localSeries a b z Δ k‖ ≤ B*Real.exp (-δ*k)) ∧
      (∀ R, ‖(∑ k : Fin R, (c.returnModel u).localSeries a b z Δ k.val) -
        (c.returnModel u).mu a b z Δ‖ ≤ seriesCost B δ * Real.exp (-δ*R)) := by
  obtain ⟨B,δ,hB,hδ,hd⟩ := compact_padding hc hk hs a b z Δ
  refine ⟨B,δ,hB,hδ,fun u hu => ?_⟩
  have h (k : ℕ) : ‖(c.returnModel u).localSeries a b z Δ k‖ ≤ B*Real.exp (-δ*k) :=
    le_of_tendsto ((hl u (hs hu)).terms k).norm (Eventually.of_forall fun N => hd u hu N k)
  exact ⟨h,series_tail hδ h⟩

include hc hl in
theorem spectral_term_analytic (k : ℕ) :
    AnalyticOnNhd ℂ (fun u => (c.returnModel u).localSeries a b z Δ k) c.returnRegion := by
  let F (N : ℕ) (u : ℂ) := (c.returnModel u).paddingMean a b z Δ k N
  have hD (N) : DifferentiableOn ℂ (F N) c.returnRegion := fun u hu =>
    (c.padding_analytic hu.1 a b z Δ k N).differentiableAt.differentiableWithinAt
  have hB : ∀ u ∈ c.returnRegion, ∃ C : ℝ, ∀ᶠ v in 𝓝 u, ∀ N, ‖F N v‖ ≤ C := by
    intro u hu
    obtain ⟨K,⟨hU,hK⟩,hs⟩ := (compact_basis_nhds u).mem_iff.mp (c.returnRegion_open.mem_nhds hu)
    obtain ⟨B,δ,_,_,hd⟩ := compact_padding hc hK hs a b z Δ
    exact ⟨B*Real.exp (-δ*k),Eventually.mono (show ∀ᶠ v in 𝓝 u, v ∈ K from hU) fun v hv N => hd v hv N k⟩
  exact (locally_of_pointwise (f:=fun v => (c.returnModel v).localSeries a b z Δ k)
    c.returnRegion_open hD hB (fun u hu => (hl u hu).terms k)).2.analyticOnNhd c.returnRegion_open

include hc hl in
theorem spectral_finite_limit :
    TendstoLocallyUniformlyOn (fun N u => (c.returnModel u).finiteMu a b z Δ N)
      (fun u => (c.returnModel u).mu a b z Δ) atTop c.returnRegion ∧
    AnalyticOnNhd ℂ (fun u => (c.returnModel u).mu a b z Δ) c.returnRegion := by
  have hD (N) : DifferentiableOn ℂ (fun u => (c.returnModel u).finiteMu a b z Δ N)
      c.returnRegion := fun u hu =>
    (c.finiteMu_analytic hu.1 a b z Δ N).differentiableAt.differentiableWithinAt
  have hB : ∀ u ∈ c.returnRegion, ∃ C : ℝ, ∀ᶠ v in 𝓝 u, ∀ N,
      ‖(c.returnModel v).finiteMu a b z Δ N‖ ≤ C := by
    intro u hu
    obtain ⟨K,⟨hU,hK⟩,hs⟩ := (compact_basis_nhds u).mem_iff.mp (c.returnRegion_open.mem_nhds hu)
    obtain ⟨B,hd⟩ := compact_finiteMu hc hK hs a b z Δ
    exact ⟨B,Eventually.mono (show ∀ᶠ v in 𝓝 u, v ∈ K from hU) hd⟩
  obtain ⟨h,h'⟩ := locally_of_pointwise (f:=fun v => (c.returnModel v).mu a b z Δ)
    c.returnRegion_open hD hB (fun u hu => (hl u hu).finite)
  exact ⟨h,h'.analyticOnNhd c.returnRegion_open⟩

include hc hl in
theorem spectral_return_series :
    TendstoLocallyUniformlyOn
      (fun S : Finset ℕ => fun u => ∑ k ∈ S, (c.returnModel u).localSeries a b z Δ k)
      (fun u => (c.returnModel u).mu a b z Δ) atTop c.returnRegion := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact c.returnRegion_open]
  intro K hs hk
  obtain ⟨B,δ,_,hδ,h⟩ := spectral_terms_compact hc hl hk hs
  have hh : Summable (fun k : ℕ => B*Real.exp (-δ*k)) := (geoms hδ B 0).summable
  exact tendstoUniformlyOn_tsum (f:=fun k u => (c.returnModel u).localSeries a b z Δ k) hh
    (fun k u hu => (h u hu).1 k)

include hc hl in
theorem spectral_return_deriv (hu : u ∈ c.returnRegion) :
    HasSum (fun k => deriv (fun v => (c.returnModel v).localSeries a b z Δ k) u)
      (deriv (fun v => (c.returnModel v).mu a b z Δ) u) := by
  obtain ⟨K,⟨hU,hK⟩,hs⟩ := (compact_basis_nhds u).mem_iff.mp (c.returnRegion_open.mem_nhds hu)
  obtain ⟨B,δ,_,hδ,h⟩ := spectral_terms_compact hc hl hK hs
  have hh : Summable (fun k : ℕ => B*Real.exp (-δ*k)) := (geoms hδ B 0).summable
  exact Complex.hasSum_deriv_of_summable_norm
    (F:=fun k v => (c.returnModel v).localSeries a b z Δ k) hh
    (fun k => (spectral_term_analytic hc hl k).differentiableOn.mono (interior_subset.trans hs))
    isOpen_interior (fun k v hv => (h v (interior_subset hv)).1 k) (mem_interior_iff_mem_nhds.mpr hU)

include hc in
theorem mu_holomorphic (hU : uniformBulk b z Δ) (a : Bool) :
    AnalyticOnNhd ℂ (fun u => (c.returnModel u).mu a b z Δ) c.returnRegion :=
  (spectral_finite_limit hc (fun _ hu => (c.returnModel_strip hc hu).returnLimit_bulk hU a)).2

include hc in
theorem mu_holomorphic_local (hi : LocalIndistinguishability) (a : Bool) (b z Δ : ℝ) :
    AnalyticOnNhd ℂ (fun u => (c.returnModel u).mu a b z Δ) c.returnRegion :=
  (spectral_finite_limit hc (fun _ hu =>
    (c.returnModel_strip hc hu).returnLimit_local hi a b z Δ)).2

#print axioms XXZ.StringsIX.Resonance.Model.spectral_terms_compact
#print axioms XXZ.StringsIX.Resonance.Model.spectral_term_analytic
#print axioms XXZ.StringsIX.Resonance.Model.spectral_finite_limit
#print axioms XXZ.StringsIX.Resonance.Model.spectral_return_series
#print axioms XXZ.StringsIX.Resonance.Model.spectral_return_deriv
#print axioms XXZ.StringsIX.Resonance.Model.mu_holomorphic
#print axioms XXZ.StringsIX.Resonance.Model.mu_holomorphic_local
end XXZ.StringsIX.Resonance.Model
end
