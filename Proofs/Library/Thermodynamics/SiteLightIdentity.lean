import XXZ.PhaseFourSiteLightUniform
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Step 70 fusion §1.1. Apply the identity theorem to a
subsequential holomorphic limit. Eventual holomorphy is needed
only on a neighborhood of each point, with no uniformity near
the two edges of the strip. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single

variable {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {S : Set ℂ}

def LocallyHolomorphic (G : ℕ → ℂ → ℂ) (S : Set ℂ) :=
  ∀ z ∈ S, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ S ∧ ∀ᶠ n in atTop, DifferentiableOn ℂ (G n) U

theorem LocallyHolomorphic.limit (h : LocallyHolomorphic G S) {l : Filter ℕ}
    [l.NeBot] (hl : l ≤ atTop) (hg : TendstoLocallyUniformlyOn G g l S) :
    AnalyticOnNhd ℂ g S := by
  intro z hz
  obtain ⟨U,hU,hz',hu,he⟩ := h z hz
  have hd := (hg.mono hu).differentiableOn (he.filter_mono hl) hU
  exact hd.analyticOnNhd hU z hz'

theorem extend (h : LocallyHolomorphic G S) (hb : Bounded G S) (ho : Oscillation G S)
    (hg : AnalyticOnNhd ℂ g S) (hs : IsPreconnected S) {z : ℂ} (hz : z∈S)
    (hc : ∃ᶠ w in 𝓝[≠] z, w ∈ S ∧ Tendsto (fun n => G n w) atTop (𝓝 (g w))) :
    TendstoLocallyUniformlyOn G g atTop S := by
  refine normal_limit hb ho fun l hl f hf => ?_
  have ha := h.limit hl hf
  refine ha.eqOn_of_preconnected_of_frequently_eq hg hs hz (hc.mono ?_)
  exact fun _ hw => tendsto_nhds_unique (hf.tendsto_at hw.1) (hw.2.mono_left hl)

theorem extend_real (h : LocallyHolomorphic G S) (hb : Bounded G S) (ho : Oscillation G S)
    (hg : AnalyticOnNhd ℂ g S) (hs : IsPreconnected S) {x : ℝ} (hx : (x:ℂ)∈S)
    (hc : ∀ᶠ y : ℝ in 𝓝 x, (y:ℂ) ∈ S ∧ Tendsto (fun n => G n y) atTop (𝓝 (g y))) :
    TendstoLocallyUniformlyOn G g atTop S := by
  have hr : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun he => hy (Complex.ofReal_injective he)
  refine extend h hb ho hg hs hx ?_
  intro hn
  obtain ⟨y,hy,he⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and (hr.eventually hn)).exists
  exact he hy

end XXZ.Step70.Fusion.Band.Single
end
