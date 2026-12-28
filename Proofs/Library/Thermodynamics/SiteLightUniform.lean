import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! Step 70 fusion §1.1. Pointwise limits along an ultrafilter
exist by compactness. Eventual equicontinuity makes the convergence
locally uniform. This formulation does not need functions on the
entire strip to be regular at one common finite length. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
variable {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {S : Set ℂ}

def Bounded (G : ℕ → ℂ → ℂ) (S : Set ℂ) :=
  ∀ z ∈ S, ∃ C : ℝ, ∀ᶠ n in atTop, ‖G n z‖ ≤ C

def Oscillation (G : ℕ → ℂ → ℂ) (S : Set ℂ) :=
  ∀ z ∈ S, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0<r ∧ ∀ᶠ n in atTop,
    ∀ w ∈ ball z r, dist (G n w) (G n z) < ε

theorem Bounded.along (h : Bounded G S) (l : Ultrafilter ℕ)
    (hl : (l:Filter ℕ) ≤ atTop) :
    ∃ g : ℂ → ℂ, ∀ z ∈ S, Tendsto (fun n => G n z) l (𝓝 (g z)) := by
  classical
  have hh (z : ℂ) : ∃ y : ℂ, z ∈ S → Tendsto (fun n => G n z) l (𝓝 y) := by
    by_cases hz : z ∈ S
    · obtain ⟨C,hC⟩ := h z hz
      have he : closedBall (0:ℂ) C ∈ l.map (fun n => G n z) := by
        change ∀ᶠ n in (l:Filter ℕ), G n z ∈ closedBall (0:ℂ) C
        exact (hC.filter_mono hl).mono fun n hn => mem_closedBall.mpr (by rwa [dist_zero_right])
      obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds' _ he
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun he => (hz he).elim⟩
  choose f hf using hh
  exact ⟨f,hf⟩

theorem Oscillation.locally {l : Filter ℕ} [l.NeBot] (h : Oscillation G S)
    (hl : l≤atTop) (hg : ∀ z ∈ S, Tendsto (fun n => G n z) l (𝓝 (g z))) :
    TendstoLocallyUniformlyOn G g l S := by
  intro u hu z hz
  obtain ⟨ε,he,hu'⟩ := Metric.mem_uniformity_dist.mp hu
  have he' : 0 < ε/4 := by positivity
  obtain ⟨r,hr,hh⟩ := h z hz _ he'
  have hb : ball z r ∩ S ∈ 𝓝[S] z :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)) self_mem_nhdsWithin
  refine ⟨_,hb,?_⟩
  filter_upwards [hh.filter_mono hl,Metric.tendsto_nhds.mp (hg z hz) _ he'] with n hn hw
  intro w hw'
  have h₀ : dist (g w) (g z) ≤ ε/4 := le_of_tendsto ((hg w hw'.2).dist (hg z hz))
    ((hh.filter_mono hl).mono fun _ he => (he w hw'.1).le)
  apply hu'
  change dist (G n z) (g z) < ε/4 at hw
  linarith [dist_triangle (g w) (g z) (G n w),dist_triangle (g z) (G n z) (G n w),
    dist_comm (G n z) (g z),dist_comm (G n w) (G n z),hn w hw'.1]

theorem normal_limit (hb : Bounded G S) (ho : Oscillation G S)
    (hu : ∀ (l : Ultrafilter ℕ), (l:Filter ℕ) ≤ atTop → ∀ g' : ℂ → ℂ,
      TendstoLocallyUniformlyOn G g' l S → EqOn g' g S) :
    TendstoLocallyUniformlyOn G g atTop S := by
  have he (z : ℂ) (hz : z ∈ S) : Tendsto (fun n => G n z) atTop (𝓝 (g z)) := by
    refine (tendsto_iff_ultrafilter _ _ _).mpr fun l hl => ?_
    obtain ⟨f,hf⟩ := hb.along l hl
    rw [←hu l hl f (ho.locally hl hf) hz]
    exact hf z hz
  exact ho.locally le_rfl he

end XXZ.Step70.Fusion.Band.Single
end
