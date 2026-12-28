import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Apply the identity theorem only to cross products of holomorphic
functions. This permits isolated zeros of either denominator. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {U : Set ℂ} {p q : ℂ} {u v : ℝ} {T S : ℝ → ℝ}

theorem from_puncture (hU : U ∈ 𝓝[≠] (0:ℂ)) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z = 0) :
    ∀ z ∈ U, f z = 0 := by
  have h₁ := (eventually_nhdsWithin_iff.mp he).eventually_nhds.filter_mono
    (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  have h₂ : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 := self_mem_nhdsWithin
  have h₃ : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ U := hU
  obtain ⟨z,hz,hn,ht⟩ := (h₃.and (h₂.and h₁)).exists
  have heq : f =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [ht,eventually_ne_nhds hn] with w hw hne
    exact hw hne
  exact fun _ hw => hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hz heq hw

theorem from_interval (huv : u < v) (hc : IsPreconnected U)
    (hU : ∀ x ∈ Set.Ioo u v, (x:ℂ)+p ∈ U) (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U)
    (he : ∀ x ∈ Set.Ioo u v, f ((x:ℂ)+p) = g ((x:ℂ)+p)) :
    Set.EqOn f g U := by
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr huv
  have ht : Tendsto (fun t : ℝ => (t:ℂ)+p) (𝓝[≠] x) (𝓝[≠] ((x:ℂ)+p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_ofReal.tendsto x).add_const p).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t hne
    exact fun h => hne (ofReal_injective (add_right_cancel h))
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hc (hU x hx)
  intro hn
  have hi : ∀ᶠ t in 𝓝[≠] x, t ∈ Set.Ioo u v := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)
  obtain ⟨t,hi',hne⟩ := (hi.and (ht.eventually hn)).exists
  exact hne (he t hi')

/-- A row is represented on the translated real interval by N/D.
The origin in these coordinates is the candidate singular point. -/
structure Row (T : ℝ → ℝ) (p : ℂ) (u v : ℝ) (U : Set ℂ) where
  N : ℂ → ℂ
  D : ℂ → ℂ
  hN : AnalyticOnNhd ℂ N U
  hD : AnalyticOnNhd ℂ D U
  line : ∀ x ∈ Set.Ioo u v, N ((x:ℂ)+p) = (T x:ℂ) * D ((x:ℂ)+p)

def Represents (N D H : ℂ → ℂ) := ∀ᶠ z in 𝓝[≠] (0:ℂ), N z = H z * D z

theorem proportional (huv : u < v) (hc : IsPreconnected U) (h₀ : U ∈ 𝓝[≠] (0:ℂ))
    (hU : ∀ x ∈ Set.Ioo u v, (x:ℂ)+p ∈ U)
    (r : Row T p u v U) (s : Row S p u v U) (k : ℝ)
    (hs : ∀ᶠ z in 𝓝[≠] (0:ℂ), s.D z ≠ 0)
    (he : ∀ x ∈ Set.Ioo u v, T x = k * S x) :
    Represents r.N r.D (fun z => (k:ℂ) * s.N z / s.D z) := by
  have hL : AnalyticOnNhd ℂ (fun z => r.N z * s.D z) U := fun z hz => (r.hN z hz).mul (s.hD z hz)
  have hR : AnalyticOnNhd ℂ (fun z => (k:ℂ)*s.N z*r.D z) U := fun z hz =>
    (analyticAt_const.mul (s.hN z hz)).mul (r.hD z hz)
  have h := from_interval huv hc hU hL hR (by
    intro x hx
    rw [r.line x hx,s.line x hx,he x hx,ofReal_mul]
    ring)
  have hu : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ U := h₀
  filter_upwards [hu,hs] with z hz hD
  rw [div_mul_eq_mul_div,eq_div_iff hD]
  exact h hz

#print axioms XXZ.AnnalsGibbs.Distinct.from_puncture
#print axioms XXZ.AnnalsGibbs.Distinct.from_interval
#print axioms XXZ.AnnalsGibbs.Distinct.proportional
end XXZ.AnnalsGibbs.Distinct
end
