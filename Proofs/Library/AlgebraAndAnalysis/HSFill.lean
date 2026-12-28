import XXZ.PhaseFourStationNodes

/-! Fill a removable singularity by its punctured limit. A bound along
the imaginary axis suffices for a meromorphic function. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.Paper93B.HS

def fill (f : ℂ → ℂ) (z : ℂ) := limUnder (𝓝[≠] z) f

variable {f : ℂ → ℂ} {α : ℂ} {B : ℝ}

theorem fill_eq (hf : ContinuousAt f α) : fill f α = f α :=
  (hf.tendsto.mono_left (nhdsWithin_le_nhds (s:={α}ᶜ))).limUnder_eq

theorem fill_germ (hf : MeromorphicAt f α) : f =ᶠ[𝓝[≠] α] fill f :=
  hf.eventually_analyticAt.mono fun _ h => (fill_eq h.continuousAt).symm

theorem fill_regular (hf : AnalyticAt ℂ f α) : AnalyticAt ℂ (fill f) α :=
  hf.congr (hf.eventually_analyticAt.mono fun _ h => (fill_eq h.continuousAt).symm)

theorem fill_axis (hf : MeromorphicAt f α) (ha : α.re = 0)
    (hb : ∀ᶠ z in 𝓝[≠] α, z.re = 0 → ‖f z‖ ≤ B) :
    AnalyticAt ℂ (fill f) α ∧ f =ᶠ[𝓝[≠] α] fill f ∧ ‖fill f α‖ ≤ B := by
  have hh : ∃ᶠ z in 𝓝[≠] α, ‖f z‖ ≤ B :=
    ((Step65.Station.axis_limit ha).and_eventually hb).mono fun _ h => h.2 h.1
  have ho : 0 ≤ meromorphicOrderAt f α := by
    by_contra! h
    have ht := tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg h)
    obtain ⟨z,hz,hz'⟩ := (hh.and_eventually (ht.eventually (eventually_gt_atTop B))).exists
    exact not_lt.mpr hz hz'
  obtain ⟨g,hg,he⟩ := hf.meromorphicOrderAt_nonneg_iff.mp ho
  have ht : Tendsto f (𝓝[≠] α) (𝓝 (g α)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm
  have h₀ : fill f α = g α := ht.limUnder_eq
  exact ⟨hg.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    (he.symm.trans (fill_germ hf)) h₀.symm),fill_germ hf,
      by rw [h₀]; exact le_of_tendsto_of_frequently ht.norm hh⟩

end XXZ.Paper93B.HS
end
