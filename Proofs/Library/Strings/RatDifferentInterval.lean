import StringsIX.RatDifferentDomain

/-! Find a subinterval avoiding a closed discrete exceptional set.
The original interval itself need not avoid the exceptional points. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {U : Set ℂ} {p : ℂ} {l r : ℝ}

theorem interval (hu : U ∈ codiscrete ℂ) (p : ℂ) (h : l < r) :
    ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ Set.Ioo l r ∧ ∀ x ∈ Set.Ioo a b, (x:ℂ)+p ∈ U := by
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr h
  have ht : Tendsto (fun t : ℝ => (t:ℂ)+p) (𝓝[≠] x) (𝓝[≠] ((x:ℂ)+p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_ofReal.tendsto x).add_const p).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t hne
    exact fun he => hne (ofReal_injective (add_right_cancel he))
  have hi : ∀ᶠ t in 𝓝[≠] x, t ∈ Set.Ioo l r := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)
  have hg : ∀ᶠ t : ℝ in 𝓝[≠] x, (t:ℂ)+p ∈ U := ht (nhdsNE_le_codiscrete _ hu)
  obtain ⟨y,hy,hU⟩ := (hi.and hg).exists
  have ho : ∀ᶠ t : ℝ in 𝓝 y, (t:ℂ)+p ∈ U := ((continuous_ofReal.tendsto y).add_const p)
    ((mem_codiscrete'.mp hu).1.mem_nhds hU)
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hy)).and ho)
  exact ⟨a,b,hab.1.trans hab.2,fun _ hz => (hs hz).1,fun _ hz => (hs hz).2⟩

theorem shifted_domain (hu : U ∈ codiscrete ℂ) (c : ℂ) :
    {z | z+c ∈ U} ∈ codiscrete ℂ :=
  mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun x =>
    shift_ne x c (nhdsNE_le_codiscrete _ hu)

theorem point_on_line (hu : U ∈ codiscrete ℂ) (hf : AnalyticOnNhd ℂ f U)
    (hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0) (p : ℂ) :
    ∃ x : ℝ, (x:ℂ)+p ∈ U ∧ f ((x:ℂ)+p) ≠ 0 := by
  obtain ⟨a,b,hab,_,hs⟩ := interval hu p (show (0:ℝ)<1 by norm_num)
  by_contra! h
  have he := from_interval hab (connected hu) hs hf
    (show AnalyticOnNhd ℂ (fun _ => (0:ℂ)) U from analyticOnNhd_const)
    (fun x hx => h x (hs x hx))
  have hh : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ U := nhdsNE_le_codiscrete _ hu
  obtain ⟨z,hz,h'⟩ := (hh.and hn).exists
  exact h' (he hz)

#print axioms XXZ.AnnalsGibbs.Distinct.interval
#print axioms XXZ.AnnalsGibbs.Distinct.shifted_domain
#print axioms XXZ.AnnalsGibbs.Distinct.point_on_line
end XXZ.AnnalsGibbs.Distinct
end
