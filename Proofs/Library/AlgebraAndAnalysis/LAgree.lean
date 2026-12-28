import XXZ.Paper93BLSheet

/-! A finite list of continuous tuples with distinct limits has a unique
local labelling. Agreement on the punctured slice extends to the slice. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.Paper93B.Centre

variable {ι E F : Type} [Finite ι] [TopologicalSpace E] [Zero E]
    [NormedAddCommGroup F]

theorem distinguish {u : ι → E → F} {v : E → F} (i : ι)
    (hu : ∀ j, ContinuousAt (u j) 0) (hv : ContinuousAt v 0)
    (hi : Function.Injective fun j => u j 0) (he : v 0 = u i 0) :
    ∀ᶠ z in 𝓝 (0:E), ∀ j, u j z = v z → j=i := by
  refine eventually_all.mpr ?_
  intro j
  by_cases h : j=i
  · exact Eventually.of_forall fun _ _ => h
  have hne : u j 0 ≠ v 0 := fun e => h (hi (e.trans he))
  have ht := (hu j).tendsto.sub hv.tendsto
  filter_upwards [ht.eventually_ne (sub_ne_zero.mpr hne)] with z hz heq
  exact (hz (sub_eq_zero.mpr heq)).elim

theorem extend_slice {u v : ℂ × E → F}
    (hu : ∀ᶠ z in 𝓝 (0:ℂ × E), ContinuousAt u z)
    (hv : ∀ᶠ z in 𝓝 (0:ℂ × E), ContinuousAt v z)
    (he : ∀ᶠ z in 𝓝 (0:ℂ × E), z.1 ≠ 0 → u z=v z) :
    ∀ᶠ z in 𝓝 (0:ℂ × E), u z=v z := by
  filter_upwards [hu,hv,he.eventually_nhds] with z hu' hv' he'
  rcases z with ⟨t,c⟩
  by_cases ht : t=0
  · subst t
    have hs : Tendsto (fun a => (a,c)) (𝓝[≠] (0:ℂ)) (𝓝 ((0:ℂ),c)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique_of_eventuallyEq (hu'.tendsto.comp hs) (hv'.tendsto.comp hs)
    filter_upwards [hs.eventually he',self_mem_nhdsWithin] with t ht' ht
    exact ht' ht
  exact he'.self_of_nhds ht

end XXZ.Paper93B.Centre
