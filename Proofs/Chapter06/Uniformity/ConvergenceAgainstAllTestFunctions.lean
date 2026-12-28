import StringsIX.GridIXWeak

/-! Section 6. The probability filter on samples need not have a countable
basis. Apply the argument of StringsIX.GridIX.finite_weak to its image
constraints for rational intervals and total mass. Uses Mathlib (Apache 2.0)
MeasureTheory/Measure/Portmanteau.lean, IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter MeasureTheory
open scoped Topology NNReal
set_option autoImplicit false

theorem weak_any_filter {ι : Type*} {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ} {l : Filter ι}
    (hm : Tendsto (fun i => (μ i).mass) l (𝓝 ν.mass))
    (hi : ∀ x y : ℝ, Tendsto (fun i => μ i (Ioc x y)) l (𝓝 (ν (Ioc x y)))) :
    Tendsto μ l (𝓝 ν) := by
  let I (v : ℚ × ℚ) := Ioc (v.1:ℝ) (v.2:ℝ)
  let F : Filter ι := comap (fun i => (μ i).mass) (𝓝 ν.mass) ⊓
    ⨅ v : ℚ × ℚ, comap (fun i => μ i (I v)) (𝓝 (ν (I v)))
  have hle : l ≤ F := le_inf (tendsto_iff_comap.mp hm)
    (le_iInf fun v => tendsto_iff_comap.mp (hi v.1 v.2))
  suffices h : Tendsto μ F (𝓝 ν) from h.mono_left hle
  have hf : Tendsto (fun i => (μ i).mass) F (𝓝 ν.mass) := tendsto_iff_comap.mpr inf_le_left
  by_cases hz : ν = 0
  · subst ν
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hf
  have hp := (ν.mass_ne_zero_iff).mpr hz
  have ht := hf.eventually (eventually_ne_nhds hp)
  refine (FiniteMeasure.tendsto_normalize_iff_tendsto hz).mp ⟨?_,hf⟩
  apply (isPiSystem_Ioc (fun r : ℚ => (r:ℝ)) (fun r : ℚ => (r:ℝ))).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨x,y,_,rfl⟩
    exact measurableSet_Ioc
  · intro V ho x hx
    obtain ⟨a,d,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨b,hb,hd⟩ := exists_rat_btwn hx'.2
    obtain ⟨c,hac,hc⟩ := exists_rat_btwn hx'.1
    refine ⟨Ioc (c:ℝ) (b:ℝ),⟨c,b,hc.trans hb,rfl⟩,Ioc_mem_nhds hc hb,?_⟩
    exact fun y hy => hsub ⟨hac.trans hy.1,hy.2.trans_lt hd⟩
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [ν.normalize_eq_of_ne_zero hz]
  have hy : Tendsto (fun i => μ i (I (x,y))) F (𝓝 (ν (I (x,y)))) :=
    tendsto_iff_comap.mpr (inf_le_right.trans (iInf_le _ (x,y)))
  apply ((hf.inv₀ hp).mul hy).congr'
  filter_upwards [ht] with i hi'
  exact ((μ i).normalize_eq_of_ne_zero ((μ i).mass_ne_zero_iff.mp hi') _).symm

#print axioms weak_any_filter
end XXZ.StringsIX.GridIX
