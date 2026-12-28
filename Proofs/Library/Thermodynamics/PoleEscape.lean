import XXZ.PhaseFourPoleNode
noncomputable section
open Filter Real Finset
open scoped Topology
namespace XXZ.Step70.Poles
open Arithmetic Arithmetic.Near PhaseThreeCount Step65.Angle
variable {s n : ℕ} {x : ℝ}
variable {j : ℕ → ℕ} {u : ℕ → ℝ}

theorem gap_zero : Tendsto gap atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  unfold gap
  simpa using h.pow 2

theorem escape (hj : Tendsto j atTop atTop) (hu : Tendsto u atTop (𝓝 x))
    (hi : ∀ p ∈ idx n, pt p ≠ x) :
    ∀ᶠ i in atTop, ∀ p ∈ close (j i) (u i), n < p.1 := by
  have h : ∀ᶠ i in atTop, ∀ p ∈ idx n, gap (j i) < |u i-pt p| := by
    apply (eventually_all_finset _).mpr
    intro p hp
    exact (gap_zero.comp hj).eventually_lt (hu.sub_const _).abs (abs_pos.mpr (sub_ne_zero.mpr (hi p hp).symm))
  filter_upwards [h] with i h
  intro p hp
  obtain ⟨hp,hh⟩ := mem_filter.mp hp
  by_contra! he
  exact (h p (mem_sigma.mpr ⟨mem_Icc.mpr ⟨(mem hp).1,he⟩,(mem hp).2.2⟩)).not_ge hh.le

theorem irr {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) :
    ∀ p ∈ idx n, pt p ≠ 2*point a := by
  intro p hp he
  have h := pt_angle hp
  rw [he, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),
    angleOf_point (Set.Ioo_subset_Icc_self ha)] at h
  exact hi ⟨_,h.symm⟩

end XXZ.Step70.Poles
