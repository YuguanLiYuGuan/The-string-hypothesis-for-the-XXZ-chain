import StringsIX.OpSegPlane

/-! At a rational angle begin a period at its highest edge. The
start of the observation segment then lies at some b < s, and
strictness rules out a crossing of the next highest edge. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open Real Filter Finset MeasureTheory MeasureTheory.Measure
set_option maxHeartbeats 1200000
local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

theorem period_enclosure {F : ℤ → ℝ} {s D : ℕ} (hs : 0 < s)
    (he : ∀ i j : ℤ, F i = F j ↔ (s:ℤ) ∣ i-j)
    (ht : Strict (fun k : ℕ => F k) 0 D) :
    ∃ b < s, b+D ≤ s ∧ Strict (shifted F b) 0 s ∧
      Set.InjOn (shifted F b) (Set.Ioo 0 s) := by
  obtain ⟨b,hb,hmax⟩ := exists_max_image (range s) (fun k : ℕ => F (-k:ℤ))
    ⟨0,mem_range.mpr hs⟩
  rw [mem_range] at hb
  have hi {k l : ℕ} (hk : k < s) (hl : l < s)
      (h : shifted F b k = shifted F b l) : k = l := by
    have hdiv := (he _ _).mp h
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
    omega
  have hr : shifted F b s = shifted F b 0 := by
    apply (he _ _).mpr
    rw [show (s:ℤ)-b-((0:ℕ)-b:ℤ) = (s:ℤ) by omega]
  have hm (k : ℕ) (hk : k < s) : shifted F b k ≤ shifted F b 0 := by
    change F ((k:ℤ)-b) ≤ F ((0:ℕ)-b:ℤ)
    rw [Nat.cast_zero,zero_sub]
    by_cases h : k ≤ b
    · rw [show (k:ℤ)-b = -((b-k:ℕ):ℤ) by omega]
      exact hmax _ (mem_range.mpr (by omega))
    have h' : F ((k:ℤ)-b) = F (-((s+b-k:ℕ):ℤ)) := by
      apply (he _ _).mpr
      rw [show (k:ℤ)-b - -((s+b-k:ℕ):ℤ) = (s:ℤ) by omega]
    rw [h']
    exact hmax _ (mem_range.mpr (by omega))
  refine ⟨b,hb,?_,⟨hs,?_⟩,fun k hk l hl h => hi hk.2 hl.2 h⟩
  · by_contra! h
    have hlt := (ht.2 (s-b) (by omega) (by omega)).1
    have hle := (hm b hb).trans hr.ge
    unfold shifted at hle
    rw [sub_self,← Int.natCast_sub hb.le] at hle
    exact hlt.not_ge hle
  intro k hk hk'
  have hlt := (hm k hk').lt_of_ne fun h => hk.ne' (hi hk' hs h)
  exact ⟨hlt,hr.symm ▸ hlt⟩

theorem rational_order (r : ℚ) :
    addOrderOf ((2*((r:ℝ)*π):ℝ) : AddCircle (2*π)) = r.den := by
  rw [show 2*((r:ℝ)*π) = r*(2*π) by ring]
  exact AddCircle.addOrderOf_coe_rat

variable (μ : Measure ℝ) (ν : Measure (AddCircle (2*π))) [NullSingletonClass μ]
  [ν.IsAddHaarMeasure]

theorem periodic_heights (a : ℝ) :
    ∀ᵐ z ∂μ.prod ν, ∀ i j : ℤ, H a z i = H a z j ↔
      (addOrderOf ((2*a:ℝ) : AddCircle (2*π)) : ℤ) ∣ i-j := by
  have hn : ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  have hu := (quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae
    (ae_no_reflection ν ((2*a:ℝ) : AddCircle (2*π)))
  filter_upwards [hn,hu] with z hz hu i j
  rw [addOrderOf_dvd_sub_iff_zsmul_eq_zsmul]
  constructor
  · intro hij
    let g (k : ℤ) := ‖z.2+k • ((2*a:ℝ) : AddCircle (2*π))‖
    have hm {k l : ℤ} (h : g k < g l) : H a z k < H a z l := edgeHeight_mono hz h
    have h : g i = g j := le_antisymm
      (le_of_not_gt fun h => (hm h).ne hij.symm) (le_of_not_gt fun h => (hm h).ne hij)
    exact add_left_cancel ((norm_eq_on_circle h).resolve_right (hu i j))
  intro hij
  rw [H,H,hij]

#print axioms XXZ.StringsIX.Segment.Plane.period_enclosure
#print axioms XXZ.StringsIX.Segment.Plane.rational_order
#print axioms XXZ.StringsIX.Segment.Plane.periodic_heights
end XXZ.StringsIX.Segment.Plane
end
