import StringsIX.LineIXTail

/-! On an irrational orbit there is at most one missing edge.
Compare line masses on orbits meeting the proposed measure. -/
noncomputable section
namespace XXZ.StringsIX.LineMeasures
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 650000

variable {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {L : G → Set X} {a q : G}


theorem irrational {p b : ℝ} [Fact (0 < p)] (ha : Irrational (b/p))
    {L : AddCircle p → Set X} {H : Type*} [MeasurableSpace H] {π : X → H} (hc' : Chart L π)
    {J : Set (AddCircle p)} (hc : J.Countable)
    (hL : ∀ z, MeasurableSet (L z))
    (hd : Pairwise (fun x y => Disjoint (L x) (L y)))
    (hf : ν.restrict (⋃ z ∈ J, L z) = ν) (hm : ν univ = μ univ)
    (q : AddCircle p)
    (he : ∀ z ∈ J, ∀ j : ℤ, let u := z + j • (b : AddCircle p)
      u ≠ q → ∀ s, MeasurableSet s →
      μ.real ((π ⁻¹' s) ∩ L u) - μ.real ((π ⁻¹' s) ∩ L (u+(b : AddCircle p))) =
      ν.real ((π ⁻¹' s) ∩ L u) - ν.real ((π ⁻¹' s) ∩ L (u+(b : AddCircle p)))) :
    μ = ν := by
  have ho := AddCircle.denseRange_zsmul_iff.mp (AddCircle.denseRange_zsmul_coe_iff.mpr ha)
  have hi : Function.Injective (fun j : ℤ => j • (b : AddCircle p)) := by
    intro i j hij
    have hdv := addOrderOf_dvd_sub_iff_zsmul_eq_zsmul.mpr hij
    rw [ho,Nat.cast_zero,zero_dvd_iff,sub_eq_zero] at hdv
    exact hdv
  refine fill hc (fun z hz => infinite_tail (q:=q) hc' hi hL hd ?_) hf hm
  intro j hu s hs
  have hv := he z hz j hu s hs
  unfold delta
  linarith

def lines {H : Type*} (h : X → H) (good : Set X) (θ : H) : Set X := good ∩ h ⁻¹' {θ}

theorem disjoint_lines {H : Type*} (h : X → H) (good : Set X) :
    Pairwise (fun x y => Disjoint (lines h good x) (lines h good y)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun x hi hj =>
    hij ((show h x = i from hi.2).symm.trans hj.2)

theorem line_measurable {H : Type*} [MeasurableSpace H] [MeasurableSingletonClass H]
    {h : X → H} {good : Set X} (hh : Measurable h) (hg : MeasurableSet good) (θ : H) :
    MeasurableSet (lines h good θ) := hg.inter (hh (measurableSet_singleton θ))

#print axioms irrational
#print axioms disjoint_lines
#print axioms line_measurable
end XXZ.StringsIX.LineMeasures
end
