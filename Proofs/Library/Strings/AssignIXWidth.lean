import StringsIX.AssignIXBands
import StringsIX.AssignIXLarge
import Mathlib.Analysis.Normed.Group.AddCircle

/-! A common angle radius for an arbitrary finite list of heights,
including shared heights. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set Complex Metric LineMeasures.Cylinder
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ

open XXZ.StringsIX.Resonance.Opp.Absolute

theorem gap {F : Type} [Fintype F] (h : F → Angle) (hi : Function.Injective h)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ i j, i ≠ j → r+r < dist (h i) (h j) := by
  have hh : ∀ᶠ r : ℝ in 𝓝 0, ∀ i j, i ≠ j → r+r < dist (h i) (h j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have hl : 0+0 < dist (h i) (h j) := by simpa using dist_pos.mpr (hi.ne hij)
    exact ((continuousAt_id.add continuousAt_id).eventually
      (gt_mem_nhds hl)).mono (fun _ h _ => h)
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hpos.and
    (((show ∀ᶠ r : ℝ in 𝓝 0, r < δ from gt_mem_nhds hd).and hh).filter_mono nhdsWithin_le_nhds)).exists

variable {F D : Type} {h : F → Angle} {r : ℝ} {U : D → Set ℝ}

def box (U : D → Set ℝ) (h : F → Angle) (r : ℝ) (p : D × F) : Set Sph :=
  band (U p.1) (ball (h p.2) r)

theorem boxes (ho : ∀ d, IsOpen (U d))
    (hd : ∀ i j x, x ∈ U i → x ∈ U j → i = j)
    (hr : ∀ i j, i ≠ j → r+r < dist (h i) (h j)) :
    Boxes (box U h r) := by
  refine ⟨?_, fun c => (band_open (ho c.1) isOpen_ball).measurableSet,
    fun _ => band_zero, fun _ => band_inf⟩
  rintro ⟨d,i⟩ ⟨e,j⟩ y ⟨z,hz,rfl⟩ hj
  obtain ⟨hz₁,hz₂⟩ := hz
  obtain ⟨hw₁,hw₂⟩ := (band_iff _).mp hj
  apply Prod.ext (hd d e z.re hz₁ hw₁)
  by_contra hij
  apply not_lt.mpr (hr i j hij).le
  exact (dist_triangle _ _ _).trans_lt
    (add_lt_add (show dist (h i) (↑z.im : Angle) < r from
      (dist_comm _ _).trans_lt hz₂) hw₂)

#print axioms gap
#print axioms boxes
end XXZ.StringsIX.Assign
end
