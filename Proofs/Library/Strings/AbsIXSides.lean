import StringsIX.AbsIXWeak
import StringsIX.OppIXPrimitiveAbsolute

/-! The two open connected components of the central strip. The real
constants are independent of the rapidity and may differ on the two
sides of Re w = 0. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000


open MeasureTheory
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open XXZ.StringsIX.Resonance.Opp.Primitive

def axis (b : Bool) : Set ℝ := if b then Ioi 0 else Iio 0

def sidesAt (s : ℕ) (b : Bool) : Set ℂ :=
  axis b ×ℂ Ioo (Real.pi - Real.pi/s) (Real.pi + Real.pi/s)

theorem open_axis (b : Bool) : IsOpen (axis b) := by
  cases b
  · exact isOpen_Iio
  exact isOpen_Ioi

theorem strict_axis (b : Bool) : Convex ℝ (axis b) := by
  cases b
  · exact convex_Iio _
  exact convex_Ioi _

theorem open_side (s : ℕ) (b : Bool) : IsOpen (sidesAt s b) :=
  (open_axis b).reProdIm isOpen_Ioo

theorem connected_side (s : ℕ) (b : Bool) : IsPreconnected (sidesAt s b) := by
  have hx := (strict_axis b).linear_preimage reCLM.toLinearMap
  have hy := (convex_Ioo (𝕜 := ℝ) (Real.pi - Real.pi/s)
    (Real.pi + Real.pi/s)).linear_preimage imCLM.toLinearMap
  exact (hx.inter hy).isPreconnected

theorem open_central (s : ℕ) : IsOpen (central s) :=
  (isOpen_ne_fun continuous_re continuous_const).inter
    (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)

theorem central_side {s : ℕ} {b : Bool} : sidesAt s b ⊆ central s := by
  intro w hw
  obtain ⟨hx,hy₁,hy₂⟩ := (show w.re ∈ axis b ∧
    Real.pi-Real.pi/s < w.im ∧ w.im < Real.pi+Real.pi/s from hw)
  refine ⟨?_,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  cases b
  · exact (show w.re < 0 from hx).ne
  exact (show 0 < w.re from hx).ne'

theorem choose_side {s : ℕ} {w : ℂ} (hw : w ∈ central s) :
    w ∈ sidesAt s (decide (0 < w.re)) := by
  have h := abs_lt.mp hw.2
  rw [sidesAt,mem_reProdIm,mem_Ioo]
  refine ⟨?_,by linarith,by linarith⟩
  by_cases hx : 0 < w.re
  · simp [axis,hx]
  have hn := lt_of_le_of_ne (not_lt.mp hx) hw.1
  simp [axis,hx,hn]

theorem two_constants {A B g h : ℂ → ℝ} {s : ℕ}
    (hb : ContinuousOn B (central s))
    (ha : WeakDerivative 1 A g) (hi : WeakDerivative I A h)
    (hd : ∀ w ∈ central s, Direction B (Odd.grad B w) w)
    (he : ∀ᵐ w ∂volume, w ∈ central s →
      g w = (Odd.grad B w).re ∧ h w = -(Odd.grad B w).im) :
    ∃ C : Bool → ℝ, ∀ᵐ w ∂volume, w ∈ central s →
      A w = B w + C (decide (0 < w.re)) := by
  have hu (b : Bool) : ∃ c : ℝ, ∀ᵐ w ∂volume, w ∈ sidesAt s b → A w = B w + c :=
    compare_on (D := Odd.grad B) (open_side s b) (connected_side s b)
      (hb.mono central_side) (fun _ hw => hd _ (central_side hw)) ha hi
      (he.mono fun _ h hw => h (central_side hw))
  choose C hC using hu
  refine ⟨C,?_⟩
  filter_upwards [ae_all_iff.mpr hC] with w hw ha
  exact hw _ (choose_side ha)

#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.open_axis
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.strict_axis
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.open_side
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.connected_side
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.open_central
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.central_side
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.choose_side
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.two_constants
end XXZ.StringsIX.Resonance.Opp.Absolute
end
