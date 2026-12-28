import StringsIX.AbsIXSmooth
import StringsIX.AbsIXProject
import StringsIX.OppIXPrimitiveAny

/-! The terminal node equations specify the two weak derivatives of the
shifted limiting potential. The additive constant is determined separately
in each component. The actual potential need not be continuous. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

variable {W : ℝ → ℝ}

theorem observed_target (hs : c.strip) (b z : ℝ) (hw : w ∈ central c.s) :
    target b z (observation c.p c.s c.t c.hs c.hp c.hn w hw.1) ⟨hs.1,hw.2⟩ =
      atEdge hs b z w hw := by rfl

def Node (hs : c.strip) (b z : ℝ) (ρ : FiniteMeasure (OnePoint ℂ)) :=
  Frames.Terminal c.t c.p c.s c.hs c.hp hs.1 c.hn b z ρ

theorem terminal_derivatives {hs : c.strip} (h : Node hs b z ρ) :
    ∀ᵐ w : ℂ ∂volume, ∀ hw : w ∈ central c.s,
      gradV ρ c.t 1 w = (atEdge hs b z w hw).re ∧
      gradV ρ c.t I w = -(atEdge hs b z w hw).im := by
  unfold Node Frames.Terminal at h
  filter_upwards [lift_ae c.hs h] with w hw hm
  have he := hw hm w hm.1 hm.2 rfl rfl
  dsimp only at he
  rw [lift_derivative,lift_derivative,observed_target hs b z hm] at he
  exact he

theorem target_grad (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t))
    (hW : Integrable W) (ho : OddAE c b z W) :
    ∀ᵐ w : ℂ ∂volume, ∀ hw : w ∈ central c.s,
      Odd.grad (minusPotential hs b z W) w = atEdge hs b z w hw := by
  filter_upwards [ho] with w ho hw
  have h : (c.onStrip w hw.1).strip := ⟨hs.1,hw.2⟩
  exact (minus_direction (b:=b) (z:=z) h (model_data hs hu) hW (ho hw)).gradient

theorem minus_ae {hs : c.strip} (h : Node hs b z ρ)
    (hu : uniformBulk b z (Real.cos c.t)) (hW : Integrable W) (ho : OddAE c b z W) :
    ∃ C : Bool → ℝ, ∀ᵐ w : ℂ ∂volume, w ∈ central c.s →
      V ρ (w-I*c.t) = minusPotential hs b z W w + C (decide (0 < w.re)) := by
  obtain ⟨hb,hd⟩ := smooth_compare hs (model_data hs hu) hW
  apply two_constants hb (lifted_weak c.t ρ 1) (lifted_weak c.t ρ I) hd
  filter_upwards [terminal_derivatives h,target_grad hs hu hW ho] with w hh hg hw
  rw [hg hw]
  exact hh hw


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.observed_target
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.terminal_derivatives
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.target_grad
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.minus_ae
end XXZ.StringsIX.Resonance.Opp.Absolute
end
