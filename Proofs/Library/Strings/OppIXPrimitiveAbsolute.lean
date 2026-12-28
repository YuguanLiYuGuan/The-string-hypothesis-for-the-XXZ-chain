import StringsIX.OppIXPrimitiveClosest
import StringsIX.OppIXPrimitiveConstant

/-! Equality of the potentials up to a common constant on each half
of the central strip. The hypotheses are (odd), the directional
derivative of the limiting potential, and the difference identity.
No derivative of the second translate is required. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Spin.MetricForm Spin.MetricForm.Line
open Reorder Reorder.Fusion Reorder.Fusion.Selection WithLp Q.Generic
open Resonance.Model Resonance.Opp.General

variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)} {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {c : Model} {b z ν : ℝ}


open XXZ.StringsIX.SplitIX Product.ScalarQuotient


def central (s : ℕ) := {w : ℂ | w.re ≠ 0 ∧ |w.im-Real.pi| < Real.pi/(s:ℝ)}

theorem to_central {w : ℂ} {s : ℕ} :
    shift Real.pi w ∈ central s ↔ w ∈ band (Real.pi/s) := by
  simp [shift,central,band]

theorem from_central {w : ℂ} {s : ℕ} (hw : w ∈ central s) :
    coordinate w ∈ band (Real.pi/s) := by
  rw [← to_central]
  simpa [shift,coordinate] using hw

theorem central_difference {A B : ℂ → ℝ} {s : ℕ}
    (h : ∀ w ∈ central s, ∃ d : ℂ, Direction A d w ∧ Direction B d w) :
    ∃ C : Bool → ℝ, ∀ w ∈ central s, A w = B w + C (decide (0 < w.re)) := by
  have he : ∀ v ∈ band (Real.pi/s), ∃ d : ℂ,
      Direction (A ∘ shift Real.pi) d v ∧ Direction (B ∘ shift Real.pi) d v := by
    intro v hv
    obtain ⟨d,ha,hb⟩ := h _ (to_central.mpr hv)
    exact ⟨d,ha.translate (a := (Real.pi:ℂ)*I),hb.translate (a := (Real.pi:ℂ)*I)⟩
  obtain ⟨C,hC⟩ := band_difference he
  refine ⟨C,?_⟩
  intro w hw
  simpa [shift,coordinate] using hC _ (from_central hw)

def atEdge (hs : c.strip) (b z : ℝ) (w : ℂ) (hw : w ∈ central c.s) :=
  target b z (c.onStrip w hw.1) ⟨hs.1,hw.2⟩

def OddIdentity (c : Model) (b z : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ (w : ℂ) (hw : w ∈ central c.s),
    let d := c.onStrip w hw.1
    d.mu false b z (Real.cos c.t) - d.mu true b z (Real.cos c.t) =
      Odd.value ((c.s:ℝ)/2) W (w-Real.pi*I)

theorem absolute (hs : c.strip) (hd : Data (Real.pi/c.s) (field hs b z))
    {W : ℝ → ℝ} (hw : MeasureTheory.Integrable W) (ho : OddIdentity c b z W)
    {A : ℂ → ℝ}
    (ha : ∀ (w : ℂ) (h : w ∈ central c.s),
      Direction (fun v => A (v-I*c.t)) (atEdge hs b z w h) w)
    (he : ∀ w ∈ central c.s, A (w-I*c.t) - A (w+I*c.t) = correction hs b z w) :
    ∃ C : Bool → ℝ, ∀ w ∈ central c.s,
      A (w-I*c.t) = minusPotential hs b z W w + C (decide (0 < w.re)) ∧
      A (w+I*c.t) = plusPotential hs b z W w + C (decide (0 < w.re)) := by
  have h : ∀ w ∈ central c.s, ∃ d : ℂ, Direction (fun v => A (v-I*c.t)) d w ∧
      Direction (minusPotential hs b z W) d w := by
    intro w hv
    refine ⟨_,ha w hv,?_⟩
    have h' : (c.onStrip w hv.1).strip := ⟨hs.1,hv.2⟩
    exact minus_direction (b := b) (z := z) h' hd hw (ho w hv)
  obtain ⟨C,hC⟩ := central_difference h
  refine ⟨C,?_⟩
  intro w hv
  have h₁ : A (w-I*c.t) = minusPotential hs b z W w + C (decide (0 < w.re)) := hC w hv
  exact ⟨h₁,by linarith only [he w hv,h₁,potentials_sub hs b z W w]⟩

theorem odd_identity_zero (c : Model) (b : ℝ) : OddIdentity c b 0 (fun _ => 0) := by
  intro w hw
  simpa only [Odd.zero,onStrip] using odd_zero (c.onStrip w hw.1) b (fun _ => 0) (fun _ => 0)

theorem absolute_zero (hs : c.strip) (hd : Data (Real.pi/c.s) (field hs b 0))
    {A : ℂ → ℝ}
    (ha : ∀ (w : ℂ) (h : w ∈ central c.s),
      Direction (fun v => A (v-I*c.t)) (atEdge hs b 0 w h) w)
    (he : ∀ w ∈ central c.s, A (w-I*c.t) - A (w+I*c.t) = correction hs b 0 w) :
    ∃ C : Bool → ℝ, ∀ w ∈ central c.s,
      A (w-I*c.t) = (physicalHeight w + correction hs b 0 w)/2 + C (decide (0 < w.re)) ∧
      A (w+I*c.t) = (physicalHeight w - correction hs b 0 w)/2 + C (decide (0 < w.re)) := by
  simpa [minusPotential,plusPotential,Odd.potential] using
    absolute hs hd (show MeasureTheory.Integrable (fun _ : ℝ => (0:ℝ)) by simp) (odd_identity_zero c b) ha he

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.to_central
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.from_central
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.central_difference
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.absolute
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.odd_identity_zero
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.absolute_zero
end XXZ.StringsIX.Resonance.Opp.Primitive
end
