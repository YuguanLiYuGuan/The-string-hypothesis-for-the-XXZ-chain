import StringsIX.OppIXPrimitiveModel
import StringsIX.OppScheduleMeasured
import StringsIX.NodeIXTogether

/-! Identification with the actual rate on the spectral cylinder.
The horizontal coordinate has no factor 2 after the shift by iφ.
The argument of the site operator still has the factor 1/2. -/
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

open XXZ.StringsIX.SplitIX InnerProductSpace
open scoped ComplexConjugate


open Segment.Plane
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

variable {T : Type} {M : ℕ} {phaseBit : Bool} {t δ : ℝ} {w : ℂ} {p : Segment.Plane.Point}

theorem height_start (M : ℕ) (phaseBit : Bool) (t : ℝ) (w : ℂ) :
    Twisted.height M phaseBit t (Twisted.start M t (shift (Line.phase phaseBit) w)) =
      w.im := by
  simp [Twisted.height,Twisted.start,shift,anisotropy]
  ring

theorem vertical_start (M : ℕ) (phaseBit : Bool) (t : ℝ) (w : ℂ) (y : ℝ) :
    Origin.vertical (Origin.center (Twisted.start M t (shift (Line.phase phaseBit) w)) w.im) y =
      Twisted.start M t (shift (Line.phase phaseBit) (w.re + y*I)) := by
  unfold Origin.vertical Origin.center Twisted.start shift
  linear_combination (re_add_im w) * (-1/2)

theorem edge_lift {n : ℤ}
    (h : Segment.Plane.spectral p = Twisted.start M t (shift (Line.phase phaseBit) w) +
      (n:ℂ)*(Real.pi:ℂ)*I) (j : ℕ) :
    edge M t phaseBit j w = H t p j :=
  Origin.edge_shift (Twisted.grid t) h j

theorem rate_cut (X : Cut t p M) (d : Schedule T) (f : T → ℝ) (r : T) :
    physicalRate t d f (M+2) r p =
      (H t p (M+2) - H t p 0)/2 + X.primitive (d.coupling r) (f r) X.w := by
  rw [← Cut.raw_value X]
  have h : Nonempty (Cut t p M) := ⟨X⟩
  simp only [physicalRate,Nat.add_sub_cancel,dite_eq_left h,Cut.raw]
  rfl

theorem rate_lift (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hw : w ∈ band δ) {n : ℤ}
    (h : Segment.Plane.spectral p = Twisted.start M t (shift (Line.phase phaseBit) w) +
      (n:ℂ)*(Real.pi:ℂ)*I) (d : Schedule T) (f : T → ℝ) (r : T) :
    physicalRate t d f (M+2) r p =
      integrated M t phaseBit (centred M (interior_of_strip hp) phaseBit (d.coupling r) (f r)) w := by
  let X : Cut t p M := ⟨_,n,phaseBit,δ,h,(Twisted.in_strip M t).mpr (inside.mpr hw),hp,hd⟩
  have e : X.primitive (d.coupling r) (f r) X.w =
      profile (centred M (interior_of_strip hp) phaseBit (d.coupling r) (f r)) w := by
    dsimp only [Cut.primitive,X,profile]
    rw [height_start]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [vertical_start,centred,Function.comp_apply,dLimit]
  rw [rate_cut X,e,integrated,edge_lift h (M+2),edge_lift h 0,Nat.cast_zero,Nat.cast_add,
    Nat.cast_ofNat]

theorem terminal_lift {c : Model} (hx : c.w.re = p.1)
    (hy : (c.w.im : AddCircle (2*Real.pi)) = p.2) :
    ∃ n : ℤ, Segment.Plane.spectral p =
      Twisted.start (c.s-2) c.t (shift (Line.phase (Gauge.pick c.p)) (coordinate c.w)) +
        (n:ℂ)*(Real.pi:ℂ)*I := by
  obtain ⟨n,hn⟩ := cylinder_lift p hx hy
  obtain ⟨k,hk⟩ := c.shift_arg
  refine ⟨k+n,?_⟩
  rw [hn,hk,model_start]
  push_cast
  ring

theorem terminal_rate {c : Model} (hs : c.strip) (hx : c.w.re = p.1)
    (hy : (c.w.im : AddCircle (2*Real.pi)) = p.2)
    (d : Schedule T) (f : T → ℝ) (r : T) :
    physicalRate c.t d f c.s r p = correction hs (d.coupling r) (f r) c.w := by
  obtain ⟨n,hn⟩ := terminal_lift (c := c) hx hy
  have hh := rate_lift (terminal_sign c.two_le hs.1 c.hp)
    (terminal_distance c.two_le hs.1 c.hp) (coordinate_inside hs) hn d f r
  rw [Nat.sub_add_cancel c.two_le] at hh
  exact hh

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.height_start
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.vertical_start
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.edge_lift
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_cut
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_lift
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.terminal_lift
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.terminal_rate
end XXZ.StringsIX.Resonance.Opp.Primitive
end
