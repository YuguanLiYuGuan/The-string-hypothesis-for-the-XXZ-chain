import StringsIX.OppIXPrimitiveTerminal
import StringsIX.OppIXVarLimitFieldShift
import StringsIX.NodeGibbs

/-! The terminal integral in the closest-edge variable w. The original
strip coordinate has imaginary part Im w − π. No new parameter is
introduced when the parity of the numerator changes. -/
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


def coordinate (w : ℂ) := w + -((Real.pi:ℂ)*I)

def field (hs : c.strip) (b z : ℝ) : ℂ → ℂ :=
  centred (c.s-2) (interior_of_strip (terminal_sign c.two_le hs.1 c.hp)) (Gauge.pick c.p) b z

def correction (hs : c.strip) (b z : ℝ) (w : ℂ) :=
  integrated (c.s-2) c.t (Gauge.pick c.p) (field hs b z) (coordinate w)

def physicalHeight (w : ℂ) := Real.log ‖sinh (w/2)‖

def potential (hs : c.strip) (b z : ℝ) (w : ℂ) :=
  physicalHeight w + correction hs b z w

theorem model_period (c : Model) : ((c.s-2+2:ℕ):ℝ)*c.t = c.p*Real.pi := by
  rw [Nat.sub_add_cancel c.two_le,c.hp]

theorem coordinate_inside (hs : c.strip) : coordinate c.w ∈ band (Real.pi/c.s) := by
  simpa [band,coordinate,sub_eq_add_neg] using And.intro c.hw hs.2

theorem model_start (c : Model) :
    Twisted.start (c.s-2) c.t (shift (Line.phase (Gauge.pick c.p)) (coordinate c.w)) =
      c.stripArg := by
  rw [start_eq (c.s-2) (Gauge.pick c.p) c.t]
  simp [stripArg,coordinate,shift,sub_eq_add_neg,add_assoc]

theorem field_eq (hs : c.strip) (b z : ℝ) :
    field hs b z (coordinate c.w) = hs.meanOpp b z := by
  have hi := hs.interior
  obtain ⟨r,hr⟩ := c.shift_arg
  let hi' := interior_of_strip (terminal_sign c.two_le hs.1 c.hp)
  change centre hi' (Twisted.start (c.s-2) c.t
      (shift (Line.phase (Gauge.pick c.p)) (coordinate c.w))) b (Real.cos c.t) z =
    centre hi (c.w / 2) b (Real.cos c.t) z
  rw [model_start,hr]
  have hm : c.s-1 = c.s-2+1 := by have := c.two_le; omega
  generalize c.s-1 = D at hm hi ⊢
  subst D
  have hg := scalar_ne_point (c.s-2+1) (Gauge.pick c.p) c.t (c.w.im-Real.pi) c.hw
  exact (congrFun (centre_period hi hg r b (Real.cos c.t)) z).symm

theorem correction_eq (hs : c.strip) (b z : ℝ) (w : ℂ) :
    correction hs b z w = profile (field hs b z) (coordinate w) := by
  rw [correction,terminal_integrated (model_period c)]

theorem height_eq (c : Model) :
    edge (c.s-2) c.t (Gauge.pick c.p) 0 (coordinate c.w) = physicalHeight c.w := by
  obtain ⟨r,hr⟩ := c.shift_arg
  rw [edge,height,site,Ends.u_zero,model_start,physicalHeight,hr,Ends.sinh_period]
  simp

theorem height_direction (c : Model) : Direction physicalHeight c.jSite c.w := by
  have hd : DifferentiableAt ℂ c.bare 0 := by unfold Resonance.Model.bare; fun_prop
  have hn : c.bare 0 ≠ 0 := by rw [Resonance.Model.bare,add_zero]; exact c.bulk_ne
  apply Direction.origin
  exact log_direction hd hn

theorem correction_direction (hs : c.strip)
    (hd : Data (Real.pi/c.s) (field hs b z)) :
    Direction (correction hs b z) (-hs.meanOpp b z) c.w := by
  rw [← field_eq hs]
  have h := hd.profile (coordinate_inside hs)
  have h' := Direction.translate (u := profile (field hs b z)) (z := c.w)
    (a := -((Real.pi:ℂ)*I)) h
  exact h'.congr (Eventually.of_forall fun w => (correction_eq hs b z w).symm)

theorem potential_direction (hs : c.strip)
    (hd : Data (Real.pi/c.s) (field hs b z)) :
    Direction (potential hs b z) (c.jSite - hs.meanOpp b z) c.w := by
  rw [sub_eq_add_neg]
  exact (height_direction c).add (correction_direction hs hd)

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.model_period
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.coordinate_inside
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.model_start
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.field_eq
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.correction_eq
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.height_eq
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.height_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.correction_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.potential_direction
end XXZ.StringsIX.Resonance.Opp.Primitive
end
