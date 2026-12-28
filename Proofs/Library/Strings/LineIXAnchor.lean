import StringsIX.LineIXGrid
import StringsIX.AbsIXResult

/-! The anchor at π−a follows from the source-free open strip of
the actual weak limit. We do not impose an atom condition at x=0. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000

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

open Selection.Joint.Laplace
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}
local notation "Lst" => Route.last

variable {a g φ : ℝ} {G : Frames false c.t a g} {P : Frames true c.t φ 0}


open LineMeasures.Cylinder

theorem exact_chart (x y : ℝ) :
    imageAt (↑y) x = ↑(exp (x+y*I)) := by
  let v := Segment.Plane.spectral (x,↑y)
  have hi : ((2*v.im : ℝ) : Angle) = ↑y := Segment.Plane.spectral_im (x,↑y)
  have hr : 2*v.re = x := Segment.Plane.spectral_re (x,↑y)
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p:=2*Real.pi) (x:=2*v.im-y)).mp
    (by rw [AddCircle.coe_sub,hi,sub_self])
  rw [zsmul_eq_mul] at hk
  apply congrArg ((↑) : ℂ → OnePoint ℂ)
  apply exp_eq_exp_iff_exists_int.mpr
  refine ⟨k,?_⟩
  change 2*v = _
  apply Complex.ext <;> simp [mul_re,mul_im] <;> linarith

theorem Common.anchor {hs : c.strip} (h : Common hs ν b ρ) :
    (ρ : Measure (OnePoint ℂ)) (slice (↑(Real.pi-c.t))) = 0 := by
  have hf := h.absent false
  rw [finitePart,coordinate_embedding.comap_apply] at hf
  apply measure_mono_null _ hf
  rintro _ ⟨x,hx,rfl⟩
  rw [exact_chart]
  have hπ : 0 < Real.pi / (c.s:ℝ) := div_pos Real.pi_pos (by exact_mod_cast c.hs)
  refine ⟨_,⟨x+Real.pi*I,?_,rfl⟩,?_⟩
  · simp [central, show x ≠ 0 from hx,hπ]
  simp only [offset,Bool.false_eq_true,ite_false,ofReal_sub]
  apply congrArg ((↑) : ℂ → OnePoint ℂ)
  apply congrArg exp
  ring

#print axioms exact_chart
#print axioms Common.anchor
end XXZ.StringsIX.Resonance.Opp.Absolute
end
