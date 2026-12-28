import Join55.Angle

/-! Proposition 5.6. In addition to the equality, check that the
Bochner integral actually exists at each permissible point. -/
noncomputable section
open MeasureTheory Set
open scoped Real
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Plane Ang XXZ.StringsIX.Resonance.Opp.Absolute
open XXZ.StringsIX.Resonance.Opp.Primitive
variable {c : XXZ.StringsIX.Resonance.Model}

theorem terminal_integral {α : ℝ} (hs : c.strip) (ha : c.t = π * α)
    (h0 : 0 < α) (h : α ≤ 1/2) :
    ∃ J, Complete α J ∧ c.s = Src.dimD α J ∧
      ∀ b z : ℝ, ∀ u ∈ band (π / c.s),
        let f := fun y : ℝ => (WE α J b z y : ℂ) * Complex.tanh (((c.s:ℝ)/2 : ℝ) * (u-y))
        Integrable f ∧ returns c b z u = (((c.s:ℝ)/2 : ℝ):ℂ) * ∫ y : ℝ, f y := by
  obtain ⟨J,hJ,he,hret⟩ := terminal_at_angle hs ha h0 h
  refine ⟨J,hJ,he,fun b z u hu => ⟨?_, hret b z u hu⟩⟩
  have hs0 : 0 < (c.s:ℝ) := by exact_mod_cast c.hs
  have hi := Ang.tanh_int (x:=u.re) (Plane.half_lt hs0 hu.2) (Plane.WE_int hJ.isLen b z)
  have eq (y : ℝ) : (((c.s:ℝ)/2 : ℝ):ℂ) * (u-y) =
      (((c.s:ℝ) * (u.re-y)/2 : ℝ) : ℂ) + (((c.s:ℝ) * u.im/2 : ℝ) : ℂ) * Complex.I := by
    rw [← Plane.arg_eq]
    push_cast
    ring
  simpa only [eq] using hi

#print axioms terminal_integral
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
