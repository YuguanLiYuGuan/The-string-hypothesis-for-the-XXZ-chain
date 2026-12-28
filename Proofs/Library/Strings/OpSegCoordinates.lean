import StringsIX.OpSegPlane
import AnnalsGibbs.FuseVIIEdges
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! A measurable representative of the spectral parameter. The
initial edge of an enclosing segment can precede the observation
point. Real parts are unchanged and the imaginary coordinates are
compared modulo π before evaluating the Baxter polynomials. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs.Inversion.Reorder.Fusion Complex
set_option maxHeartbeats 1200000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

def spectral (z : Point) : ℂ :=
  ((z.1:ℂ) + (((AddCircle.measurableEquivIoc (2*Real.pi) (-Real.pi) z.2).1 : ℝ) : ℂ)*I)/2

def initial (a : ℝ) (z : Point) (b : ℕ) := spectral z - b*(I*a)

theorem spectral_measurable : Measurable spectral := by
  have hm := (AddCircle.measurableEquivIoc (2*Real.pi) (-Real.pi)).measurable
  have hs : Measurable fun z : Point => z.2 := measurable_snd
  have h := measurable_subtype_coe.comp (hm.comp hs)
  exact (measurable_fst.complex_ofReal.add
    (h.complex_ofReal.mul measurable_const)).div measurable_const

theorem spectral_re (z : Point) : 2*(spectral z).re = z.1 := by
  simp [spectral]
  ring

theorem spectral_im (z : Point) :
    ((2*(spectral z).im : ℝ) : AddCircle (2*Real.pi)) = z.2 := by
  simp [spectral,mul_div_cancel₀]
  exact AddCircle.coe_equivIoc (a:= -Real.pi) (y:=z.2)

theorem initial_re (a : ℝ) (z : Point) (b : ℕ) :
    2*(initial a z b).re = z.1 := by
  simpa [initial,mul_re] using spectral_re z

theorem u_initial (e : Ends) (z : Point) (b k : ℕ) :
    e.u (initial e.α z b) k = spectral z + ((k:ℂ)-b)*(I*e.α) := by
  rw [Ends.u,Ends.η,initial]
  ring

theorem initial_height (e : Ends) (z : Point) (b k : ℕ) :
    Real.log ‖sinh (e.u (initial e.α z b) k)‖ = shifted (H e.α z) b k := by
  rw [← edgeHeight_sinh,e.u_re,initial_re,u_initial,shifted,H]
  congr 1
  rw [show 2*(spectral z + ((k:ℂ)-b)*(I*e.α)).im =
      2*(spectral z).im + ((k:ℤ)-b) • (2*e.α) by simp [mul_im,zsmul_eq_mul]; ring,
    AddCircle.coe_add,spectral_im,AddCircle.coe_zsmul]

theorem translated_point (e : Ends) (z : Point) (b r : ℕ) :
    ∃ k : ℤ, e.u (initial e.α z b) (b+r) =
      spectral (rotate e.α r z) + k*(Real.pi:ℂ)*I := by
  let v := e.u (initial e.α z b) (b+r)
  let w := spectral (rotate e.α r z)
  have hr : 2*v.re = 2*w.re := by
    unfold v w
    rw [e.u_re,initial_re,spectral_re]
    rfl
  have hi : ((2*v.im : ℝ) : AddCircle (2*Real.pi)) =
      ((2*w.im : ℝ) : AddCircle (2*Real.pi)) := by
    unfold v w
    rw [spectral_im,u_initial,show 2*(spectral z + (((b+r:ℕ):ℂ)-b)*(I*e.α)).im =
        2*(spectral z).im + r • (2*e.α) by simp [mul_im,nsmul_eq_mul]; ring,
      AddCircle.coe_add,spectral_im,AddCircle.coe_nsmul]
    rfl
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p:=2*Real.pi) (x:=2*v.im-2*w.im)).mp
    (by rw [AddCircle.coe_sub,hi,sub_self])
  rw [zsmul_eq_mul] at hk
  refine ⟨k,?_⟩
  change v = w + k*(Real.pi:ℂ)*I
  apply Complex.ext <;> simp [mul_im,mul_re] <;> linarith

#print axioms XXZ.StringsIX.Segment.Plane.spectral_measurable
#print axioms XXZ.StringsIX.Segment.Plane.initial_height
#print axioms XXZ.StringsIX.Segment.Plane.translated_point
end XXZ.StringsIX.Segment.Plane
end
