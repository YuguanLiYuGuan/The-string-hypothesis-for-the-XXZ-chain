import StringsIX.AssignIXCounts
import StringsIX.LineIXChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Open rectangles on the punctured Riemann sphere viewed in the
logarithmic cylinder. In particular, no cut is made at angle π. -/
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

def band (J : Set ℝ) (U : Set Angle) : Set Sph :=
  cyl '' {z | z.re ∈ J ∧ (↑z.im : Angle) ∈ U}

variable {J : Set ℝ} {U : Set Angle}

theorem band_open (hi : IsOpen J) (hu : IsOpen U) : IsOpen (band J U) := by
  unfold band cyl
  rw [← Set.image_image]
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ ?_)
  exact (hi.preimage continuous_re).inter
    (hu.preimage ((AddCircle.continuous_mk' _).comp continuous_im))

theorem band_zero : (↑(0:ℂ) : Sph) ∉ band J U := by
  rintro ⟨z,_,hz⟩
  exact exp_ne_zero _ (OnePoint.coe_injective hz)

theorem band_inf : OnePoint.infty ∉ band J U := by
  rintro ⟨z,_,hz⟩
  exact OnePoint.coe_ne_infty _ hz

theorem band_iff (z : ℂ) :
    cyl z ∈ band J U ↔ z.re ∈ J ∧ (↑z.im : Angle) ∈ U := by
  refine ⟨?_,fun h => ⟨z,h,rfl⟩⟩
  rintro ⟨w,hw,hwz⟩
  have he : exp w = exp z := OnePoint.coe_injective hwz
  obtain ⟨j,hj⟩ := exp_eq_exp_iff_exists_int.mp he
  have hr : w.re = z.re := Real.exp_injective (by simpa [norm_exp] using congrArg norm he)
  have hi := congrArg Complex.im hj
  simp [mul_im] at hi
  have hz := congrArg (fun r : ℝ => (r : Angle)) hi
  simp only [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul,
    AddCircle.coe_period,smul_zero,add_zero] at hz
  change w.re ∈ J ∧ (↑w.im : Angle) ∈ U at hw
  rwa [hr,hz] at hw

theorem embed_band (z : Angle) (x : Base) :
    embed z x ∈ band J U ↔ x.val ∈ J ∧ z ∈ U := by
  rw [show embed z x = cyl (2*Segment.Plane.spectral (x.val,z)) by rfl, band_iff]
  simp [mul_re,mul_im,Segment.Plane.spectral_re,Segment.Plane.spectral_im]

#print axioms band_open
#print axioms band_zero
#print axioms band_inf
#print axioms band_iff
#print axioms embed_band
end XXZ.StringsIX.Assign
end
