import StringsIX.LineIXIrrational
import StringsIX.LineIXSum
import StringsIX.OpSegCoordinates
import StringsIX.SelectSource
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Horizontal slices on the actual compactified exponential coordinate.
We count neither end nor any points of the vertical axis in a slice.
The total mass argument will therefore also exclude residual masses there. -/
noncomputable section
namespace XXZ.StringsIX.LineMeasures.Cylinder
open MeasureTheory Set Complex
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1700000

local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
abbrev Angle := AddCircle (2*Real.pi)
abbrev Base := {x : ℝ // x ≠ 0}

def imageAt (θ : Angle) (x : ℝ) : OnePoint ℂ :=
  ↑(exp (2*Segment.Plane.spectral (x,θ)))

def slice (θ : Angle) := imageAt θ '' {x | x ≠ 0}
def embed (θ : Angle) (x : Base) := imageAt θ x.val

def heightLog := (Sum.elim (fun z : ℂ => Real.log ‖z‖) (fun _ : Unit => (0:ℝ))) ∘ chart

theorem imageAt_real (θ : Angle) (x : ℝ) :
    heightLog (imageAt θ x) = x := by
  change Real.log ‖exp (2*Segment.Plane.spectral (x,θ))‖ = x
  rw [norm_exp,Real.log_exp]
  simpa using Segment.Plane.spectral_re (x,θ)

theorem imageAt_unique {θ η : Angle} {x y : ℝ}
    (h : imageAt θ x = imageAt η y) : θ = η := by
  have he := OnePoint.coe_injective h
  obtain ⟨j,hj⟩ := exp_eq_exp_iff_exists_int.mp he
  have him := congrArg Complex.im hj
  simp [mul_im] at him
  have hz := congrArg (fun r : ℝ => (r : Angle)) him
  simpa only [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul,
    AddCircle.coe_period,smul_zero,add_zero,Segment.Plane.spectral_im] using hz

theorem image_meas (θ : Angle) : MeasurableEmbedding (imageAt θ) := by
  have hc : Continuous (imageAt θ) := by
    unfold imageAt Segment.Plane.spectral
    apply OnePoint.continuous_coe.comp
    dsimp only
    fun_prop
  exact hc.measurableEmbedding (Function.LeftInverse.injective (imageAt_real θ))

theorem measurable (θ : Angle) : MeasurableSet (slice θ) :=
  (image_meas θ).measurableSet_image' (measurableSet_singleton (0:ℝ)).compl

theorem disjoint : Pairwise (fun x y => Disjoint (slice x) (slice y)) := by
  intro x y h
  apply Set.disjoint_left.mpr
  rintro w ⟨a,_,rfl⟩ ⟨b,_,he⟩
  exact h (imageAt_unique he.symm)

theorem embed_mem (x z : Angle) (r : Base) : embed z r ∈ slice x ↔ x = z := by
  constructor
  · rintro ⟨a,_,ha⟩
    exact imageAt_unique ha
  · rintro rfl
    exact ⟨_,r.property,rfl⟩

def proj (z : OnePoint ℂ) : Base :=
  ⟨if heightLog z = 0 then 1 else heightLog z,by split <;> simp_all⟩

theorem projected (θ : Angle) (x : Base) : proj (embed θ x) = x := by
  apply Subtype.ext
  simp [proj,embed,imageAt_real,x.property]

theorem embed_meas (θ : Angle) : Measurable (embed θ) :=
  (image_meas θ).measurable.comp measurable_subtype_coe

theorem height_meas : Measurable heightLog := by
  have h1 : Measurable (fun z : ℂ => Real.log ‖z‖) := by fun_prop
  have h2 : Measurable (fun _ : Unit => (0:ℝ)) := measurable_const
  exact (h1.sumElim h2).comp measurable_chart

theorem proj_meas : Measurable proj := by
  let f := fun z => if heightLog z = 0 then 1 else heightLog z
  have hf : Measurable f := Measurable.ite
    (measurableSet_eq_fun height_meas (measurable_const (a := (0:ℝ)))) measurable_const height_meas
  exact hf.subtype_mk

theorem cylinder : Chart slice proj := by
  refine ⟨proj_meas,?_⟩
  intro z
  refine ⟨embed z, embed_meas z,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change embed z (proj (embed z ⟨x,hx⟩)) = embed z ⟨x,hx⟩
  rw [projected]

#print axioms imageAt_unique
#print axioms cylinder
#print axioms disjoint
#print axioms embed_mem
end XXZ.StringsIX.LineMeasures.Cylinder
end
