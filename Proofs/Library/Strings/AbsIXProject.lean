import StringsIX.VertTerminal
import StringsIX.OppIXPrimitiveRate
import StringsIX.OppIXPrimitiveAbsolute

/-! Pulling a cylinder statement back to the strip about π. Only the
fundamental interval (0, 2π] is needed. The two kernels descend to the
cylinder even at the two added endpoints of the source space. -/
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

theorem strip_angle (hs : 0 < s) (hw : w ∈ central s) :
    w.im ∈ Ioc (0:ℝ) (0 + 2*Real.pi) := by
  have hh : Real.pi / (s:ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ s from hs))
  have h := abs_lt.mp (hw.2.trans_le hh)
  constructor <;> linarith

theorem lift_ae {P : Cylinder → Prop} (hs : 0 < s)
    (h : ∀ᵐ x : Cylinder ∂volume, P x) :
    ∀ᵐ w : ℂ ∂volume, w ∈ central s → P (cylindrical w) := by
  have hi : QuasiMeasurePreserving id
      (volume.restrict (univ : Set ℝ)) volume := by
    rw [Measure.restrict_univ]
    exact (MeasurePreserving.id _).quasiMeasurePreserving
  have hc := (AddCircle.measurePreserving_mk (2*Real.pi) 0).quasiMeasurePreserving
  have h' := (hi.prodMap hc).ae h
  rw [Measure.prod_restrict,ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at h'
  filter_upwards [Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h']
    with w hw hm
  exact hw ⟨mem_univ _,strip_angle hs hm⟩

theorem same_real {w v : ℂ} (h : exp w = exp v) : w.re = v.re := by
  have he := congrArg norm h
  rwa [norm_exp,norm_exp,Real.exp_eq_exp] at he

theorem kernel_shift {w v : ℂ} (h : exp w = exp v) (u : ℂ) :
    kernel w u = kernel v u := by
  have he := kernel_periodic h u
  rw [kernel,kernel,source,source,same_real h] at he
  have eq (a : ℂ) : ‖sinh ((a-u)/2)‖ = ‖sinh ((u-a)/2)‖ := by
    rw [← neg_sub u a,neg_div,sinh_neg,norm_neg]
  rw [kernel,kernel,eq w,eq v,sub_left_inj]
  exact sub_left_inj.mp he

theorem potential_shift (ρ : FiniteMeasure (OnePoint ℂ)) {w v : ℂ} (h : exp w = exp v) :
    limitPotential ρ (projectedKernel id) w = limitPotential ρ (projectedKernel id) v := by
  have he (u : Root) : projectedKernel id w u = projectedKernel id v u := by
    rcases u with u|⟨⟩
    · simp only [projectedKernel,id_eq,same_real h,kernel_shift h]
    simp only [projectedKernel,id_eq,same_real h]
  exact integral_congr_ae (Eventually.of_forall fun u => he (chart u))

theorem differential_shift (ρ : FiniteMeasure (OnePoint ℂ)) {w v : ℂ}
    (h : exp w = exp v) (a : ℂ) :
    limitPotential ρ (differential id a) w = limitPotential ρ (differential id a) v := by
  have he (u : Root) : differential id a w u = differential id a v u := by
    rcases u with u|⟨⟩ <;> simp [differential,h]
  exact integral_congr_ae (Eventually.of_forall fun u => he (chart u))

theorem lift_exp (w : ℂ) : exp (2*coord (cylindrical w)) = exp w := by
  obtain ⟨n,hn⟩ := cylinder_lift (w:=w) (cylindrical w) rfl rfl
  rw [hn,show 2*(w/2+n*(Real.pi:ℂ)*I) = w+n*(2*Real.pi*I) by ring,
    exp_add,exp_int_mul_two_pi_mul_I,mul_one]

def V (ρ : FiniteMeasure (OnePoint ℂ)) := limitPotential ρ (projectedKernel id)
def gradV (ρ : FiniteMeasure (OnePoint ℂ)) (t : ℝ) (v w : ℂ) :=
  limitPotential ρ (differential id v) (w-I*t)

theorem lift_derivative (t : ℝ) (ρ : FiniteMeasure (OnePoint ℂ)) (w v : ℂ) :
    Frames.derivative_at t ρ (cylindrical w) v = gradV ρ t v w := by
  apply differential_shift
  rw [exp_add,lift_exp,Frames.displacement,sub_eq_add_neg w,exp_add]
  simp

theorem lifted_weak (t : ℝ) (ρ : FiniteMeasure (OnePoint ℂ)) (v : ℂ) :
    WeakDerivative v (fun w => V ρ (w-I*t)) (gradV ρ t v) := by
  simpa only [V,gradV,sub_eq_add_neg] using! (hyperbolic_weak v ρ (-(I*t))).1

#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.strip_angle
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.lift_ae
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.same_real
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.kernel_shift
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.potential_shift
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.differential_shift
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.lift_exp
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.lift_derivative
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.lifted_weak
end XXZ.StringsIX.Resonance.Opp.Absolute
end
