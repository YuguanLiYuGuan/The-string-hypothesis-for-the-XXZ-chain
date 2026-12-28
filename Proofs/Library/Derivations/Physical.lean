import AFOResponse
import Bridge.Uncond

/-! Pass to the pressure of the chain using equality of functions only. -/
noncomputable section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Classical Real Topology ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Direct

variable {α : ℝ} {J j : ℕ}

theorem field_actual (h : Complete α J) (b z : ℝ) :
    HasDerivAt (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y)
      (((row α J).u + (row α J).v) / 2 *
        ∫ x, (tot α b z J).fn x * (thp α z J (lE α b z J x) + thm α z J (lE α b z J x) - 1)) z :=
  (field_formula h b z).congr_of_eventuallyEq
    (Eventually.of_forall (Bridge.pressure_easyPlane h.pos h.le_half b))

theorem energy_actual (h : Complete α J) (b z : ℝ) :
    HasDerivAt (fun y => Gibbs.Bond.pressure y (Real.cos (π * α)) z) (-enE J α b z) b :=
  (energy h b z).congr_of_eventuallyEq
    (Eventually.of_forall fun y => Bridge.pressure_easyPlane h.pos h.le_half y z)

theorem energy_identity (h : Complete α J) (b z : ℝ) :
    enE J α b z = -deriv (fun y => Gibbs.Bond.pressure y (Real.cos (π * α)) z) b := by
  rw [(energy_actual h b z).deriv, neg_neg]

#print axioms field_actual
#print axioms energy_actual
#print axioms energy_identity
end XXZ.AnnalsGibbs.TBA.Plane.Direct
