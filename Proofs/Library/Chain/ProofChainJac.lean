import ProofCoordModel
import ProofPolynomialJacCoords

/-! The Jacobian condition for one solution in a simultaneous list,
for the actual periodic and open equations at fixed chain length. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA

variable {L M : ℕ} {l : List (Fin L)}

set_option maxHeartbeats 950000

theorem periodic_jac (hl : l.Nodup) (hall : ∀ i, i ∈ l) (s : Sector L M) :
    Cut coords (fun x : Total L M Unit =>
      ((fderiv ℂ ((actualData M hl hall).F s).res (per L x.1,z s x)).comp
        (ContinuousLinearMap.inr ℂ _ _)).IsInvertible) := by
  exact Cut.jac (F := ((actualData M hl hall).F s).res)
    (singleProj (per L) s) (singleLift (per L) s) (single_inverse (per L) s)
    (ContinuousLinearMap.inr ℂ _ _)
    (periodic_equations hl hall (per_inputs l s) (input_var ()))

theorem open_jac (hl : l.Nodup) (hall : ∀ i, i ∈ l) (s : Sector L M) :
    Cut coords (fun x : Total L M Bool =>
      ((fderiv ℂ ((Open.actualData M hl hall).F s).res (op L x.1,z s x)).comp
        (ContinuousLinearMap.inr ℂ _ _)).IsInvertible) := by
  exact Cut.jac (F := ((Open.actualData M hl hall).F s).res)
    (singleProj (op L) s) (singleLift (op L) s) (single_inverse (op L) s)
    (ContinuousLinearMap.inr ℂ _ _)
    (open_equations hl hall (op_inputs l s) (input_var false) (input_var true))
#print axioms periodic_jac
#print axioms open_jac
end XXZ.Annals55.Coordinate
end
