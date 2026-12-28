import AFOEquation
import AFOEnergy

/-! From the differentiated rows of (4.28) to mass and energy in 4.10. -/
noncomputable section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Classical Real Topology ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Direct
variable {α : ℝ} {J : ℕ}

theorem terminal_via_rows (h : Complete α J) (b z : ℝ) :
    HasDerivAt (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y)
      (((row α J).u + (row α J).v) / 2 *
        ∫ x, (tot α b z J).fn x * (thp α z J (lE α b z J x) + thm α z J (lE α b z J x) - 1)) z := by
  refine (field_via_rows h b z).congr_deriv ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [response, dz]
  rw [(hasDerivAt_hP_z h.d_last z _).deriv, Nat.cast_add]
  ring

theorem mass_energy_via_rows (h : Complete α J) (b z : ℝ) :
    nuE J α b z = 1/2 + deriv (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y) z ∧
    enE J α b z = -deriv (fun y => Gibbs.Bond.pressure y (Real.cos (π * α)) z) b := by
  rw [(terminal_via_rows h b z).deriv, ← nuE_terminal h.isLen b z,
    (energy_via_first h b z).deriv, neg_neg, add_sub_cancel]
  exact ⟨rfl,rfl⟩

#print axioms mass_energy_via_rows
end XXZ.AnnalsGibbs.TBA.Plane.Direct
