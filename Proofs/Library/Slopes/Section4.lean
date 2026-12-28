import StringsIX.ThermoCosh
import AnnalsGibbs.ClaudeTBAAxSrc

/-! Physical and TBA pressures in the normalization of Section 4.1. -/

namespace XXZ.ANU.Section4

open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.TBA

/-- Proposition 4.3 at b = 0 on the line, for every real field. -/
theorem isotropic_pressure_zero (z : ℝ) :
    Gibbs.Bond.pressure 0 1 z = lineModel.P z 0 :=
  (Gibbs.Bond.pressure_at_zero 1 z).trans (lineModel.P_zero z).symm

/-- The same identification on the circle of circumference 2π. -/
theorem easyAxis_pressure_zero {Δ : ℝ} (hΔ : 1 < Δ) (z : ℝ) :
    Gibbs.Bond.pressure 0 Δ z = (circleModel Δ hΔ).P z 0 :=
  (Gibbs.Bond.pressure_at_zero Δ z).trans ((circleModel Δ hΔ).P_zero z).symm

#print axioms isotropic_pressure_zero
#print axioms easyAxis_pressure_zero

end XXZ.ANU.Section4
