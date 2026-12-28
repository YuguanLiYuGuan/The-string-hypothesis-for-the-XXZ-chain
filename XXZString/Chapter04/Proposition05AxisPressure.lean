import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Proposition 4.5. Pressure and normal derivatives for Δ ≥ 1

For all real b and z the Gibbs pressure is p = P = (s ∗ h₁)(0) − be_*. For n ≥ 1 the
difference aₙ − Hₙ gives Xₙ₊₁ by convolution with 2s and determines the normal derivative of
the potential difference. The logarithmic expressions apply inside the strip at the allowed
real parts, with the boundary values obtained by Fourier inversion.

Paper: thermal/07_thermal.tex:135-150 (prop:axisid).
Equation labels: eq:axisX.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.AxisPressure

/-- At Δ = 1, any family l solving the nonlinear equation for every b at fixed z gives the Gibbs
pressure through the first row and the kernel s(x) = 1/(4 cosh(πx/2)). -/
alias isotropic_pressure := XXZ.Source.Gibbs.TBA.Bridge.pressure_isotropic

/-- At Δ > 1, substitute the solution on the rapidity circle into the pressure formula, with the
periodized kernel s and energy factor sinh(arcosh Δ). -/
alias easy_axis_pressure := XXZ.Source.Gibbs.TBA.Bridge.pressure_easyAxis

/-- Given the two isotropic solution families, the rapidity derivative gives Xₙ₊₁ = 2s ∗ (aₙ − Hₙ)
for n ≥ 1. The derivative in y is evaluated directly for x ≠ 0 and |y| < 1. -/
alias isotropic_normal_derivative := XXZ.Source.Gibbs.TBA.Bridge.Steps.axisX_isotropic

/-- For t = arcosh Δ, the formula for X uses sin(x/2) ≠ 0. The derivative of the logarithmic
expression in y uses sin x ≠ 0 and |y| < t. -/
alias easy_axis_normal_derivative := XXZ.Source.Gibbs.TBA.Bridge.Steps.axisX_easyAxis

end XXZ.StringHypothesis.Chapter04.AxisPressure
end
