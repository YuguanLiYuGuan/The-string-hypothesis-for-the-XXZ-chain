import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Proposition 4.9. Pressure and normal derivatives at rational angles

Let α = p/s in lowest terms with 0 < α ≤ 1/2. For real b,z the first row gives p(b,z) and the
terminal row J gives its field derivative. The coefficient of the integral of T_J(ϑ₊ + ϑ₋ − 1)
is (u + v)/2 = s/2. For each row j the Fourier formula for X determines the normal derivative
up to |y| = πcⱼ.

Paper: thermal/08_easyplane.tex:250-270 (prop:planeP).
Equation labels: eq:planeP, eq:planeX.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.PlanePressure

/-- For every 0 < α ≤ 1/2, the Gibbs pressure at Δ = cos(πα) equals the equilibrium expression
(s_α ∗ h₁)(0) − be_*. -/
alias easy_plane_pressure := XXZ.Source.Gibbs.TBA.Bridge.pressure_easyPlane

/-- Differentiating the row equations and pairing them with the density equations leaves the
terminal integral. Its prefactor is half the sum of the two terminal lengths. -/
alias field_derivative_from_terminal_row := XXZ.Source.Gibbs.TBA.Plane.Direct.terminal_via_rows

/-- For any equilibrium solution and each reached row, the Fourier data specify a unique X and a
continuous function on the closed strip. In the interior that function is the derivative in y
of every potential difference with these data. -/
alias fourier_formula_for_normal_derivative := XXZ.Source.Gibbs.TBA.Main.proposition_4_6_X

/-- The physical logarithmic expression for x ≠ 0 in the open strip has a smooth extension to the
closed strip. Its derivatives at the top and bottom edges are taken from inside the strip. -/
alias normal_derivative_at_strip_edges := XXZ.Source.Gibbs.TBA.Smooth.Edge.planeX_closed

end XXZ.StringHypothesis.Chapter04.PlanePressure
end
