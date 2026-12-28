import XXZProofs.Chapter03
import Batteries.Tactic.Alias

/-!
# Lemma 3.11. Boundary values in a strip and Fourier convention

For a > 0 let f be bounded and continuous on |Im v| ≤ a and holomorphic in the interior.
Convolving the sum of its two boundary values with sₐ(x) = 1/(4a cosh(πx/(2a))) recovers f on
the real line. For a 2π-periodic function the periodized kernel gives the same formula over
one period with no factor 1/(2π).

Paper: thermal/05_column.tex:355-372 (lem:strip).
Equation labels: eq:shift.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.StripBoundaryValues

/-- For each real x, integrate f(v+ia)+f(v−ia) against sₐ(x−v) over the real line. The parameter t
in the statement is the strip half-width a. -/
alias recovery_from_strip_boundaries := XXZ.Source.Gibbs.TBA.strip_shift

/-- Periodicity gives a continuous function on the circle equal to the sum of the two boundary
values. Its convolution with the periodized kernel is f(x). -/
alias recovery_from_periodic_strip_boundaries := XXZ.Source.Gibbs.TBA.circ_shift

/-- At real frequency k the integral with exp(ikx) is 1/(2 cosh(ak)). Substituting k = −κ gives
the convention with exp(−iκx) because cosh is even. -/
alias fourier_transform_on_the_line := XXZ.Source.Gibbs.TBA.Plane.fourier_sLine

/-- For every integer k the integral of the periodized kernel against exp(ikx) is 1/(2 cosh(ak)).
Taking k = −κ gives the Fourier convention on the circle. -/
alias fourier_coefficients_on_the_circle := XXZ.Source.Gibbs.TBA.fourier_sCirc

end XXZ.StringHypothesis.Chapter03.StripBoundaryValues
end
