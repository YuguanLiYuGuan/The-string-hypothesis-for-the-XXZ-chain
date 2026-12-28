import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Lemma 5.9. Fusion at the extra site and temperature derivatives

At a reduced angle α = p/s add the site E with highest weight parameter ε. The fused operator
of order s preserves the interior subspace and reduces there to order s − 2 after a diagonal
change of basis and a scalar factor. At w = x₀ + iπ with x₀ ≠ 0, varying ε and reversing the
field select the difference μ₀ − μₛ. A mixed derivative in k temperature variables gives the
derivative of order k in b at zero.

Paper: thermal/12_endpoints.tex:57-95 (lem:extra).
Equation labels: eq:oddtaylor.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.ExtraSite

/-- For coprime p,s and complex ε,v, the map J intertwines the interior block with the operator of
order s − 2 at v + η. The scalar is sinh(v + (s − 1)η) sinh(v + ε/2), including s = 2. -/
alias fusion_on_the_interior_subspace := XXZ.Source.Strings.Highest.Ends.Reading.Cyc.fusion

/-- The two endpoint blocks are diagonal. At height n their entries are products of the
corresponding site weights over one period, both with sign (−1)^(pn). -/
alias weights_on_the_quotient := XXZ.Source.Strings.Highest.Ends.Reading.quotient_eq

/-- Near zero displacement and ε = 0, the continued eigenline after the diagonal change of basis
is common to all fusion orders and all complex spectral parameters. -/
alias common_eigenline_with_extra_site := XXZ.Source.Strings.Highest.Branch.extraFirst_line

/-- For any k ≥ 0 and real z, take the ε derivative of the difference of the logarithms at z and
−z, then differentiate once in each of the k temperature variables at zero. The result is the
kth derivative of μ₀ − μₛ at b = 0. -/
alias temperature_derivatives_of_endpoint_difference := XXZ.Source.Gibbs.TBA.Bridge.Steps.oddtaylor_plane

end XXZ.StringHypothesis.Chapter05.ExtraSite
end
