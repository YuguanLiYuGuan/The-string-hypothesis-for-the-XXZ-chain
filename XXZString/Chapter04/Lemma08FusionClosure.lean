import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Lemma 4.8. Closure of the fusion hierarchy at a root of unity

Let α = p/s be in lowest terms and M′ the sum of dᵢ − 1 over the pairs. On the simple
eigenline of the column transfer matrix, subtract the eigenvalue of dimension s − k from the
one of dimension s + k at v. The result is 2(−1)^(pM′) cosh(sz/2) times the eigenvalue of
dimension k at v + sη for every 1 ≤ k < s and every complex v.

Paper: thermal/08_easyplane.tex:206-215 (lem:closure).
Equation labels: eq:closure.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.FusionClosure

/-- The input d records the pair dimensions minus one, so its sum is M′. Given the simple
eigenline, the closure identity holds at every complex spectral parameter. -/
alias closure_on_the_simple_eigenline := XXZ.Source.Strings.QtmClose.Expansion.closure_pairs

/-- For a complete table of rows and the allowed column configuration, one neighbourhood of zero
displacement suffices for all fusion identities, periodicities and the closure relation at
every spectral parameter. -/
alias closure_for_column_eigenvalues := XXZ.Source.Gibbs.TBA.Bridge.Steps.closure_plane

end XXZ.StringHypothesis.Chapter04.FusionClosure
end
