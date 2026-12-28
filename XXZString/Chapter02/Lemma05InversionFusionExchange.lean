import XXZProofs.Chapter02
import Batteries.Tactic.Alias

/-!
# Lemma 2.5. Inversion, fusion and exchange

For m ≥ 0 and ℓ ≥ 1 the local inversion and exchange identities hold for the linear, sine and
hyperbolic sine weights, including at roots of unity. When m ≥ 1 the product with an
additional spin acts on the embedded space of dimension m+2 and on the quotient of dimension
m. The invertibility statement for the exchange matrix and its partial transpose assumes
ϕ(x+kη) ≠ 0 for every integer k.

Paper: thermal/02_spectrum.tex:551-600 (lem:auxiliary).
Equation labels: eq:fus-invL, eq:fus-split, eq:fus-RLL.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter02.InversionFusionExchange

/-- Multiplying Lₘ(v) on the left by Lₘ(−v−(m−1)η) gives the scalar −ϕ(v+mη)ϕ(v−η) times the
identity. -/
alias local_inversion := XXZ.Source.LocalWeights.inversion

/-- For an output index l < m, taking the difference of the two adjacent spin coordinates gives
the action of L of index m−1 multiplied by ϕ(v+(m+1)η). -/
alias fusion_on_the_quotient := XXZ.Source.LocalWeights.quotient

/-- With spectral parameters v and w on the two auxiliary spaces, the exchange matrix at v−w
interchanges the two local L operators on one physical site. -/
alias exchange_on_one_site := XXZ.Source.LocalWeights.rll

/-- For every pair of physical spin configurations the forward and reverse rows satisfy the
exchange identity with the matrix at v+w+(ℓ−1)η. The sum runs over intermediate spin
configurations. -/
alias exchange_of_opposite_rows := XXZ.Source.LocalWeights.opposite_rows

end XXZ.StringHypothesis.Chapter02.InversionFusionExchange
end
