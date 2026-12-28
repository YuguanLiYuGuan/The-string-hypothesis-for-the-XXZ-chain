import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Lemma 4.6. Classification of arcs and strip widths

For 0 < α ≤ 1/2 put t = πα and follow the orbit in steps of 2t. The listed arcs have distinct
endpoints equally distant from π, with every interior edge strictly farther away. The smaller
remainder c determines the strip half-width πc. When α = p/s in lowest terms, the terminal
arcs together cover one period.

Paper: thermal/08_arithmetic.tex:58-76 (lem:fus-arithmetic).
Equation labels: eq:fus-width.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.ArcClassification

/-- For every starting angle θ and length m ≥ 1, the endpoint and interior distance conditions
hold exactly when m is a listed length and θ agrees with its entrance angle modulo 2π. -/
alias characterization_of_listed_arcs := XXZ.Source.Gibbs.TBA.Main.lemma_4_4_arcs

/-- On an ordinary row with remainders A > c, the first edge at least as close to π as the exit
t_U occurs after v steps. Its distance is strictly smaller. -/
alias first_closer_edge := XXZ.Source.Gibbs.TBA.Main.lemma_4_4_first_closer

/-- At a stopping row for a reduced fraction p/s, both remainders are 1/s and u + v = s. The
congruence up ≡ −σ modulo s fixes the orientation of the complementary arcs. -/
alias complementary_terminal_arcs := XXZ.Source.Gibbs.TBA.Main.lemma_4_4_last_pair

/-- At each row of an admissible finite prefix, the minimum distance from kt to πℤ over 0 < k < u
+ v is πc, attained at k = v. The same row satisfies 2c ≤ 1 − (A − c). -/
alias minimum_distance_to_pi_multiples := XXZ.Source.Gibbs.TBA.Plane.width

end XXZ.StringHypothesis.Chapter04.ArcClassification
end
