import XXZProofs.Chapter01
import Batteries.Tactic.Alias

/-!
# Definition 1.1. String types in the easy plane

For 0 < α = t/π ≤ 1/2, start with (1, 1−α, +1) and (1, α, −1) and at each step record the
first of the two triples (n, δ, σ) and (ñ, δ̃, −σ). If δ > δ̃, replace the first triple by
(n+ñ, δ−δ̃, σ) and interchange the triples only when the new distance is smaller than δ̃. At
equality record the second triple as well and stop. For 1/2 < α < 1 use the list for 1−α,
reverse the members of each string and add π to their heights modulo 2π.

Paper: thermal/01_statement.tex:104-123 (def:rows).
Equation labels: intro:angles.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter01.StringTypes

/-- At step j ≥ 1 iterate the subtraction and ordering rule j−1 times, starting at the two triples
of Definition 1.1. -/
alias pair_at_step := XXZ.Source.Gibbs.TBA.Main.pair

/-- A type is listed if j ≥ 1 and the process has reached step j−1. The final equal pair
contributes two types. -/
alias is_listed := XXZ.Source.Gibbs.TBA.Main.Listed

/-- Read the length, distance and sign at index j. Use this function on listed indices. -/
alias recorded_triple := XXZ.Source.Gibbs.TBA.Main.entry

/-- The length nⱼ is read from the list at min(α,1−α). -/
alias string_length := XXZ.Source.Gibbs.TBA.Main.lenR

/-- For member k of type j, use θⱼ,ₖ. Above α = 1/2 use the reversed list of members and add π. -/
alias member_height := XXZ.Source.Gibbs.TBA.Main.thetaR

/-- At every step j ≥ 1 reached by the recursion, the lengths u and v are positive and the
distances satisfy A ≥ B > 0 and uB + vA = 1. -/
alias length_distance_identity := XXZ.Source.Gibbs.TBA.Main.definition_1_1_stage

/-- If α = p/s ≤ 1/2 is positive and in lowest terms, the list ends at entries J and J+1. Both
distances are 1/s and the two lengths sum to s. -/
alias terminal_pair_of_rational_angle := XXZ.Source.Gibbs.TBA.Main.definition_1_1_rational

/-- For a listed type j, the height θⱼ,ₖ = (2k−1)t − π(1−σⱼδⱼ) equals a multiple of π plus
(2k−1−nⱼ)t modulo 2π. -/
alias member_heights_mod_two_pi := XXZ.Source.Gibbs.TBA.Main.definition_1_1_angles

/-- For 1 ≤ k ≤ nⱼ the same spacing formula holds on either side of α = 1/2. For α > 1/2 the
exponential of the phase gains a factor (−1)ⁿ for length n. -/
alias member_heights_after_reversal := XXZ.Source.Gibbs.TBA.Main.definition_1_1_large

end XXZ.StringHypothesis.Chapter01.StringTypes
end
