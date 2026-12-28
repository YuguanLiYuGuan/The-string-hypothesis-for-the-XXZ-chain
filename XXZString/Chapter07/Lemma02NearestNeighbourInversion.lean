import XXZProofs.Chapter07
import Batteries.Tactic.Alias

/-!
# Lemma 7.2. Inversion of the nearest-neighbour equations

Set Mᵢⱼ = σᵢ δᵢⱼ δ₀ + Bᵢⱼ and Σ = diag(σᵢ), retaining the + row for a terminal pair. The
identities (I − K)M = Σ, M(I − Kᵀ) = Σ and s₀ ∗ M₁ⱼ = aⱼ hold entry by entry. Each recurrence
uses finitely many neighbours even for an infinite table. The identities make no boundedness
assertion for an inverse on a sequence space.

For the easy plane the Fourier identities are proved for the finite and infinite tables.
The recurrence uses the retained terminal row at rational angles.

Paper: thermal/14o_scattering.tex:67-73 (lem:scatterinv).
Equation labels: eq:scatterinv.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter07.NearestNeighbourInversion

/-- For j ≥ 1 the entry B at row i + 1 is obtained by convolving rows i and i + 2 with s. Each
neighbour equal to j contributes an extra s from the diagonal Dirac mass. -/
alias left_recurrence_on_line_or_circle := XXZ.Source.Gibbs.TBA.Axis.Bk_rec

/-- Fix row j ≥ 1 and vary the column i + 1. The two adjacent columns give the recurrence for M(I
− Kᵀ), including s when the neighbouring column equals j. -/
alias right_recurrence_on_line_or_circle := XXZ.Source.Gibbs.TBA.Axis.Bk_rec_right

/-- For each j ≥ 1, convolving B₁ⱼ with s gives aⱼ after adding s when j = 1. This is the
first-row identity with the Dirac mass evaluated explicitly. -/
alias first_row_on_line_or_circle := XXZ.Source.Gibbs.TBA.Axis.s_first

/-- For retained indices i and j, the entry Bⱼᵢ equals (KB)ⱼᵢ + σᵢKⱼᵢ. The sign belongs to column
i because the diagonal term of M acts on the right of K. -/
alias left_recurrence_in_easy_plane := XXZ.Source.Gibbs.TBA.Plane.B_rec

/-- For retained indices i and j, the entry Bᵢⱼ equals (BKᵀ)ᵢⱼ + σᵢKⱼᵢ. This is the right identity
for both finite and infinite tables. -/
alias right_recurrence_in_easy_plane := XXZ.Source.Gibbs.TBA.Plane.B_rec_right

/-- Convolution of the first row B₁ᵢ with s_α gives aᵢ for i > 1 and a₁ − s_α for i = 1. The
diagonal term of M restores the missing s_α. -/
alias first_row_in_easy_plane := XXZ.Source.Gibbs.TBA.Plane.B_first

end XXZ.StringHypothesis.Chapter07.NearestNeighbourInversion
end
