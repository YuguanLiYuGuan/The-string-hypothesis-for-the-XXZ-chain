import XXZ.PhaseFourDetJet
import XXZ.PhaseFourSiteBlocks

/-! Application of the actual ordered-site variations. This discharges
the comparison of multiplicities off the exceptional real set. -/
noncomputable section
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
open Complex Matrix Finset
variable {n : ℕ} {α : ℂ}

theorem Pivots.site_jets (h : Pivots n α) : h.jets := by
  intro k
  exact block_variations h (A:=fun j => h.source (MvPolynomial.X j))
    (fun j => by simpa using h.source_action (MvPolynomial.X j)) k

theorem Pivots.orders (h : Pivots n α) :
    (poly n).rootMultiplicity (2*cosh α) =
      (Arithmetic.polyC (Arithmetic.xxzPoly n)).rootMultiplicity (2*cosh α) :=
  h.matches_of_jets h.site_jets

theorem nonreal_matches (n : ℕ) {x : ℂ} (hx : x.im ≠ 0) :
    (poly n).rootMultiplicity x = (Arithmetic.polyC (Arithmetic.xxzPoly n)).rootMultiplicity x := by
  obtain ⟨α,ha,rfl⟩ := Pivots.nonreal hx
  exact (Pivots.positive_re n ha).orders

theorem factorization_of_nodes (n : ℕ)
    (hi : ∀ m ∈ Icc 2 n, ∀ d ∈ Angle.numerators m, AtInterior n m d)
    (he : AtPositive n) :
    ∃ c : ℂ, c ≠ 0 ∧ poly n = Polynomial.C c * Angle.corrected n :=
  factorization_of_jets n hi he (fun _ h => h.site_jets)

end XXZ.Step65.Det
