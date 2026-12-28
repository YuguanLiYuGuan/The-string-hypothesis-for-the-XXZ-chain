import Mathlib
import XXZ.Step36Slope
import XXZ.Step36Rellich
import XXZ.Step36Generic
import XXZ.Step36Infinity

/-! Step 36, general part 7. Theorem A of `axis_route.md` for real symmetric pencils, with no
further hypothesis.

`SlopeInputs` is proved here from the three parts: the auxiliary polynomial (`exists_aux`), the
Puiseux root families (`exists_complexFamily`) and the behaviour at infinity
(`infinity_degree`, which uses Rellich's theorem for the pencil `B + sA` at `s = 0`).
Nothing here refers to the XXZ chain. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Pencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inputs of the slope count hold for every real symmetric pencil. -/
theorem slopeInputs_of_real {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    SlopeInputs (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) := by
  obtain ⟨G, hG, hQ⟩ := exists_aux (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))
  obtain ⟨ω, hω⟩ := exists_realFamily hB hA 0
  exact ⟨⟨G, hG, hQ, fun c hc => infinity_degree hG hQ hω (c:ℂ) hc⟩,
    fun a => exists_complexFamily _ _ a⟩

/-- A real number is an eigenvalue of the complexified matrix exactly when it is an eigenvalue
of the real matrix. -/
theorem isRoot_charpoly_map (B : Matrix ι ι ℝ) (c : ℝ) :
    (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot (c:ℂ) ↔ B.charpoly.IsRoot c := by
  rw [Matrix.charpoly_map]
  exact isRoot_map_iff (algebraMap ℝ ℂ).injective

/-- **Theorem A.** Let `A`, `B` be real symmetric and let `c` not be an eigenvalue of `B`.
Take any finite set `S` of real points and at each of them an analytic family of all eigenvalues
of `A + tB`. Then the number of branches whose slope at the point equals `c`, summed over `S`,
is at most the sum of the defects (size minus the number of independent eigenvectors) of
`A + aB` over finitely many points `a` outside `S`. -/
theorem real_slope_count {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℝ)
    (hc : ¬ B.charpoly.IsRoot c) (S : Finset ℝ) (μ : ℝ → ι → ℝ → ℝ)
    (hμ : ∀ t ∈ S, RealFamily (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) t (μ t)) :
    ∃ Z : Finset ℂ, (∀ a ∈ Z, ∀ t ∈ S, a ≠ (t:ℂ)) ∧
      ∑ t ∈ S, (univ.filter fun i => deriv (μ t i) t = c).card ≤
        ∑ a ∈ Z, defect (A.map (algebraMap ℝ ℂ) + a • B.map (algebraMap ℝ ℂ)) :=
  slope_count (slopeInputs_of_real hA hB) c (fun h => hc ((isRoot_charpoly_map B c).mp h)) S μ hμ

end XXZ.Pencil
