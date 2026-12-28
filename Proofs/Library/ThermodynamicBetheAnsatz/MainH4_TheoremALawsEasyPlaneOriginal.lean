import AnnalsGibbs.ClaudeTBAMainH3
import AnnalsGibbs.ClaudeTBALargeR

/-!
Statement file for Theorem A(i), (ii) (thm:main, 01_statement.tex, l. 122-143) for Δ = cos πα, 1/2 < α < 1, in the rapidities of
the chain itself, for an arbitrary sequence of laws.  By the last sentences of Definition 1.1 (l. 103-106) the lengths and the
densities are those at the angle 1-α and the parameters (-b,z), and the angles are translated by π and taken in reversed order,
`lenR` and `thetaR` of `ClaudeTBAMainE`.  The notation is that of `ClaudeTBAMainH3`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Main
open Regime
open Lim (cylP zeta)
open Axis (Cyl)

universe u

section Laws
variable {α : ℝ} {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {e : Bdry} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool}
  {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} {b z ν : ℝ} {X : ℕ → ℝ → ℝ} {I : ℕ → ℝ → ℝ → ℝ}

/-- The reflection -(iπ - x) = x - iπ and the translation x + iπ give the same point of ℂ/2πiℤ. -/
theorem cylP_refl (y : ℂ ⊕ Bool) : cylP (Ang.negP (Sum.map (fun x => π * Complex.I - x) (!·) y)) = cylP (shiftPi y) := by
  rcases y with x | a
  · have e1 : (x + π * Complex.I).im = (-(π * Complex.I - x)).im + (1 : ℤ) * (2 * π) := by simp; ring
    have e2 : (x + π * Complex.I).re = (-(π * Complex.I - x)).re := by simp
    change (Sum.inl ((((-(π * Complex.I - x)).im : ℝ) : Circ), (-(π * Complex.I - x)).re) : Cyl) =
      Sum.inl ((((x + π * Complex.I).im : ℝ) : Circ), (x + π * Complex.I).re)
    rw [e1, e2, coe_add_int]
  · change cylP (.inr (!!a)) = cylP (.inr a)
    rw [Bool.not_not]

/-- **Theorem A(i), (ii), Δ = cos πα, 1/2 < α < 1** (01_statement.tex, l. 126-142 with l. 32-38 and the last sentences of
Definition 1.1, l. 103-106).
The conjugation by ∏_{2∣j}σ_j^z leads to the chain with -Δ = cos π(1-α), the parameter -b, the twist φ + πL and the fields
-g_±.  The solution of the original chain is Q(w) = Q̃(iπ - w) (02_spectrum.tex, l. 268-281), so the roots of the second chain are
the points w'_i = iπ - w_i, with the two ends Re w = ±∞ exchanged.  Under the assumptions of `theorem_A_laws_easyPlane` for the
points w'_i, at the angle 1-α and at the parameters (-b,z), the assertions hold for the roots w_i with the lengths u_j and the
densities ρ_j at 1-α and with the angles at 1-α translated by π and taken in reversed order.  The boundary terms `e` are those of
the transformed chain, with the twist φ + πL and the fields -g_±; the conclusions contain them only through r and the set of the
centres of physical roots. -/
theorem theorem_A_laws_easyPlane_original (h1 : 1/2 < α) (h2 : α < 1)
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z)) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1/2) z)
    (hX : ∀ j, 1 ≤ j → Reached (1-α) j → IsXP (1-α) (H (-b) z) j (X j))
    (hI : ∀ j, 1 ≤ j → Reached (1-α) j → NormalData (π * (pair (1-α) j).B) (X j) (I j))
    {w' : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} (hw' : ∀ n ω i, w' n ω i = Sum.map (fun x => π * Complex.I - x) (!·) (w n ω i))
    (hw : (hyperbolic (1-α)).ConjInv w') (hν : RootNumber P e m ν)
    (hA : ∀ j, 1 ≤ j → Reached (1-α) j →
      (hyperbolic (1-α)).Limit315A P e w' (lenD (1-α) j) (phaseD (1-α) j) (π * (pair (1-α) j).B) (I j))
    (hB : ∀ j, 1 ≤ j → Reached (1-α) j →
      (hyperbolic (1-α)).Limit315B P e w' (lenD (1-α) j) (phaseD (1-α) j) (π * (pair (1-α) j).B) (I j))
    (h523 : ∀ J, StopsAt (1-α) J → Limit523 P e w' (1-α) (π * (pair (1-α) J).B) (limP (lenD (1-α) J) (I J) fun x =>
      T (-b) z J x - rhoP (1-α) z (l (-b) z) (T (-b) z) J x - rhoP (1-α) z (l (-b) z) (T (-b) z) (J+1) x)) :
    HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, rhoP (1-α) z (l (-b) z) (T (-b) z) j x) ν ∧
    (hyperbolic α).RootsConverge P e w ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j)
      (fun j k => thetaR α j k) fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
    ∃ S : ∀ n ω, Choice (fun j : {j // Listed (1-α) j} => lenR α j) (m n ω),
      (hyperbolic α).StringsCover P e w (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  obtain ⟨s, -, -⟩ := theorem_A_laws_easyPlane h3 h4 hS hz hd hX hI hw hν hA hB h523
  obtain ⟨D, -⟩ := dens_list h3 h4 (hS (-b) z)
  have k := weak_plane h3 h4 hS hz hd hX hI hw hν hA hB h523
  rw [← Ang.targetE_small h4] at k
  have k2 := fun (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) => Ang.weak_neg (P := fun L => P (L-2)) h3 h4 (-b) z
    (M := fun L => e.r * L) (r := fun L ω => w' (L-2) ω) k f hε
  have e1 : ∀ L ω, cylP ∘ Ang.negP ∘ w' (L-2) ω = cylP ∘ fun i => shiftPi (w (L-2) ω i) := fun L ω => funext fun i =>
    (congrArg (fun y => cylP (Ang.negP y)) (hw' (L-2) ω i)).trans (cylP_refl _)
  simp only [e1] at k2
  rw [Ang.targetE_small h4, ← target_list h3 h4 (hS (-b) z)] at k2
  exact laws_shift h1 D s (roots_plane (α := 1-α) (θ := fun (j : {j // Listed (1-α) j}) k => theta (1-α) j k) D k2)

end Laws

#print axioms theorem_A_laws_easyPlane_original
end XXZ.AnnalsGibbs.TBA.Main
end
