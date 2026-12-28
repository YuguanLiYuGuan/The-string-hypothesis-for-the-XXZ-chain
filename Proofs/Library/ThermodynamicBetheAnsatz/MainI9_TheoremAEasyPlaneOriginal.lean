import AnnalsGibbs.ClaudeTBAMainI3
import AnnalsGibbs.ClaudeTBAMainH4

/-!
Statement file for Theorem A(i), (ii) (thm:main, 01_statement.tex, l. 122-143) at Δ = cos πα, 1/2 < α < 1, in the rapidities of
the chain itself, for the two Gibbs laws.  By the last sentences of Definition 1.1 (l. 103-106) the lengths and the densities are
those at the angle 1-α and the parameters (-b,z), and the angles are translated by π and taken in reversed order, `lenR` and
`thetaR` of `ClaudeTBAMainE`.  The chain, the basis ψ_i, the laws `gibbs` and `sector` and the change `Boundary.conv` of the
boundary terms are defined in `ClaudeTBAMainI`, the remaining notation is that of `ClaudeTBAMainI3`.  The inputs are those of
`theorem_A_easyPlane` for the transformed chain with the anisotropy cos π(1-α) > 0, whose roots are iπ - w_i.

The statement holds for every orthonormal basis of joint eigenvectors of 𝐇 and N and for every family of points `w n i` with the
stated properties.  That the basis also diagonalizes the transfer matrices, and that `w n i` are the roots of the projective
Baxter polynomial of ψ_i, for open ends with both lifts ±w (01_statement.tex, l. 56-70), is not part of the statement; it enters
only through the inputs `hw`, `hA`, `hB` and `h523`.

The field z with z ≤ 0 and p_z(b,z) = ν - 1/2 is given in the statement (`hz`, `hd`).  It exists and is unique by
`theorem_A_iii_easyPlane_large` in `ClaudeTBAMainI5`.  A density ν > 1/2, with z > 0, is the case of the spin-reversed chain.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main
open Regime

/-- **Theorem A(i), (ii), anisotropy Δ = cos πα with 1/2 < α < 1** (01_statement.tex, l. 122-143 with l. 32-38 and 103-106), in
the rapidities of the chain itself.  The conjugation by ∏_{2∣j}σ_j^z leads to the angle 1-α and the parameters (-b,z) with the
boundary terms `e.conv J true M`.  The solution of the original chain is Q(w) = Q̃(iπ - w) (02_spectrum.tex, l. 268-281), so the
roots of the transformed chain are the points w'_i = iπ - w_i, with the two ends Re w = ±∞ exchanged, and the inputs `hw`, `hA`,
`hB` and `h523` are those of `theorem_A_easyPlane` for them.  Then the assertions of `theorem_A_easyPlane` hold for the roots w_i
with the lengths u_j and the densities ρ_j at the angle 1-α and the parameters (-b,z), and with the angles at 1-α translated by π
and taken in reversed order. -/
theorem theorem_A_easyPlane_original {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z))
    {J h' : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP (1-α) (-b) z (l (-b) z))))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z)
    {X : ℕ → ℝ → ℝ} {I : ℕ → ℝ → ℝ → ℝ} (hX : ∀ j, 1 ≤ j → Reached (1-α) j → IsXP (1-α) (H (-b) z) j (X j))
    (hI : ∀ j, 1 ≤ j → Reached (1-α) j → NormalData (π * (pair (1-α) j).B) (X j) (I j))
    {w w' : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw' : ∀ n i k, w' n i k = Sum.map (fun x => π * Complex.I - x) (!·) (w n i k)) (hw : (hyperbolic (1-α)).ConjInv w')
    (hA : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∀ j, 1 ≤ j → Reached (1-α) j → (hyperbolic (1-α)).Limit315A (fun n => (B n).sector b z (M n)) (e.conv J true M) w'
        (lenD (1-α) j) (phaseD (1-α) j) (π * (pair (1-α) j).B) (I j))
    (hB : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∀ j, 1 ≤ j → Reached (1-α) j → (hyperbolic (1-α)).Limit315B (fun n => (B n).sector b z (M n)) (e.conv J true M) w'
        (lenD (1-α) j) (phaseD (1-α) j) (π * (pair (1-α) j).B) (I j))
    (h523 : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∀ J', StopsAt (1-α) J' → Limit523 (fun n => (B n).sector b z (M n)) (e.conv J true M) w' (1-α) (π * (pair (1-α) J').B)
        (limP (lenD (1-α) J') (I J') fun x =>
          T (-b) z J' x - rhoP (1-α) z (l (-b) z) (T (-b) z) J' x - rhoP (1-α) z (l (-b) z) (T (-b) z) (J'+1) x)) :
    HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, rhoP (1-α) z (l (-b) z) (T (-b) z) j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
          fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S) ∧
    -- the full Gibbs law
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs b z) (e.conv J true 0) w
      ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
      (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  have key : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → _ := fun M h5 h6 => by
    haveI : ∀ n, IsProbabilityMeasure ((B n).sector b z (M n)) := fun n => (B n).sector_prob _ _ (h5 n)
    exact theorem_A_laws_easyPlane_original (P := fun n => (B n).sector b z (M n)) (e := e.conv J true M) (w := w) h1 h2 hS hz hd
      hX hI hw' hw (rootNumber_sector B J true h5 hν1 h6) (hA M h5 h6) (hB M h5 h6) (h523 M h5 h6)
  have hP' : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e (turn true b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP (1-α) b z (l b z))) := fun b z => by
    have h5 := hP (-b) z
    rw [neg_neg] at h5
    exact h5
  have hc := (gibbs_limits (neg := true) hP' B (b := -b) ((proposition_4_6 h3 h4 hS (-b) fun _ => hz).2.2.1) hd).1
  rw [show turn true (-b) = b from neg_neg b] at hc
  have full := rootsConverge_full B hc hν0.le (by linarith) (e₀ := e.conv J true 0) fun M h2 h3 =>
    ⟨e.conv J true M, by rw [e.conv_r, e.conv_r], (key M h2 h3).2.1⟩
  obtain ⟨M, hM1, hM0⟩ := exists_sequence hν0 hν1
  refine ⟨(key _ hM1 hM0).1, fun M h2 h3 => (key M h2 h3).2, full, ?_⟩
  have e1 : (fun j : {j // Listed (1-α) j} => lenR α j) = fun j : {j // Listed (1-α) j} => (entry (1-α) j).u :=
    funext fun j => ite_eq_right (not_le.2 h1)
  rw [e1] at full ⊢
  exact strings_plane (dens_list h3 h4 (hS (-b) z)).1 full

#print axioms theorem_A_easyPlane_original
end XXZ.AnnalsGibbs.TBA.Main
end
