import AnnalsGibbs.ClaudeTBAMainH3
import AnnalsGibbs.ClaudeTBAMainIb
import AnnalsGibbs.ClaudeTBAMainF

/-!
Statement file for Theorem A(i), (ii) (thm:main, 01_statement.tex, l. 122-143) at |Δ| < 1, for the two Gibbs laws of the chain.

* (1.1), (1.2), the basis ψ_i of joint eigenvectors, the full law `gibbs` and the law `sector` conditioned on N = M:
  `ClaudeTBAMainI`.  The chain has L = n+2 sites.
* The table `pair`, `entry`, `theta`, `lenR`, `thetaR` of Definition 1.1: `ClaudeTBAMainE`; the solution `Equil` of (4.22), its
  densities `rhoP` and its pressure `pressP`: `ClaudeTBAMainE2` and `ClaudeTBAMainE3`; the functions `IsXP` of (4.28):
  `ClaudeTBAMainF2`; D_j = `lenD α j`, its phase `phaseD α j` and 𝒫 of (5.21) with (5.24), `limP`: `ClaudeTBAMainH3`.
* The measures (1.3), (1.6), the input (3.15) and the assertions (i), (ii): `ClaudeTBAMainH`.

`theorem_A_easyPlane` is the transformed convention 0 ≤ Δ, M ≤ L/2 of l. 30-38 for a chain with the anisotropy ±Δ = ±cos πα,
0 < α ≤ 1/2.  The version in the rapidities of the chain with Δ = cos πα, 1/2 < α < 1, as in the last sentences of Definition
1.1, is `theorem_A_easyPlane_original` in `ClaudeTBAMainI9`; here `theorem_A_easyPlane_large` has the inputs for the translates
w_i + iπ of the roots, at the opposite twist.  The facts about the finite chain that enter as hypotheses are: L⁻¹ log Z_L → P;
Lemma 2.1; and, under the law conditioned on N = M_L for every sequence M_L/L → ν, the two limits (3.15) for the dimensions D_j of
the rows and, at a rational angle, (5.23) for the last row, in whose limit 𝒫 the difference μ_0 - μ_s is written as the integral
(5.24), so that Proposition 5.6 is part of this input.
The assertions (i), (ii) contain the boundary terms only through r and the set of the centres of physical roots.  For the full law
they are therefore stated with `e.conv J neg 0`, and any other sequence in place of 0 gives the same statement.

The statements hold for every orthonormal basis of joint eigenvectors of 𝐇 and N and for every family of points `w n i` with the
stated properties.  That the basis also diagonalizes the transfer matrices, and that `w n i` are the roots of the projective
Baxter polynomial of ψ_i, for open ends with both lifts ±w (01_statement.tex, l. 56-70), is not part of the statements; it enters
only through the inputs `hw`, `hA`, `hB` and `h523`.

The field z with z ≤ 0 and p_z(b,z) = ν - 1/2 is given in the statements (`hz`, `hd`).  It exists and is unique by
`theorem_A_iii_easyPlane` and `theorem_A_iii_easyPlane_large` in `ClaudeTBAMainI5`.  A density ν > 1/2, with z > 0, is the case
of the spin-reversed chain.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main
open Regime

/-- **Theorem A(i), (ii), anisotropy ±cos πα with 0 < α ≤ 1/2** (01_statement.tex, l. 122-143), in the transformed convention.
Let l, T, H solve (4.22) for all b, z, let 0 < ν ≤ 1/2 and z ≤ 0 with p_z(b,z) = ν - 1/2, and let ρ_j be the densities at (b,z)
of the types recorded in Definition 1.1.  Then Σ_j u_j∫ρ_j = ν.  Under the Gibbs law conditioned on N = M_L, for every sequence
M_L/L → ν, and under the full Gibbs law at (b,z), in probability
μ_L ⟹ Σ_j Σ_{k=1}^{u_j} (x ↦ x + iθ_{j,k})_*(ρ_j dx) on ℂ/2πiℤ without loss of mass to infinity, and there are disjoint strings
of the recorded types that cover all but o(L) physical roots with maximum deviation tending to zero, whose centres of type j have
the limit density ρ_j, or 2ρ_j on x > 0 for open ends.  Inputs: `hP` is (1.2) with p = P of Proposition 4.6, `hw` is Lemma 2.1,
`hA` and `hB` are (3.15) with the functions I_{D_j} of (3.16) and (4.28), and `h523` is (5.23) in the last row J of a finite
table, with 𝒫 of (5.21) in which μ_0 - μ_s is the integral (5.24) with W = T_J - ρ_J - ρ_{J+1}; it contains Proposition 5.6. -/
theorem theorem_A_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    {J h' : ℝ} {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' (turn neg (Real.cos (π * α))) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP α b z (l b z))))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z)
    {X : ℕ → ℝ → ℝ} {I : ℕ → ℝ → ℝ → ℝ} (hX : ∀ j, 1 ≤ j → Reached α j → IsXP α (H b z) j (X j))
    (hI : ∀ j, 1 ≤ j → Reached α j → NormalData (π * (pair α j).B) (X j) (I j))
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : (hyperbolic α).ConjInv w)
    (hA : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∀ j, 1 ≤ j → Reached α j → (hyperbolic α).Limit315A (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (lenD α j) (phaseD α j) (π * (pair α j).B) (I j))
    (hB : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∀ j, 1 ≤ j → Reached α j → (hyperbolic α).Limit315B (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (lenD α j) (phaseD α j) (π * (pair α j).B) (I j))
    (h523 : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∀ J', StopsAt α J' → Limit523 (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w α (π * (pair α J').B)
        (limP (lenD α J') (I J') fun x =>
          T b z J' x - rhoP α z (l b z) (T b z) J' x - rhoP α z (l b z) (T b z) (J'+1) x)) :
    HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, rhoP α z (l b z) (T b z) j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
          fun j => rhoP α z (l b z) (T b z) j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j) S) ∧
    -- the full Gibbs law
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
        fun j => rhoP α z (l b z) (T b z) j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j) S := by
  have key : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → _ := fun M h2 h3 => by
    haveI : ∀ n, IsProbabilityMeasure ((B n).sector (turn neg b) z (M n)) := fun n => (B n).sector_prob _ _ (h2 n)
    exact theorem_A_laws_easyPlane (P := fun n => (B n).sector (turn neg b) z (M n)) (e := e.conv J neg M) (w := w) h0 h hS hz hd
      hX hI hw (rootNumber_sector B J neg h2 hν1 h3) (hA M h2 h3) (hB M h2 h3) (h523 M h2 h3)
  have hc := (gibbs_limits hP B ((proposition_4_6 h0 h hS b fun _ => hz).2.2.1) hd).1
  have full := rootsConverge_full B hc hν0.le (by linarith) (e₀ := e.conv J neg 0) fun M h2 h3 =>
    ⟨e.conv J neg M, by rw [e.conv_r, e.conv_r], (key M h2 h3).2.1⟩
  obtain ⟨M, hM1, hM0⟩ := exists_sequence hν0 hν1
  exact ⟨(key _ hM1 hM0).1, fun M h2 h3 => (key M h2 h3).2, full, strings_plane (dens_list h0 h (hS b z)).1 full⟩

/-! ### The version for the translated roots -/

/-- The boundary terms of the chain reflected by j ↦ L+1-j.  A twist changes its sign.  For open ends the two end fields are
exchanged, which leaves B of (2.2) unchanged, so the terms are kept. -/
def Bdry.opp : Bdry → Bdry
  | .periodic φ => .periodic fun L => -φ L
  | .opened gm gp rev => .opened gm gp rev

theorem RootNumber.opp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
    {ν : ℝ} (h : RootNumber P e m ν) : RootNumber P e.opp m ν := by cases e <;> exact h

theorem rootsConverge_opp {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {m : ∀ n, Ω n → ℕ}
    {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {μ : Measure ℂ} {e : Bdry} (h : R.RootsConverge P e.opp w μ) :
    R.RootsConverge P e w μ := by
  cases e <;> exact ⟨h.weak, h.ends⟩

theorem stringsCover_opp {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {m : ∀ n, Ω n → ℕ}
    {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {e : Bdry} {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ}
    {S : ∀ n ω, Choice u (m n ω)} (h : R.StringsCover P e.opp w u θ ρ S) : R.StringsCover P e w u θ ρ S := by
  cases e <;> exact ⟨h.dev, h.rest, h.cen⟩

/-- (5.23) contains the boundary terms only through r. -/
theorem limit523_opp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
    {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {α c : ℝ} {p : ℝ → ℝ → ℂ} : Limit523 P e.opp w α c p ↔ Limit523 P e w α c p := by
  cases e <;> exact Iff.rfl

/-- Theorem A(i), (ii), Δ = cos πα, 1/2 < α < 1 (`theorem_A_easyPlane_original` in `ClaudeTBAMainI9`) with the inputs for the
translates w'_i = w_i + iπ ≡ -(iπ - w_i) of the roots.  The transformed chain has the roots iπ - w_i.  For open ends the roots
occur in pairs ±w and these are the same points.  For periodic ends the points w'_i are its roots at the opposite twist, that is
-(φ + πL) at the lengths with M_L ≤ L/2, and (3.15) is stated with the opposite twist, `Bdry.opp`.  (5.23) contains the boundary
terms only through r. -/
theorem theorem_A_easyPlane_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z))
    {J h' : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP (1-α) (-b) z (l (-b) z))))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z)
    {X : ℕ → ℝ → ℝ} {I : ℕ → ℝ → ℝ → ℝ} (hX : ∀ j, 1 ≤ j → Reached (1-α) j → IsXP (1-α) (H (-b) z) j (X j))
    (hI : ∀ j, 1 ≤ j → Reached (1-α) j → NormalData (π * (pair (1-α) j).B) (X j) (I j))
    {w w' : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw' : ∀ n i k, w' n i k = Sum.map (fun x => x + π * Complex.I) id (w n i k)) (hw : (hyperbolic (1-α)).ConjInv w')
    (hA : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∀ j, 1 ≤ j → Reached (1-α) j → (hyperbolic (1-α)).Limit315A (fun n => (B n).sector b z (M n)) (e.conv J true M).opp w'
        (lenD (1-α) j) (phaseD (1-α) j) (π * (pair (1-α) j).B) (I j))
    (hB : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∀ j, 1 ≤ j → Reached (1-α) j → (hyperbolic (1-α)).Limit315B (fun n => (B n).sector b z (M n)) (e.conv J true M).opp w'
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
    exact theorem_A_laws_easyPlane_large (P := fun n => (B n).sector b z (M n)) (e := (e.conv J true M).opp) (w := w) h1 h2 hS
      hz hd hX hI hw' hw (RootNumber.opp (rootNumber_sector B J true h5 hν1 h6)) (hA M h5 h6) (hB M h5 h6)
      fun J' hJ' => limit523_opp.2 (h523 M h5 h6 J' hJ')
  have hP' : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e (turn true b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP (1-α) b z (l b z))) := fun b z => by
    have h5 := hP (-b) z
    rw [neg_neg] at h5
    exact h5
  have hc := (gibbs_limits (neg := true) hP' B (b := -b) ((proposition_4_6 h3 h4 hS (-b) fun _ => hz).2.2.1) hd).1
  rw [show turn true (-b) = b from neg_neg b] at hc
  have full := rootsConverge_full B hc hν0.le (by linarith) (e₀ := e.conv J true 0) fun M h2 h3 =>
    ⟨e.conv J true M, by rw [e.conv_r, e.conv_r], rootsConverge_opp (key M h2 h3).2.1⟩
  obtain ⟨M, hM1, hM0⟩ := exists_sequence hν0 hν1
  refine ⟨(key _ hM1 hM0).1, fun M h2 h3 => ⟨rootsConverge_opp (key M h2 h3).2.1, ?_⟩, full, ?_⟩
  · obtain ⟨S, hS'⟩ := (key M h2 h3).2.2
    exact ⟨S, stringsCover_opp hS'⟩
  have e1 : (fun j : {j // Listed (1-α) j} => lenR α j) = fun j : {j // Listed (1-α) j} => (entry (1-α) j).u :=
    funext fun j => ite_eq_right (not_le.2 h1)
  rw [e1] at full ⊢
  exact strings_plane (dens_list h3 h4 (hS (-b) z)).1 full

#print axioms theorem_A_easyPlane
#print axioms theorem_A_easyPlane_large
end XXZ.AnnalsGibbs.TBA.Main
end
