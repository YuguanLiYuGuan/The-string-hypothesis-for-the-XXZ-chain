import Bridge.Rational
import Bridge.LinesAxisThm

/-!
Theorem A(i), (ii) (thm:main, 01_statement.tex, l. 122-143) from the chain, b and ν alone.

In `Bridge.LinesThm`, `Bridge.Rational` and `Bridge.LinesAxisThm` the field z is the point where the function P of the integral
equations has the derivative ν - 1/2, and l, T, H are solutions for all b, z.  Here the pressure is that of the chain, as in the
paper: the limits p(b,z) = lim L⁻¹ log Z_L exist for all real z, and for every 0 < ν ≤ 1/2 there is exactly one z ≤ 0 with
p_z(b,z) = ν - 1/2.  At this z the integral equations have a solution, and for every solution l, T, H the assertions (i), (ii) of
Theorem A hold with its densities.  The conclusions are word for word those of the theorems in the three files.

The anisotropy, J ≠ 0, h, the twist or the two end fields (`Main.Boundary`) and b are arbitrary and fixed.  The joint eigenbases
B and the roots w of the Baxter polynomials are those of Section 2: every joint eigenbasis of 𝐇, N and the transfer matrices with
the roots of its real Baxter polynomials (`Roots`, `RootsZ`), and at rational angles in addition the prescription of
02_spectrum.tex, l. 197-211 (`PresetRoots`).

* `theorem_A`: the anisotropies ±cos πα, 0 < α ≤ 1/2, rational or not, in the transformed convention;
* `theorem_A_large`: Δ = cos πα, 1/2 < α < 1, rational or not, in the parameters and the rapidities of the chain itself;
* `exists_basis`, `exists_basis_large`: for every chain there are such bases and roots;
* `theorem_A_isotropic`, `theorem_A_easyAxis`: Δ = ±1, and ±Δ with Δ > 1.

No statement of this file has a premise on the chain or on the infinite system.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Matrix

namespace XXZ.AnnalsGibbs.TBA.Bridge.FieldZ
open Main Lines
open Gibbs.Bond (pressure)

/-! ### Rational angles in lowest terms -/

/-- A positive number that is not irrational is a quotient of coprime natural numbers. -/
theorem lowest_terms {α : ℝ} (h0 : 0 < α) (hi : ¬ Irrational α) : ∃ q s : ℕ, 0 < s ∧ q.Coprime s ∧ α = q / s := by
  obtain ⟨r, rfl⟩ := not_not.1 hi
  have h1 : 0 < r := by exact_mod_cast h0
  refine ⟨r.num.natAbs, r.den, r.den_pos, r.reduced, ?_⟩
  rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 h1)]
  exact Rat.cast_def r

/-- The numerator and the denominator in lowest terms are unique. -/
theorem lowest_unique {α : ℝ} (h0 : 0 < α) {q s q' s' : ℕ} (h : q.Coprime s) (hα : α = q / s) (h' : q'.Coprime s')
    (hα' : α = q' / s') : q' = q ∧ s' = s := by
  have pos : ∀ {q s : ℕ}, α = q / s → 0 < s := fun {q s} e => Nat.pos_of_ne_zero fun e0 => by
    rw [e, e0, Nat.cast_zero, div_zero] at h0
    exact lt_irrefl _ h0
  have e1 : ((q' : ℤ) : ℚ) / ((s' : ℤ) : ℚ) = ((q : ℤ) : ℚ) / ((s : ℤ) : ℚ) := by
    refine Rat.cast_injective (α := ℝ) ?_
    push_cast
    exact hα'.symm.trans hα
  have e3 := Rat.div_int_inj (Int.natCast_pos.2 (pos hα')) (Int.natCast_pos.2 (pos hα)) (by simpa using h') (by simpa using h) e1
  exact ⟨by exact_mod_cast e3.1, by exact_mod_cast e3.2⟩

/-- A quotient of natural numbers is not irrational. -/
theorem not_irrational {α : ℝ} {q s : ℕ} (e : α = q / s) : ¬ Irrational α := by
  rw [e, show (q:ℝ) / s = ((q / s : ℚ) : ℝ) by push_cast; rfl]
  exact Rat.not_irrational _

/-! ### |Δ| < 1 -/

section Plane
variable {α : ℝ}

/-- A solution of (4.22) at one point (b,z) is a member of a family of solutions for all b, z. -/
theorem family (h0 : 0 < α) (h : α ≤ 1/2) {b z : ℝ} {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) :
    ∃ l' T' H' : ℝ → ℝ → ℕ → ℝ → ℝ, (∀ b z, Equil α b z (l' b z) (T' b z) (H' b z)) ∧ l' b z = l ∧ T' b z = T ∧ H' b z = H := by
  obtain ⟨F, h1, h2⟩ := Main.through (P := fun b z (y : (ℕ → ℝ → ℝ) × (ℕ → ℝ → ℝ) × (ℕ → ℝ → ℝ)) => Equil α b z y.1 y.2.1 y.2.2)
    (fun b z => ⟨(_, _, _), Main.equil_lib h0 h b z⟩) (y := (l, T, H)) hS
  exact ⟨fun b z => (F b z).1, fun b z => (F b z).2.1, fun b z => (F b z).2.2, h1, congrArg Prod.fst h2,
    congrArg (fun y => y.2.1) h2, congrArg (fun y => y.2.2) h2⟩

/-- The pressure of the chain is the function P of (4.27) for every family of solutions of (4.22). -/
theorem pressure_eq (h0 : 0 < α) (h : α ≤ 1/2) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    (b : ℝ) : pressure b (Real.cos (π * α)) = fun z => pressP α b z (l b z) :=
  funext fun z => (pressure_easyPlane h0 h b z).trans (pressP_eq h0 h (hS b z)).symm

/-- **Theorem A(i), (ii) for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2, rational or not, from the chain, b and
ν alone** (01_statement.tex, l. 122-143), without a premise.  p(b,z) = lim L⁻¹ log Z_L exists for all z, and for every
0 < ν ≤ 1/2 there is exactly one z ≤ 0 with p_z(b,z) = ν - 1/2.  At this z the equations (4.22) have a solution.  For every
solution l, T, H one has p = P, (4.27), and for all joint eigenbases ψ_i with the roots w_i of the Baxter polynomials (`Roots`),
at α = q/s in lowest terms for those of the prescription 02_spectrum.tex, l. 197-211 (`PresetRoots`): Σ_j u_j∫ρ_j = ν, the
convergence (1.6), and the strings with their centres, under the law conditioned on N = M_L for every sequence M_L/L → ν, and
under the full Gibbs law. -/
theorem theorem_A (h0 : 0 < α) (h : α ≤ 1/2) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
      (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (turn neg (Real.cos (π * α))) e (turn neg b) z n) / (n+2 : ℕ)) atTop
        (𝓝 (p z))) ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧
        ∀ z, HasDerivAt p (ν - 1/2) z →
          (∃ l T H, Equil α b z l T H) ∧
          ∀ l T H : ℕ → ℝ → ℝ, Equil α b z l T H → p z = pressP α b z l ∧
            ∀ (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
              (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
              HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, rhoP α z l T j x) ν ∧
              -- the law conditioned on N = M_L
              (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
                (hyperbolic α).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                  ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
                    fun j => rhoP α z l T j) ∧
                ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                  (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z l T j) S) ∧
              -- the full Gibbs law
              (hyperbolic α).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
                  fun j => rhoP α z l T j) ∧
              ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z l T j) S := by
  refine ⟨pressure b (Real.cos (π * α)), fun z => partZ_limit hJ neg _ e b z, fun ν hν0 hν1 => ⟨?_, fun z hz =>
    ⟨⟨_, _, _, Main.equil_lib h0 h b z⟩, fun l T H hS =>
      ⟨(pressure_easyPlane h0 h b z).trans (pressP_eq h0 h hS).symm, fun B w hw hp => ?_⟩⟩⟩⟩
  · rw [pressure_eq h0 h (Main.equil_lib h0 h) b]
    exact Main.field_easyPlane h0 h (Main.equil_lib h0 h) b hν0 hν1
  · obtain ⟨l', T', H', hF, rfl, rfl, rfl⟩ := family h0 h hS
    rw [pressure_eq h0 h hF b] at hz
    by_cases hi : Irrational α
    · exact theorem_A_irrational h0 h hi hF hJ B hw hν0 hν1 hz
    · obtain ⟨q, s, -, hc, hα⟩ := lowest_terms h0 hi
      exact Rational.theorem_A hc hα h0 h hF hJ B (hp q s hc hα) hν0 hν1 hz

/-- **For every chain there are bases and roots as in `theorem_A`**, for all lengths. -/
theorem exists_basis (h0 : 0 < α) (h1 : α < 1) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) :
    ∃ (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
      (∀ n, Roots (B n) (w n)) ∧ ∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n) := by
  by_cases hi : Irrational α
  · obtain ⟨B, w, hw⟩ := Lines.exists_roots hJ h' h0 h1 neg e
    exact ⟨B, w, hw, fun q s _ e1 => (not_irrational e1 hi).elim⟩
  · obtain ⟨q, s, hs, hc, hα⟩ := lowest_terms h0 hi
    obtain ⟨B, w, hw⟩ := Rational.exists_basis hJ h' h0 h1 neg e q hs
    refine ⟨B, w, fun n => (hw n).2, fun q' s' hc' hα' n => ?_⟩
    obtain ⟨rfl, rfl⟩ := lowest_unique h0 hc hα hc' hα'
    exact (hw n).1

/-- **Theorem A(i), (ii) for the finite chains with Δ = cos πα, 1/2 < α < 1, rational or not, from the chain, b and ν alone**
(01_statement.tex, l. 32-38, 103-106 and 122-143), without a premise, in the parameters b, z and the rapidities of the chain
itself.  p(b,z) = lim L⁻¹ log Z_L exists for all z, and for every 0 < ν ≤ 1/2 there is exactly one z ≤ 0 with
p_z(b,z) = ν - 1/2.  At this z the equations (4.22) have a solution at the angle 1-α and the parameters (-b,z).  For every
solution l, T, H one has p(b,z) = P(1-α,-b,z), and the assertions are those of `theorem_A` for the types, the angles and the
densities of Definition 1.1 at α, and for all joint eigenbases with the roots w_i of the Baxter polynomials; if 1-α = q/s in
lowest terms, the roots iπ - w_i of the transformed chain are those of the prescription 02_spectrum.tex, l. 197-211, at the angle
1-α. -/
theorem theorem_A_large (h1 : 1/2 < α) (h2 : α < 1) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
      (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧
        ∀ z, HasDerivAt p (ν - 1/2) z →
          (∃ l T H, Equil (1-α) (-b) z l T H) ∧
          ∀ l T H : ℕ → ℝ → ℝ, Equil (1-α) (-b) z l T H → p z = pressP (1-α) (-b) z l ∧
            ∀ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
              (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
              (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
                PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) →
              HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, rhoP (1-α) z l T j x) ν ∧
              -- the law conditioned on N = M_L
              (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
                (hyperbolic α).RootsConverge (fun n => (B n).sector b z (M n)) (e.conv J true M) w
                  ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
                    fun j => rhoP (1-α) z l T j) ∧
                ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector b z (M n)) (e.conv J true M) w
                  (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) (fun j => rhoP (1-α) z l T j) S) ∧
              -- the full Gibbs law
              (hyperbolic α).RootsConverge (fun n => (B n).gibbs b z) (e.conv J true 0) w
                ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
                  fun j => rhoP (1-α) z l T j) ∧
              ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs b z) (e.conv J true 0) w
                (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) (fun j => rhoP (1-α) z l T j) S := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  have hlim : ∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressure (-b) (Real.cos (π * (1-α))) z)) := fun z => by
    have h5 := partZ_limit (h := h') hJ true (Real.cos (π * (1-α))) e (-b) z
    rwa [← large_angle α, show turn true (-b) = b from neg_neg b] at h5
  refine ⟨pressure (-b) (Real.cos (π * (1-α))), hlim, fun ν hν0 hν1 => ⟨?_, fun z hz =>
    ⟨⟨_, _, _, Main.equil_lib h3 h4 (-b) z⟩, fun l T H hS =>
      ⟨(pressure_easyPlane h3 h4 (-b) z).trans (pressP_eq h3 h4 hS).symm, fun B w hw hp => ?_⟩⟩⟩⟩
  · rw [pressure_eq h3 h4 (Main.equil_lib h3 h4) (-b)]
    exact Main.field_easyPlane h3 h4 (Main.equil_lib h3 h4) (-b) hν0 hν1
  · obtain ⟨l', T', H', hF, rfl, rfl, rfl⟩ := family h3 h4 hS
    rw [pressure_eq h3 h4 hF (-b)] at hz
    by_cases hi : Irrational α
    · exact theorem_A_irrational_large h1 h2 hi hF hJ B hw hν0 hν1 hz
    · obtain ⟨q, s, -, hc, hα⟩ := lowest_terms h3 fun h5 : Irrational (1-α) => hi (by simpa using h5.natCast_sub 1)
      exact Rational.theorem_A_large hc hα h1 h2 hF hJ B (hp q s hc hα) hν0 hν1 hz

/-- **For every chain there are bases and roots as in `theorem_A_large`**, for all lengths. -/
theorem exists_basis_large (h0 : 0 < α) (h1 : α < 1) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (e : Boundary) :
    ∃ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
      (∀ n, Roots (neg := false) (α := α) (B n) (w n)) ∧ ∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
        PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k) := by
  by_cases hi : Irrational α
  · have hi' : Irrational (1-α) := by simpa using hi.natCast_sub 1
    obtain ⟨B, w, hw⟩ : ∃ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
      ∀ n, Roots (neg := false) (α := α) (B n) (w n) := Lines.exists_roots hJ h' h0 h1 false e
    exact ⟨B, w, hw, fun q s _ e1 => (not_irrational e1 hi').elim⟩
  · have h3 : 0 < 1 - α := by linarith
    obtain ⟨q, s, hs, hc, hα⟩ := lowest_terms h3 fun h5 : Irrational (1-α) => hi (by simpa using h5.natCast_sub 1)
    obtain ⟨B, w, hw⟩ := Rational.exists_basis_large hJ h' h0 h1 e q hs
    refine ⟨B, w, fun n => (hw n).2, fun q' s' hc' hα' n => ?_⟩
    obtain ⟨rfl, rfl⟩ := lowest_unique h3 hc hα hc' hα'
    exact (hw n).1
end Plane

/-! ### |Δ| ≥ 1 -/

section Axis
open Lim Axis Inv Seg LinesAxis

/-- **Theorem A(i), (ii) for the finite chains with Δ = ±1 from the chain, b and ν alone** (01_statement.tex, l. 122-143).
p(b,z) = lim L⁻¹ log Z_L exists for all z, and for every 0 < ν ≤ 1/2 there is exactly one z ≤ 0 with p_z(b,z) = ν - 1/2.  At this
z the equations (4.2), (4.3) have a solution in the classes of Lemma 4.1.  For every solution l, T one has p = P, (4.8), and for
all joint eigenbases ψ_i with the roots w_i of the Baxter polynomials (`RootsZ`) and ρ_j = T_j/(1+e^{l_j}): Σ_j j∫ρ_j = ν, the
convergence (1.6), and the strings with their centres, under the law conditioned on N = M_L for every sequence M_L/L → ν, and
under the full Gibbs law.  There is no premise. -/
theorem theorem_A_isotropic {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
      (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (turn neg 1) e (turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧
        ∀ z, HasDerivAt p (ν - 1/2) z →
          (∃ l T : ℕ → ℝ → ℝ, (Class44 z l ∧ Eq42 sLin 1 b l) ∧ BddRows T ∧ Eq43 sLin l T) ∧
          ∀ l T : ℕ → ℝ → ℝ, Class44 z l ∧ Eq42 sLin 1 b l → BddRows T ∧ Eq43 sLin l T → p z = pressureP sLin aLin 1 b l ∧
            ∀ (B : ∀ n, JointBasis J h' (turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
              (∀ n, RootsZ 0 rational (B n) (w n)) →
              ∀ ρ : ℕ → ℝ → ℝ, (∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) →
              HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν ∧
              -- the law conditioned on N = M_L
              (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
                rational.RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                  (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
                ∃ S, rational.StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                  (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S) ∧
              -- the full Gibbs law
              rational.RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
              ∃ S, rational.StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S := by
  have sol : ∀ z, ∃ l T : ℕ → ℝ → ℝ, (Class44 z l ∧ Eq42 sLin 1 b l) ∧ BddRows T ∧ Eq43 sLin l T := fun z => by
    obtain ⟨l, T, h1, h2, _⟩ := Main.lemma_4_1_isotropic z
    exact ⟨l b, T b, ⟨(h1 b).1, (h1 b).2.1⟩, (h2 b).1, (h2 b).2.1⟩
  refine ⟨pressure b 1, fun z => partZ_limit hJ neg 1 e b z, fun ν hν0 hν1 => ⟨?_, fun z hz =>
    ⟨sol z, fun l₀ T₀ hl₀ hT₀ => ?_⟩⟩⟩
  · obtain ⟨l₀, T₀, hl₀, hT₀⟩ := sol 0
    obtain ⟨l, T, hl, hT, -, -⟩ := Main.family_line hl₀ hT₀
    rw [show pressure b 1 = _ from funext (pressP_isotropic hl b)]
    exact (Main.field_isotropic hl hT b hν0 hν1).1
  · obtain ⟨l, T, hl, hT, rfl, rfl⟩ := Main.family_line hl₀ hT₀
    refine ⟨pressP_isotropic hl b z, fun B w hw ρ hρ => LinesAxis.theorem_A_isotropic hl hT hJ B hw hν0 hν1 ?_ hρ⟩
    rwa [show pressure b 1 = _ from funext (pressP_isotropic hl b)] at hz

/-- **Theorem A(i), (ii) for the finite chains with the anisotropies ±Δ, Δ > 1, from the chain, b and ν alone**
(01_statement.tex, l. 122-143), as `theorem_A_isotropic`, with the weight 𝗌 = sin, η = it, t = arcosh Δ, rapidities in ℂ/2πℤ and
densities on ℝ/2πℤ.  There is no premise. -/
theorem theorem_A_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
      (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (turn neg Δ) e (turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧
        ∀ z, HasDerivAt p (ν - 1/2) z →
          (∃ l T : ℕ → AddCircle (2 * π) → ℝ, (Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l) ∧
            BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T) ∧
          ∀ l T : ℕ → AddCircle (2 * π) → ℝ, Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l →
            BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T →
            p z = pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l ∧
            ∀ (B : ∀ n, JointBasis J h' (turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
              (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) →
              ∀ ρ : ℕ → AddCircle (2 * π) → ℝ, (∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) →
              HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν ∧
              -- the law conditioned on N = M_L
              (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
                (trigonometric Δ).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                  ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
                ∃ S, (trigonometric Δ).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                  (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S) ∧
              -- the full Gibbs law
              (trigonometric Δ).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
              ∃ S, (trigonometric Δ).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S := by
  have sol : ∀ z, ∃ l T : ℕ → AddCircle (2 * π) → ℝ,
      (Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l) ∧
        BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T := fun z => by
    obtain ⟨l, T, h1, h2, _⟩ := Main.lemma_4_1_easyAxis hΔ rfl z
    exact ⟨l b, T b, ⟨(h1 b).1, (h1 b).2.1⟩, (h2 b).1, (h2 b).2.1⟩
  refine ⟨pressure b Δ, fun z => partZ_limit hJ neg Δ e b z, fun ν hν0 hν1 => ⟨?_, fun z hz =>
    ⟨sol z, fun l₀ T₀ hl₀ hT₀ => ?_⟩⟩⟩
  · obtain ⟨l₀, T₀, hl₀, hT₀⟩ := sol 0
    obtain ⟨l, T, hl, hT, -, -⟩ := Main.family_circle hΔ rfl hl₀ hT₀
    rw [show pressure b Δ = _ from funext (pressP_easyAxis hΔ hl b)]
    exact (Main.field_easyAxis hΔ rfl hl hT b hν0 hν1).1
  · obtain ⟨l, T, hl, hT, rfl, rfl⟩ := Main.family_circle hΔ rfl hl₀ hT₀
    refine ⟨pressP_easyAxis hΔ hl b z, fun B w hw ρ hρ => LinesAxis.theorem_A_easyAxis hΔ hl hT hJ B hw hν0 hν1 ?_ hρ⟩
    rwa [show pressure b Δ = _ from funext (pressP_easyAxis hΔ hl b)] at hz
end Axis

#print axioms theorem_A
#print axioms exists_basis
#print axioms theorem_A_large
#print axioms exists_basis_large
#print axioms theorem_A_isotropic
#print axioms theorem_A_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.FieldZ
end
