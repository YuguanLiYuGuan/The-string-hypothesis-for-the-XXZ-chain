import Bridge.SixChainIso
import Bridge.SixChainAxis
import Bridge.SixChainLarge
import Bridge.FieldZ
import AnnalsGibbs.ClaudeTBAMainI8

/-!
Corollary 1.2 (cor:fraction, 01_introduction.tex, l. 90-96) for the actual finite chains, from the chain, b and ν alone.

`Main.corollary_1_2_*` prove it from the strings of Theorem 6.2, or of Theorem 6.1 at a rational angle, for all sequences of
sectors.  These strings are supplied here by `theorem_6_isotropic`, `theorem_6_easyAxis`, `theorem_6_irrational`,
`theorem_6_rational` and, for 1/2 < α < 1, `theorem_6_irrational_large`, `theorem_6_rational_large`, with h_L = √L
(14_limits.tex, l. 12-65).

The hypotheses are J ≠ 0, a joint eigenbasis of 𝐇, N and the transfer matrices with the roots of its Baxter polynomials, the
limits p(b,z) = lim L⁻¹ log Z_L (they exist, `Lines.partZ_limit`), and p_z(b,z) = ν - 1/2 with 0 < ν ≤ 1/2.  For every 0 < ε < 1
there is c > 0 such that with probability tending to one disjoint strings contain at least (1-ε)min(N,L-N) physical roots, each at
a distance at most e^{-cL} from its ideal position: under the law conditioned on N = M_L for every sequence M_L/L → ν, and under
the full Gibbs law, with the same c.  No statement has a premise on the chain or on the infinite system.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Plane
open Gibbs.Bond (pressure)

/-! ### The strings for the sectors -/

section Conv
variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {m : ∀ n, Ω n → ℕ}
  {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {S : ∀ n ω, Choice u (m n ω)}

/-- Theorem A(ii) contains the boundary terms only through r and the set of the centres. -/
theorem cover_conv {ρ : ι → ℝ → ℝ} (e : Boundary) (J : ℝ) (neg : Bool) (M M' : ℕ → ℕ) :
    R.StringsCover P (e.conv J neg M) w u θ ρ S ↔ R.StringsCover P (e.conv J neg M') w u θ ρ S := by
  cases e <;> exact ⟨fun h => ⟨h.dev, h.rest, h.cen⟩, fun h => ⟨h.dev, h.rest, h.cen⟩⟩

theorem fixed_conv (e : Boundary) (J : ℝ) (neg : Bool) (M M' : ℕ → ℕ) :
    R.FixedTypes P (e.conv J neg M) w u θ S ↔ R.FixedTypes P (e.conv J neg M') w u θ S := by
  cases e <;> exact Iff.rfl

end Conv

/-- The strings of Theorem 6.1 for h_L = √L with exponents as in Theorem 6.2 are, for every sequence of sectors, strings as in the
input of `Main.corollary_1_2_*`. -/
theorem sector_strings {R : Regime} {J h' Δ : ℝ} {neg : Bool} {e : Boundary} {B : ∀ n, JointBasis J h' Δ e n} {b z ν : ℝ}
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E} {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ}
    {A : ∀ n, Spins (n+2) → ι → Set ℝ} {c : ι → ℝ → ℝ → ℝ} (hc : ∀ j a₁ a₂, 0 < c j a₁ a₂)
    (H : ∀ P ∈ Laws B b z ν, ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S, StrongStrings R P (e.conv J neg 0) w u θ ρ A h S ∧ FixedWith R P (e.conv J neg 0) w u θ c S)
    (M : ℕ → ℕ) (h1 : ∀ n, M n ≤ n+2) (h2 : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) :
    ∃ S, R.StringsCover (fun n => (B n).sector b z (M n)) (e.conv J neg M) w u θ ρ S ∧
      R.FixedTypes (fun n => (B n).sector b z (M n)) (e.conv J neg M) w u θ S := by
  have h3 : Tendsto (fun L : ℕ => √(L:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h4 : Tendsto (fun L : ℕ => √(L:ℝ) / L) atTop (𝓝 0) := by
    simp only [Real.sqrt_div_self]
    exact tendsto_inv_atTop_zero.comp h3
  obtain ⟨S, h5, h6⟩ := H _ (Or.inl ⟨M, h1, h2, rfl⟩) _ h3 h4
  exact ⟨S, (cover_conv e J neg _ _).1 h5.cover, (fixed_conv e J neg _ _).1 (h6.fixedTypes hc)⟩

/-! ### Corollary 1.2 -/

/-- **Corollary 1.2 for the finite chains with Δ = ±1** (01_introduction.tex, l. 90-96). -/
theorem corollary_1_2_isotropic {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary}
    (B : ∀ n, JointBasis J h' (Main.turn neg 1) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit}
    (hw : ∀ n, RootsZ 0 rational (B n) (w n)) {b : ℝ} {p : ℝ → ℝ}
    (hp : ∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg 1) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      rational.FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c) ∧
    -- the full Gibbs law
    rational.FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c := by
  obtain rfl : p = pressure b 1 := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg 1 e b z)
  obtain ⟨l₀, T₀, u1, u2, -⟩ := Main.lemma_4_1_isotropic 0
  obtain ⟨l, T, hl, hT, -, -⟩ := Main.family_line ⟨(u1 b).1, (u1 b).2.1⟩ ⟨(u2 b).1, (u2 b).2.1⟩
  have hz' := hz
  rw [show pressure b 1 = _ from funext (pressP_isotropic hl b)] at hz'
  obtain ⟨c, h1, h2⟩ := theorem_6_isotropic hl hT hJ B hw hν0 hν1 hz' fun j x => rfl
  exact Main.corollary_1_2_isotropic hl hT B (hP_isotropic hJ hl neg e) hν0 hν1 (Rows.field_nonpos hν0 hν1 hz) hz'
    (fun j x => rfl) (sector_strings h1 fun P hP h hh hh' => let ⟨S, h3, h4, _⟩ := (h2 P hP).1 h hh hh'; ⟨S, h3, h4⟩) hε hε1

/-- **Corollary 1.2 for the finite chains with the anisotropies ±Δ, Δ > 1** (01_introduction.tex, l. 90-96). -/
theorem corollary_1_2_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary}
    (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) {b : ℝ} {p : ℝ → ℝ}
    (hp : ∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg Δ) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (trigonometric Δ).FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c) ∧
    -- the full Gibbs law
    (trigonometric Δ).FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c := by
  obtain rfl : p = pressure b Δ := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg Δ e b z)
  obtain ⟨l₀, T₀, u1, u2, -⟩ := Main.lemma_4_1_easyAxis hΔ rfl 0
  obtain ⟨l, T, hl, hT, -, -⟩ := Main.family_circle hΔ rfl ⟨(u1 b).1, (u1 b).2.1⟩ ⟨(u2 b).1, (u2 b).2.1⟩
  have hz' := hz
  rw [show pressure b Δ = _ from funext (pressP_easyAxis hΔ hl b)] at hz'
  obtain ⟨c, h1, h2⟩ := theorem_6_easyAxis hΔ hl hT hJ B hw hν0 hν1 hz' fun j x => rfl
  exact Main.corollary_1_2_easyAxis hΔ hl hT B (hP_easyAxis hJ hΔ rfl hl neg e) hν0 hν1 (Rows.field_nonpos hν0 hν1 hz) hz'
    (fun j x => rfl) (sector_strings h1 fun P hP h hh hh' => let ⟨S, h3, h4, _⟩ := (h2 P hP).1 h hh hh'; ⟨S, h3, h4⟩) hε hε1

/-- **Corollary 1.2 for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2, rational or not** (01_introduction.tex,
l. 90-96), in the transformed convention.  At α = q/s in lowest terms the joint eigenbases and the Baxter polynomials are those of
the prescription 02_spectrum.tex, l. 197-211 (`FieldZ.exists_basis`). -/
theorem corollary_1_2_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary}
    (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, Roots (B n) (w n)) (hw' : ∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n))
    {b : ℝ} {p : ℝ → ℝ} (hp : ∀ z, Tendsto (fun n : ℕ =>
      Real.log (partZ J h' (Main.turn neg (Real.cos (π * α))) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) ε c) ∧
    -- the full Gibbs law
    (hyperbolic α).FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) ε c := by
  obtain rfl : p = pressure b (Real.cos (π * α)) :=
    funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e b z)
  have hS := Main.equil_lib h0 h
  have hz' := hz
  rw [FieldZ.pressure_eq h0 h hS b] at hz'
  refine Main.corollary_1_2_easyPlane h0 h hS B (hP_easyPlane hJ h0 h hS neg e) hν0 hν1 (Rows.field_nonpos hν0 hν1 hz) hz'
    ?_ hε hε1
  by_cases hi : Irrational α
  · obtain ⟨c, h1, h2⟩ := theorem_6_irrational h0 h hi hS hJ B hw hν0 hν1 hz'
    exact sector_strings h1 fun P hP h hh hh' => let ⟨S, h3, h4, _⟩ := (h2 P hP).1 h hh hh'; ⟨S, h3, h4⟩
  · obtain ⟨q, s, -, hc, hα⟩ := FieldZ.lowest_terms h0 hi
    obtain ⟨c, h1, h2⟩ := theorem_6_rational hc hα h0 h hS hJ B (hw' q s hc hα) hν0 hν1 hz'
    exact sector_strings (c := fun _ => c) (fun _ => h1) fun P hP h hh hh' =>
      let ⟨S, h3, h4, _⟩ := (h2 P hP).1 h hh hh'; ⟨S, h3, h4.fixedWith⟩

/-- **Corollary 1.2 for the finite chains with Δ = cos πα, 1/2 < α < 1, rational or not** (01_introduction.tex, l. 90-96), in the
parameters and the rapidities of the chain itself.  If 1-α = q/s in lowest terms, the roots iπ - w of the transformed chain are
those of the prescription 02_spectrum.tex, l. 197-211, at the angle 1-α (`FieldZ.exists_basis_large`). -/
theorem corollary_1_2_easyPlane_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {J h' : ℝ} (hJ : J ≠ 0) {e : Boundary}
    (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, Roots (neg := false) (α := α) (B n) (w n)) (hw' : ∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
      PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k))
    {b : ℝ} {p : ℝ → ℝ} (hp : ∀ z, Tendsto (fun n : ℕ =>
      Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c) ∧
    -- the full Gibbs law
    (hyperbolic α).FractionCovered (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  obtain rfl : p = pressure (-b) (Real.cos (π * (1-α))) := funext fun z => tendsto_nhds_unique (hp z) (by
    have h5 := partZ_limit (h := h') hJ true (Real.cos (π * (1-α))) e (-b) z
    rwa [← large_angle α, show Main.turn true (-b) = b from neg_neg b] at h5)
  have hS := Main.equil_lib h3 h4
  have hz' := hz
  rw [FieldZ.pressure_eq h3 h4 hS (-b)] at hz'
  refine Main.corollary_1_2_easyPlane_large h1 h2 hS B (hP_large hJ h1 h2 rfl hS e) hν0 hν1 (Rows.field_nonpos hν0 hν1 hz) hz'
    ?_ hε hε1
  by_cases hi : Irrational α
  · obtain ⟨c, h5, h6⟩ := theorem_6_irrational_large h1 h2 hi hS hJ B hw hν0 hν1 hz'
    exact sector_strings h5 fun P hP h hh hh' => let ⟨S, h7, h8, _⟩ := (h6 P hP).1 h hh hh'; ⟨S, h7, h8⟩
  · obtain ⟨q, s, -, hc, hα⟩ := FieldZ.lowest_terms h3 fun h5 : Irrational (1-α) => hi (by simpa using h5.natCast_sub 1)
    obtain ⟨c, h5, h6⟩ := theorem_6_rational_large hc hα h1 h2 hS hJ B (hw' q s hc hα) hν0 hν1 hz'
    exact sector_strings (c := fun _ => c) (fun _ => h5) fun P hP h hh hh' =>
      let ⟨S, h7, h8, _⟩ := (h6 P hP).1 h hh hh'; ⟨S, h7, h8.fixedWith⟩

#print axioms corollary_1_2_isotropic
#print axioms corollary_1_2_easyAxis
#print axioms corollary_1_2_easyPlane
#print axioms corollary_1_2_easyPlane_large
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
