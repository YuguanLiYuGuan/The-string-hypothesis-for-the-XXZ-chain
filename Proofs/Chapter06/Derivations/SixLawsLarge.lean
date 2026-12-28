import AFOSixLawsPlane
import Bridge.SixChainLarge

/-! Section 6.3 for angles above 1/2. The transformations of the root
coordinates, law and positions are those of Bridge.SixChainLarge. -/
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
open Main Lines Plane

section Theorems
variable {α : ℝ} {J h' : ℝ} {e : Boundary}

theorem theorem_6_irrational_large (h1 : 1/2 < α) (h2 : α < 1) (hi : Irrational α) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z)) (hJ : J ≠ 0) (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, Roots (neg := false) (α := α) (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) :
    ∃ c : {j // Main.Listed (1-α) j} → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B b z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed (1-α) j} => lenR α j) (e.r * (B n).minority i),
          StrongStrings (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
            (fun j k => thetaR α j k) (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j)
            (fun n i j => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
              (e.r * (B n).minority i) j) h S ∧
          FixedWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
            (fun j k => thetaR α j k) c S ∧
          ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j)) ∧
      ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
        (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
        (totP (1-α) (T (-b) z) j) := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  have hi' : Irrational (1-α) := by simpa using hi.natCast_sub 1
  have hw' : ∀ n, Roots (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k) :=
    fun n i => (line_mirror (B n) i).1 (hw n i)
  obtain ⟨c, h5, h6⟩ := AF.theorem_6_irrational h3 h4 hi' hS hJ (neg := true) (fun n => recast (B n) (large_angle α)) hw' hν0 hν1 hd
  refine ⟨fun j => flipC (e.conv J true 0) (c j), fun j => flipC_pos _ (h5 j), fun P hP => ⟨fun h hh hh' => ?_, fun j => ?_⟩⟩
  · obtain ⟨S, h7, h8, h9⟩ := (h6 P (laws_recast B hP)).1 h hh hh'
    obtain ⟨S', a1, a2, -, a3⟩ := large_law h1 h2 (hS (-b) z) hw' h7
    exact ⟨S', a1, a2 c h8, fun j => a3 j (h9 j)⟩
  · refine flip_density (even_tot h3 h4 (hS (-b) z) j) (fun n i x => ?_) ((h6 P (laws_recast B hP)).2 j)
    rw [posLarge_iff]
    exact Iff.of_eq (by unfold sgn; rw [e.conv_r, e.conv_r]; rfl)


theorem theorem_6_rational_large {p s : ℕ} (hps : p.Coprime s) (hα : 1 - α = p / s) (h1 : 1/2 < α) (h2 : α < 1)
    {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z)) (hJ : J ≠ 0)
    (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, PresetRoots p s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) :
    ∃ c : ℝ → ℝ → ℝ, (∀ a₁ a₂, 0 < c a₁ a₂) ∧ ∀ P ∈ Laws B b z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed (1-α) j} => lenR α j) (e.r * (B n).minority i),
          StrongStrings (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
            (fun j k => thetaR α j k) (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j)
            (fun n i j => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
              (e.r * (B n).minority i) j) h S ∧
          ExpWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
            (fun j k => thetaR α j k) c S ∧
          ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j)) ∧
      ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
        (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
        (totP (1-α) (T (-b) z) j) := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by rw [h, Nat.cast_zero, div_zero] at hα; linarith
  have hw' : ∀ n, Roots (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k) := fun n =>
    Rule.Admits.roots (R := presetRule p hs (Lines.sinh_ne h3 (by linarith)) Rel.rellich_sector) (hw n)
  obtain ⟨c, h5, h6⟩ := AF.theorem_6_rational hps hα h3 h4 hS hJ (neg := true) (fun n => recast (B n) (large_angle α)) hw hν0 hν1 hd
  refine ⟨flipC (e.conv J true 0) c, flipC_pos _ h5, fun P hP => ⟨fun h hh hh' => ?_, fun j => ?_⟩⟩
  · obtain ⟨S, h7, h8, h9⟩ := (h6 P (laws_recast B hP)).1 h hh hh'
    obtain ⟨S', a1, -, a2, a3⟩ := large_law h1 h2 (hS (-b) z) hw' h7
    exact ⟨S', a1, a2 c h8, fun j => a3 j (h9 j)⟩
  · refine flip_density (even_tot h3 h4 (hS (-b) z) j) (fun n i x => ?_) ((h6 P (laws_recast B hP)).2 j)
    rw [posLarge_iff]
    exact Iff.of_eq (by unfold sgn; rw [e.conv_r, e.conv_r]; rfl)

end Theorems

#print axioms AF.theorem_6_irrational_large
#print axioms AF.theorem_6_rational_large
end XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
end
