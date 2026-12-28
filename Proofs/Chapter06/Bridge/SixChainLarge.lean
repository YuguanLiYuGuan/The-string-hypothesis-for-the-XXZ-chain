import Bridge.SixChainFlip
import Bridge.SixChainPlane
import Bridge.SixChainRat

/-!
Theorems 6.1 and 6.2 (13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7) for the actual finite chains with Δ = cos πα,
1/2 < α < 1, in the rapidities of the chain itself.

The conjugation of 01_statement.tex, l. 32-34, gives a chain at the angle 1-α and the parameters (-b,z) with the roots iπ - w.
The strings of this chain (`Bridge.SixChainPlane`, `Bridge.SixChainRat`) are mapped to strings of the chain at α by
`Bridge.SixChainFlip`.  The lengths `lenR`, the angles `thetaR` and the densities are those of Definition 1.1 at α, and the
available positions are `posLarge`.

* `large_law`: the strings at α from those at 1-α, for one law;
* `theorem_6_irrational_large`: irrational α, every joint eigenbasis;
* `theorem_6_rational_large`: 1-α = p/s, the bases and roots of the prescription 02_spectrum.tex, l. 197-211, at the angle 1-α.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines Plane

/-! ### The types -/

section Types
variable {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1)
include h1

theorem lenR_eq (j : ℕ) : lenR α j = (entry (1-α) j).u := ite_eq_right (not_le.2 h1)

/-- The number of the member of a string at 1-α that belongs to the k-th member of a string at α. -/
def member (e : Bdry) (j : {j // Main.Listed (1-α) j}) : Fin (lenR α j) ≃ Fin (entry (1-α) j).u :=
  if e.r = 1 then finCongr (lenR_eq h1 j) else (finCongr (lenR_eq h1 j)).trans Fin.revPerm

include h2 in
theorem member_angle (e : Bdry) (j : {j // Main.Listed (1-α) j}) (k : Fin (lenR α j)) :
    ∃ l : ℤ, thetaR α j ((k:ℕ)+1) = sgn e * theta (1-α) j ((member h1 e j k : ℕ)+1) + π + l * (2 * π) := by
  have hk : (k:ℕ) < (entry (1-α) j).u := k.2.trans_eq (lenR_eq h1 j)
  have e1 : thetaR α j ((k:ℕ)+1) = theta (1-α) j ((entry (1-α) j).u + 1 - ((k:ℕ)+1)) + π := ite_eq_right (not_le.2 h1)
  rw [e1]
  rcases sgn_cases e with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩
  · have h5 : (member h1 e j k : ℕ) = k := by unfold member; rw [ite_eq_left h3]; rfl
    have h6 : 0 < 1 - α := by linarith
    have h7 : 1 - α ≤ 1/2 := by linarith
    have h8 := Ang.angle_flip (1-α) (kinds h6 h7 rfl j).1 (r := (k:ℕ)+1) (by rw [← kinds_len h6 h7 rfl j]; omega)
    rw [← kinds_len h6 h7 rfl j, ← kinds_angle h6 h7 rfl j, ← kinds_angle h6 h7 rfl j, ← AddCircle.coe_neg] at h8
    obtain ⟨l, hl⟩ := Regime.coe_eq h8
    refine ⟨-l, ?_⟩
    rw [h4, h5, Int.cast_neg, Int.cast_neg, Int.cast_one]
    linarith
  · have h5 : (member h1 e j k : ℕ) = (entry (1-α) j).u - ((k:ℕ)+1) := by
      unfold member
      rw [ite_eq_right (by rw [h3]; decide)]
      change (Fin.rev (finCongr (lenR_eq h1 j) k) : ℕ) = _
      rw [Fin.val_rev]; rfl
    refine ⟨0, ?_⟩
    rw [h4, h5, show (entry (1-α) j).u + 1 - ((k:ℕ)+1) = (entry (1-α) j).u - ((k:ℕ)+1) + 1 by omega]
    push_cast; ring
end Types

theorem even_tot {β b z : ℝ} (h0 : 0 < β) (h : β ≤ 1/2) {l T H : ℕ → ℝ → ℝ} (hS : Equil β b z l T H)
    (j : {j // Main.Listed β j}) (x : ℝ) : totP β T j (-x) = totP β T j x := by
  rw [kinds_tot h0 h rfl hS j]
  have h1 := Species.idx_mem (kinds h0 h rfl j).2
  exact TE_even (isLen_len h0 h) b z h1.1 h1.2 x

/-! ### One law -/

/-- The strings at α from those at 1-α: all assertions of Theorems 6.1 and 6.2 except the last one on the available positions. -/
theorem large_law {α b z : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {l T H : ℕ → ℝ → ℝ} (hS : Equil (1-α) b z l T H) {J h' : ℝ}
    {e : Boundary} {B : ∀ n, JointBasis J h' (Main.turn true (Real.cos (π * (1-α)))) e n}
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, Roots (B n) fun i k => mirror (w n i k))
    {P : ∀ n, Measure (Spins (n+2))} {x : ℕ → ℝ}
    {S : ∀ n i, Choice (fun j : {j // Main.Listed (1-α) j} => (entry (1-α) j).u) (e.r * (B n).minority i)}
    (h3 : StrongStrings (hyperbolic (1-α)) P (e.conv J true 0) (fun n i k => mirror (w n i k))
      (fun j : {j // Main.Listed (1-α) j} => (entry (1-α) j).u) (fun j k => theta (1-α) j k) (fun j => rhoP (1-α) z l T j)
      (fun n i j => posPlane (1-α) (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic (1-α)).Q fun k => mirror (w n i k))
        (e.r * (B n).minority i) j) x S) :
    ∃ S' : ∀ n i, Choice (fun j : {j // Main.Listed (1-α) j} => lenR α j) (e.r * (B n).minority i),
      StrongStrings (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
        (fun j k => thetaR α j k) (fun j => rhoP (1-α) z l T j)
        (fun n i j => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
        x S' ∧
      (∀ c, FixedWith (hyperbolic (1-α)) P (e.conv J true 0) (fun n i k => mirror (w n i k))
          (fun j : {j // Main.Listed (1-α) j} => (entry (1-α) j).u) (fun j k => theta (1-α) j k) c S →
        FixedWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
          (fun j => flipC (e.conv J true 0) (c j)) S') ∧
      (∀ c, ExpWith (hyperbolic (1-α)) P (e.conv J true 0) (fun n i k => mirror (w n i k))
          (fun j : {j // Main.Listed (1-α) j} => (entry (1-α) j).u) (fun j k => theta (1-α) j k) c S →
        ExpWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
          (flipC (e.conv J true 0) c) S') ∧
      ∀ j, HasDensity (hyperbolic (1-α)) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z l T j) →
        HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S' j) (rhoP (1-α) z l T j) := by
  have hρ := fun (j : {j // Main.Listed (1-α) j}) x => even_easyPlane (by linarith) (by linarith) hS j x
  choose σ hσ using fun n i => exists_pairing (hw n) 0 i
  simp only [mirror_mirror] at hσ
  have hθ := member_angle h1 h2 (e.conv J true 0)
  refine ⟨fun n i => flip (sgn (e.conv J true 0)) (member h1 (e.conv J true 0)) (σ n i) (S n i),
    flip_strong hθ hσ hρ (fun n i j x hx => ?_) h3, fun c => flip_fixed hθ hσ, fun c => flip_exp hθ hσ, fun j =>
    flip_density (hρ j) fun n i x => flip_occupied (κ := member h1 (e.conv J true 0)) (σ := σ) (S := S) j n i x⟩
  rw [posLarge_iff, show sgn (e.conv J true fun _ => (B n).M i) = sgn (e.conv J true 0) by
    unfold sgn; rw [e.conv_r, e.conv_r], sgn_mul]
  exact hx

/-! ### Theorems 6.1 and 6.2 -/

section Theorems
variable {α : ℝ} {J h' : ℝ} {e : Boundary}

theorem laws_recast (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) {b z ν : ℝ} {P : ∀ n, Measure (Spins (n+2))}
    (hP : P ∈ Laws B b z ν) : P ∈ Laws (fun n => recast (B n) (large_angle α)) (Main.turn true (-b)) z ν := by
  rw [show Main.turn true (-b) = b from neg_neg b]
  rcases hP with ⟨M, h1, h2, h3⟩ | h1
  · exact Or.inl ⟨M, h1, h2, by simp only [recast_sector]; exact h3⟩
  · exact Or.inr (by simp only [recast_gibbs]; exact h1)

/-- **Theorems 6.1 and 6.2 for the finite chains with Δ = cos πα, 1/2 < α < 1 irrational** (13b_precision.tex, l. 5-15;
13c_distinct.tex, l. 2-7), in the rapidities of the chain itself, for every joint eigenbasis with the roots of its Baxter
polynomials. -/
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
  obtain ⟨c, h5, h6⟩ := theorem_6_irrational h3 h4 hi' hS hJ (neg := true) (fun n => recast (B n) (large_angle α)) hw' hν0 hν1 hd
  refine ⟨fun j => flipC (e.conv J true 0) (c j), fun j => flipC_pos _ (h5 j), fun P hP => ⟨fun h hh hh' => ?_, fun j => ?_⟩⟩
  · obtain ⟨S, h7, h8, h9⟩ := (h6 P (laws_recast B hP)).1 h hh hh'
    obtain ⟨S', a1, a2, -, a3⟩ := large_law h1 h2 (hS (-b) z) hw' h7
    exact ⟨S', a1, a2 c h8, fun j => a3 j (h9 j)⟩
  · refine flip_density (even_tot h3 h4 (hS (-b) z) j) (fun n i x => ?_) ((h6 P (laws_recast B hP)).2 j)
    rw [posLarge_iff]
    exact Iff.of_eq (by unfold sgn; rw [e.conv_r, e.conv_r]; rfl)

/-- **Theorem 6.1 for the finite chains with Δ = cos πα, 1/2 < α < 1, 1-α = p/s, p and s coprime** (13b_precision.tex, l. 5-15),
in the rapidities of the chain itself.  The roots iπ - w of the transformed chain are those of the prescription 02_spectrum.tex,
l. 197-211, at the angle 1-α. -/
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
  obtain ⟨c, h5, h6⟩ := theorem_6_rational hps hα h3 h4 hS hJ (neg := true) (fun n => recast (B n) (large_angle α)) hw hν0 hν1 hd
  refine ⟨flipC (e.conv J true 0) c, flipC_pos _ h5, fun P hP => ⟨fun h hh hh' => ?_, fun j => ?_⟩⟩
  · obtain ⟨S, h7, h8, h9⟩ := (h6 P (laws_recast B hP)).1 h hh hh'
    obtain ⟨S', a1, -, a2, a3⟩ := large_law h1 h2 (hS (-b) z) hw' h7
    exact ⟨S', a1, a2 c h8, fun j => a3 j (h9 j)⟩
  · refine flip_density (even_tot h3 h4 (hS (-b) z) j) (fun n i x => ?_) ((h6 P (laws_recast B hP)).2 j)
    rw [posLarge_iff]
    exact Iff.of_eq (by unfold sgn; rw [e.conv_r, e.conv_r]; rfl)

end Theorems

#print axioms large_law
#print axioms theorem_6_irrational_large
#print axioms theorem_6_rational_large
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
