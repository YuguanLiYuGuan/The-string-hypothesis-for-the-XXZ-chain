import ReadLine

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.Reading
open Main Lim Main.Regime
open scoped Real

variable {J h : ℝ} {neg : Bool} {e : Boundary}
    {ι : Type*} {len : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ}
    {A : ∀ n, Spins (n+2) → ι → Set ℝ} {hL : ℕ → ℝ}
    {P : ∀ n, MeasureTheory.Measure (Spins (n+2))}

theorem actual_plane {α : ℝ} {negH : Bool}
    {B : ∀ n, JointBasis J h (Main.turn neg (Real.cos (π * α))) e n}
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    {S : ∀ n i, Choice len (e.r * (B n).minority i)}
    (hw : ∀ n, Lines.Roots (B n) (w n))
    (H : DeterministicStrings (hyperbolic α) P (e.conv J negH 0) w len θ ρ A hL S)
    (n : ℕ) (i : Spins (n+2)) :
    (∑ s, len ((S n i).typ s)) ≤ (B n).minority i := by
  cases e with
  | twisted φ =>
    apply upper (M := fun n i => (B n).minority i) H _ n i
    intro h2
    exact ((by decide : (1:ℕ) ≠ 2) h2).elim
  | fields gm gp =>
    apply upper (M := fun n i => (B n).minority i) H _ n i
    intro _ n i
    exact line_split (α := α) (hw n i)

/-- For angles above π/2 the original roots have no sign change, whereas
the centres use the reflected regime. This instance uses exactly that convention. -/
theorem actual_plane_large {α : ℝ}
    {B : ∀ n, JointBasis J h (Real.cos (π * α)) e n}
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    {S : ∀ n i, Choice len (e.r * (B n).minority i)}
    (hw : ∀ n, Lines.Roots (α := α) (neg := false) (B n) (w n))
    (H : DeterministicStrings (hyperbolic α) P (e.conv J true 0) w len θ ρ A hL S)
    (n : ℕ) (i : Spins (n+2)) :
    (∑ s, len ((S n i).typ s)) ≤ (B n).minority i :=
  actual_plane (α := α) (neg := false) (negH := true) (B := B) hw H n i

#print axioms actual_plane_large
#print axioms actual_plane

theorem actual_axis {Δ : ℝ}
    {B : ∀ n, JointBasis J h (Main.turn neg Δ) e n}
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    {S : ∀ n i, Choice len (e.r * (B n).minority i)}
    (hw : ∀ n, LinesAxis.RootsZ Complex.I (trigonometric Δ) (B n) (w n))
    (H : DeterministicStrings (trigonometric Δ) P (e.conv J neg 0) w len θ ρ A hL S)
    (n : ℕ) (i : Spins (n+2)) :
    (∑ s, len ((S n i).typ s)) ≤ (B n).minority i := by
  cases e with
  | twisted φ =>
    apply upper (M := fun n i => (B n).minority i) H _ n i
    intro h2
    exact ((by decide : (1:ℕ) ≠ 2) h2).elim
  | fields gm gp =>
    apply upper (M := fun n i => (B n).minority i) H _ n i
    intro _ n i
    exact line_split_axis (Δ := Δ) (hw n i)

#print axioms actual_axis

theorem actual_rational 
    {B : ∀ n, JointBasis J h (Main.turn neg 1) e n}
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit}
    {S : ∀ n i, Choice len (e.r * (B n).minority i)}
    (hw : ∀ n, LinesAxis.RootsZ 0 rational (B n) (w n))
    (H : DeterministicStrings rational P (e.conv J neg 0) w len θ ρ A hL S)
    (n : ℕ) (i : Spins (n+2)) :
    (∑ s, len ((S n i).typ s)) ≤ (B n).minority i := by
  cases e with
  | twisted φ =>
    apply upper (M := fun n i => (B n).minority i) H _ n i
    intro h2
    exact ((by decide : (1:ℕ) ≠ 2) h2).elim
  | fields gm gp =>
    apply upper (M := fun n i => (B n).minority i) H _ n i
    intro _ n i
    exact line_split_rat (hw n i)

#print axioms actual_rational

end XXZ.AnnalsGibbs.TBA.Bridge.Six.Reading
end
