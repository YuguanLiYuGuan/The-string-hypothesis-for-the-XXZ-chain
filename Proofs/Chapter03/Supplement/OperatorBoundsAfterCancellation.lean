import AFNMatrixPlane
import AFNMatrixAxis

set_option maxHeartbeats 950000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale scale_cast)
open AxPass (localF scalarF passR ringR ringCost lOpen rOpen)

namespace CompactSplit


/-- One bound for the two matrices after cancellation of the poles.
    The compact set K uses the coordinate x + i y before the phase shift. -/
def OperatorBound (β : ℝ) (K : Set ℂ) (s c : ℂ → ℂ) (η : ℂ) (t φ : ℝ) (D : ℕ)
    (J : Bool → ℝ → ℝ → ∀ L N, Frame L N → Values L N → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (per : Bool) (a g : ℝ), Allowed per β a g → ∀ L,
    (∃ (V : ∀ N, Frame L N) (f : ∀ N, Values L N), ∀ N, J per a g L N (V N) (f N)) ∧
    (∀ (V : ∀ N, Frame L N) (f : ∀ N, Values L N), (∀ N, J per a g L N (V N) (f N)) →
     ∀ ζ ∈ K,
       let e := ends per a g
       let w := shiftD t φ D ζ
       let A := fun N i => fusedT e s c t L (f N i) 0 D
       let B := fun N i => fusedT e s c t L (f N i) 1 (D+1)
       let h := e.h s c η L 0 w * e.h s c η L D w
       let n := ((e.r * L : ℕ) : ℂ)
       let u := fun N i => A N i w * deriv (B N i) w / h / n
       let v := fun N i => deriv (A N i) w * B N i w / h / n
       (∃! X : Product.Physical L, HasEigen V u X) ∧
       (∃! Y : Product.Physical L, HasEigen V v Y) ∧
       ∀ X Y : Product.Physical L, HasEigen V u X → HasEigen V v Y → ‖X‖ ≤ C ∧ ‖Y‖ ≤ C)

private theorem le_common (C : Bool → ℝ) (per : Bool) : C per ≤ |C false| + |C true| + 1 := by
  cases per <;> linarith [le_abs_self (C false), le_abs_self (C true), abs_nonneg (C true), abs_nonneg (C false)]

theorem operator_isotropic (β : ℝ) {D : ℕ} (hD : 2 ≤ D)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines 1 {0}) :
    OperatorBound β K id (fun _ => 1) Complex.I 1 0 D
      (fun per a g L N => JointZ per L N 0 1 a g) := by
  choose C hC using fun per => norm_matrix_isotropic per β hD hK hKU
  refine ⟨|C false| + |C true| + 1, by positivity, ?_⟩
  intro per a g ha L
  constructor
  · choose V f h using fun N => exists_jointZ (z:=0) (Or.inl (map_zero _)) per L N 1 a g
    exact ⟨V, f, h⟩
  intro V f h ζ hζ
  choose q hq using fun N => (h N).fixed (Or.inl (map_zero _))
  refine ⟨exists_matrix V _, exists_matrix V _, fun X Y hx hy => ?_⟩
  have he := hC per a g ha ζ hζ L V f q hq X Y hx hy
  exact ⟨he.1.trans (le_common C per), he.2.trans (le_common C per)⟩

#print axioms operator_isotropic

theorem operator_easyAxis (β : ℝ) {Δ : ℝ} (hΔ : 1 < Δ) {D : ℕ} (hD : 2 ≤ D)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    OperatorBound β K Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D
      (fun per a g L N => JointZ per L N Complex.I (Real.arcosh Δ) a g) := by
  choose C hC using fun per => norm_matrix_easyAxis per β hΔ hD hK hKU
  refine ⟨|C false| + |C true| + 1, by positivity, ?_⟩
  intro per a g ha L
  constructor
  · choose V f h using fun N => exists_jointZ (z:=Complex.I) (Or.inr Complex.conj_I) per L N (Real.arcosh Δ) a g
    exact ⟨V, f, h⟩
  intro V f h ζ hζ
  choose q hq using fun N => (h N).fixed (Or.inr Complex.conj_I)
  refine ⟨exists_matrix V _, exists_matrix V _, fun X Y hx hy => ?_⟩
  have he := hC per a g ha ζ hζ L V f q hq X Y hx hy
  exact ⟨he.1.trans (le_common C per), he.2.trans (le_common C per)⟩

#print axioms operator_easyAxis

theorem operator_plane (β : ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π * (Plane.row α j).c) {0}) :
    OperatorBound β K Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j)
      (fun per a g L N => Joint per L N (π*α) a g) := by
  choose C hC using fun per => norm_matrix_plane h0 h1 hj hj2 per β hK hKU
  refine ⟨|C false| + |C true| + 1, by positivity, ?_⟩
  intro per a g ha L
  constructor
  · choose V f h using fun N => exists_joint per L N (π*α) a g
    exact ⟨V, f, h⟩
  intro V f h ζ hζ
  choose q hq using fun N => (h N).fixed
  refine ⟨exists_matrix V _, exists_matrix V _, fun X Y hx hy => ?_⟩
  have he := hC per a g ha ζ hζ L V f q hq X Y hx hy
  exact ⟨he.1.trans (le_common C per), he.2.trans (le_common C per)⟩

#print axioms operator_plane

/-- A single box contains both coordinates of any compact set of open-chain parameters.
    No restriction is imposed on the periodic twist. -/
theorem compact_allowed {E : Set (ℝ × ℝ)} (h : IsCompact E) :
    ∃ β : ℝ, ∀ per a g, (per = false → (a,g) ∈ E) → Allowed per β a g := by
  obtain ⟨A, hA⟩ := h.exists_bound_of_continuousOn (continuous_fst.continuousOn)
  obtain ⟨B, hB⟩ := h.exists_bound_of_continuousOn (continuous_snd.continuousOn)
  refine ⟨max A B, fun per a g hm hp => ?_⟩
  have ha := hA (a,g) (hm hp)
  have hg := hB (a,g) (hm hp)
  simp only [Real.norm_eq_abs] at ha hg
  exact ⟨ha.trans (le_max_left _ _), hg.trans (le_max_right _ _)⟩

/-- Wherever the selected eigenvalue is nonzero, multiplying its normalized logarithmic
    derivative by pD gives precisely the eigenvalue of the corresponding matrix. -/
theorem cancel_pD (e : Lim.Ends) (s c : ℂ → ℂ) (η : ℂ) (t φ : ℝ)
    (D L : ℕ) (τ : ℂ → ℂ) (ζ : ℂ) :
    let A := fusedT e s c t L τ 0 D
    let B := fusedT e s c t L τ 1 (D+1)
    let w := shiftD t φ D ζ
    let h := e.h s c η L 0 w * e.h s c η L D w
    let n := ((e.r * L : ℕ) : ℂ)
    let p := pD e s c η t φ D L τ ζ
    (B w ≠ 0 → p * (deriv (fun z => B (shiftD t φ D z)) ζ / (n * B w)) =
      A w * deriv B w / h / n) ∧
    (A w ≠ 0 → p * (deriv (fun z => A (shiftD t φ D z)) ζ / (n * A w)) =
      deriv A w * B w / h / n) := by
  intro A B w h n p
  have hp : p = A w * B w / h := rfl
  rw [hp,deriv_shiftD,deriv_shiftD]
  constructor
  · intro hb
    field_simp
    rfl
  · intro ha
    field_simp
    rfl

#print axioms compact_allowed
#print axioms cancel_pD
end CompactSplit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
