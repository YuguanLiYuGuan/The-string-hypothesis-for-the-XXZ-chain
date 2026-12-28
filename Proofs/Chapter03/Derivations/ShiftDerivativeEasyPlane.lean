import AFOInsChain

/-! Lemma 3.7(ii) with the sum of the two weighted norms as printed. -/
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
open XXZ.AnnalsGibbs.TBA.Bridge.Steps
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both Aux diffF diffF_preserves atLength atLength_succ firstF prependId transport)
open AxPass

variable {Ξ : Type} [TopologicalSpace Ξ] [CompactSpace Ξ] {b z : Ξ → ℝ}
open Step61.Site.Fusion.Spin.MetricForm (Line.phase Line.anisotropy Line.point)
open Inversion.Reorder.Fusion

theorem pass_plane_sum {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ Plane.len α) (hb : Continuous b) (hz : Continuous z) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ Inv.offLines (Real.pi * (Plane.row α j).c) {0}) :
    let H : ℂ → Letter → ℂ → Matrix (Aux (Inv.dimR α j - 1)) (Aux (Inv.dimR α j - 1)) ℂ := fun ζ =>
      localF Complex.sinh (Inv.dimR α j - 1) ((Real.pi*α : ℝ) * Complex.I)
        ((ζ + (Line.phase (parityD α j) : ℂ) * Complex.I - (Inv.dimR α j : ℂ) * ((Real.pi*α : ℝ) * Complex.I))/2)
    ∃ C : ℝ, ∀ w : Ξ, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ r i i',
      let A := ((L:ℂ)⁻¹ • derR (H ζ) L r i i' - dMean (Inv.dimR α j - 2) (Real.pi*α) (parityD α j) (b w) (z w) ζ • passR (H ζ) L r 0 i i')
      freeNorm (rootAt (b w) (z w) (Real.cos (Real.pi*α))) A + freeNorm (rootAt (b w) (z w) (Real.cos (Real.pi*α))) Aᴴ ≤ C * Real.sqrt (Real.log L / L) := by
  obtain ⟨C,hC⟩ := pass_plane_fixed h0 h1 hj hj2 hb hz hK hKU
  refine ⟨2*C,fun v ζ hζ L hL r a b' => ?_⟩
  exact (hC v ζ hζ L hL r a b').cost.trans_eq (mul_assoc _ _ _).symm

theorem pass_easyAxis_sum {Δ : ℝ} (hΔ : 1 < Δ) {D : ℕ} (hD : 2 ≤ D) (hb : Continuous b) (hz : Continuous z) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ Inv.offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    let H : ℂ → Letter → ℂ → Matrix (Aux (D-1)) (Aux (D-1)) ℂ := fun ζ =>
      localF Complex.sin (D-1) (Complex.I * Real.arcosh Δ) ((ζ - (D:ℂ) * (Complex.I * Real.arcosh Δ))/2)
    ∃ C : ℝ, ∀ w : Ξ, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ r i j,
      let A := ((L:ℂ)⁻¹ • derR (H ζ) L r i j - dSin hΔ (b w) (z w) D ζ • passR (H ζ) L r 0 i j)
      freeNorm (rootAt (b w) (z w) Δ) A + freeNorm (rootAt (b w) (z w) Δ) Aᴴ ≤ C * Real.sqrt (Real.log L / L) := by
  obtain ⟨C,hC⟩ := pass_easyAxis_fixed hΔ hD hb hz hK hKU
  refine ⟨2*C,fun v ζ hζ L hL r a b' => ?_⟩
  exact (hC v ζ hζ L hL r a b').cost.trans_eq (mul_assoc _ _ _).symm

theorem pass_isotropic_sum {D : ℕ} (hD : 2 ≤ D) (hb : Continuous b) (hz : Continuous z) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ Inv.offLines 1 {0}) :
    let H : ℂ → Letter → ℂ → Matrix (Aux (D-1)) (Aux (D-1)) ℂ := fun ζ => localF id (D-1) Complex.I ((ζ - (D:ℂ)*Complex.I)/2)
    ∃ C : ℝ, ∀ w : Ξ, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ r i j,
      let A := ((L:ℂ)⁻¹ • derR (H ζ) L r i j - dRat (b w) (z w) D ζ • passR (H ζ) L r 0 i j)
      freeNorm (rootAt (b w) (z w) 1) A + freeNorm (rootAt (b w) (z w) 1) Aᴴ ≤ C * Real.sqrt (Real.log L / L) := by
  obtain ⟨C,hC⟩ := pass_isotropic_fixed hD hb hz hK hKU
  refine ⟨2*C,fun v ζ hζ L hL r a b' => ?_⟩
  exact (hC v ζ hζ L hL r a b').cost.trans_eq (mul_assoc _ _ _).symm

#print axioms pass_plane_sum
#print axioms pass_easyAxis_sum
#print axioms pass_isotropic_sum
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
end

