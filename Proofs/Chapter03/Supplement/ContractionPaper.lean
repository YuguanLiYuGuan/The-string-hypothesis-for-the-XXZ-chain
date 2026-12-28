import AFJWeights
import Bridge.StepsNormPassChain

set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1400000
noncomputable section
open Filter Matrix Real
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace XXZ.AnnalsGibbs.Product.QuotientEstimate
open ScalarQuotient Gibbs Gibbs.Bond PassNorm
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line

open TBA TBA.Bridge
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)
variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {b z : Z → ℝ}

theorem isotropic {D : ℕ} (hD : 2 ≤ D) {K : Set ℂ} (hK : IsCompact K)
    (hU : K ⊆ Inv.offLines 1 {0}) (hb : Continuous b) (hz : Continuous z) :
    Estimates (fun (t : K) u => Rational.maximum (S b z (fun _ => 1) u) (D-2)
      Complex.I (Rational.pt (D-1) (t:ℂ).re (t:ℂ).im)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  exact rational (M:=M) (Complex.continuous_re.comp continuous_subtype_val)
    (Complex.continuous_im.comp continuous_subtype_val) (fun t => (hU t.2).1)
    (fun t => (hU t.2).2) hb hz continuous_const

theorem easyAxis {Δ : ℝ} (_hΔ : 1 < Δ) {D : ℕ} (hD : 2 ≤ D) {K : Set ℂ} (hK : IsCompact K)
    (hU : K ⊆ Inv.offLines (Real.arcosh Δ) {x | Real.sin x = 0}) (hb : Continuous b) (hz : Continuous z) :
    Estimates (fun (t : K) u => ScalarQuotient.maximum (S b z (fun _ => Δ) u) (D-2)
      (Real.arcosh Δ : ℂ) (Sine.pt (D-1) (Real.arcosh Δ) (t:ℂ).re (t:ℂ).im)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  exact sine (M:=M) (a:=fun _ : K => Real.arcosh Δ) continuous_const
    (Complex.continuous_re.comp continuous_subtype_val)
    (Complex.continuous_im.comp continuous_subtype_val) (fun t => (hU t.2).1)
    (fun t => (domain_trig _ (hU t.2)).1) hb hz continuous_const

theorem easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j)
    (hj2 : (j:ℕ∞) ≤ Plane.len α) {K : Set ℂ} (hK : IsCompact K)
    (hU : K ⊆ Inv.offLines (Real.pi * (Plane.row α j).c) {0}) (hb : Continuous b) (hz : Continuous z) :
    Estimates (fun (t : K) u => ScalarQuotient.maximum (S b z (fun _ => Real.cos (Real.pi*α)) u)
      (Inv.dimR α j-2) (anisotropy (Real.pi*α))
      (point (Inv.dimR α j-1) (parityD α j) (Real.pi*α) (t:ℂ).re (t:ℂ).im)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨M,hM,hp,hd⟩ := row_conditions h0 h1 hj hj2
  rw [hM]
  exact sinh (M:=M) (ph:=parityD α j) (a:=fun _ : K => Real.pi*α) continuous_const
    (Complex.continuous_re.comp continuous_subtype_val)
    (Complex.continuous_im.comp continuous_subtype_val)
    (fun t => admissible_width (Nat.succ_pos M) hp hd (hU t.2).1)
    (fun t => (hU t.2).2) hb hz continuous_const

#print axioms isotropic
#print axioms easyAxis
#print axioms easyPlane
end XXZ.AnnalsGibbs.Product.QuotientEstimate
end
