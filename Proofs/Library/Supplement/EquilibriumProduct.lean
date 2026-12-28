import AFRSup

/-!
Annals 2ceadfc, 04_inversion.tex:262–280. Both boundary conditions.
The holomorphy and pointwise estimates are those of Bridge.StepsUnif,
Bridge.StepsNorm and Bridge.StepsNormAxis. The expectation now contains
the supremum. The anisotropy and the end parameters are fixed.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op)
open Gibbs.Bond (liftVector Interior)
open Step61.Site.Fusion.Spin.MetricForm

variable (per : Bool) (a g : ℝ) {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)

/-! ### Δ = cos πα, 0 < α ≤ 1/2 -/

section Plane
variable {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2)

include hε hK h0 h1 in
/-- Product estimate in the easy plane, in any row. -/
theorem mean_sup_plane {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L
          (f L i) ζ - 1‖ₑ) ∂gibbs per (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, hM, -, -⟩ := row_conditions h0 h1 hj hj2
  simp only [← gibbsD_cos]
  refine mean_sup_core (A := fun L N => Joint per L N (π*α) a g) (F := fun L τ ζ => pD (ends per a g) Complex.sinh Complex.cosh
    ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L τ ζ - 1) (fun L N => exists_joint per L N (π*α) a g)
    (offLines_open _ isClosed_singleton) (fun L N V f h i => ?_) (fun b K hK hKU m V f _ hF hi => ?_) hε β hK hKU
  · exact ((plane_hol _ _ _ (by omega) L (joint_diff h i)).1.sub_const 1).mono fun ζ hζ => hζ.2
  · choose q hq using fun L => (hF L).fixed
    simp only [gibbsD_cos]
    exact mean_rate_plane hq h0 h1 (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hj hj2 K hKU hK

include hε hK h0 h1 in
/-- Last row estimate for F₁ₛ / ϖ₀. -/
theorem mean_sup_cstar {J : ℕ} (hJ : Complete α J) (hKU : K ⊆ offLines (π * (row α J).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖cD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α J) (dimR α J) L (f L i) ζ‖ₑ) ∂gibbs per (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, hM, -, -⟩ := row_conditions h0 h1 (by exact_mod_cast hJ.isLen.one_le) hJ.isLen.eq_len.le
  simp only [← gibbsD_cos]
  refine mean_sup_core (A := fun L N => Joint per L N (π*α) a g) (F := cD (ends per a g) Complex.sinh Complex.cosh
    ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α J) (dimR α J)) (fun L N => exists_joint per L N (π*α) a g)
    (offLines_open _ isClosed_singleton) (fun L N V f h i => ?_) (fun b K hK hKU m V f _ hF hi => ?_) hε β hK hKU
  · exact (plane_hol _ _ _ (by omega) L (joint_diff h i)).2.mono fun ζ hζ => hζ.2
  · choose q hq using fun L => (hF L).fixed
    simp only [gibbsD_cos]
    exact (cstar_plane hq h0 h1 (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hJ hK hKU).1
end Plane

section Axis
variable {D : ℕ} (hD : 2 ≤ D)

include hε hK hD in
/-- Product estimate at the isotropic point. -/
theorem mean_sup_isotropic (hKU : K ⊆ offLines 1 {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends per a g) id (fun _ => 1) Complex.I 1 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD 1 per a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  have hz : conj (0:ℂ) = 0 ∨ conj (0:ℂ) = -0 := Or.inl (map_zero _)
  refine mean_sup_core (A := fun L N => JointZ per L N 0 1 a g) (F := fun L τ ζ => pD (ends per a g) id (fun _ => 1) Complex.I 1 0
    D L τ ζ - 1) (fun L N => exists_jointZ hz per L N 1 a g) (offLines_open _ isClosed_singleton) (fun L N V f h i => ?_)
    (fun b K hK hKU m V f _ hF hi => ?_) hε β hK hKU
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
    exact ((prodRat_hol per M L a g (h.analytic i)).congr fun ζ _ => (quot_wron_rat per M L a g (f i) ζ).1).sub_const 1
  · choose q hq using fun L => (hF L).fixed hz
    exact mean_rate_isotropic hq (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hD K hKU hK

include hε hK hD in
/-- Product estimate in the easy axis regime. -/
theorem mean_sup_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD Δ per a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  have hz : conj Complex.I = Complex.I ∨ conj Complex.I = -Complex.I := Or.inr Complex.conj_I
  refine mean_sup_core (A := fun L N => JointZ per L N Complex.I (Real.arcosh Δ) a g) (F := fun L τ ζ => pD (ends per a g)
    Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D L τ ζ - 1)
    (fun L N => exists_jointZ hz per L N (Real.arcosh Δ) a g) (offLines_open _ closed_sin) (fun L N V f h i => ?_)
    (fun b K hK hKU m V f _ hF hi => ?_) hε β hK hKU
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
    exact ((prodSin_hol per M L (Real.arcosh Δ) a g (h.analytic i)).congr fun ζ _ =>
      (quot_wron_sin per M L (Real.arcosh Δ) a g (f i) ζ).1).sub_const 1
  · choose q hq using fun L => (hF L).fixed hz
    exact mean_rate_easyAxis hq hΔ (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hD K hKU hK
end Axis

#print axioms mean_sup_plane
#print axioms mean_sup_cstar
#print axioms mean_sup_isotropic
#print axioms mean_sup_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
