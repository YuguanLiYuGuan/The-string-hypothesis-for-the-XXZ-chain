import AFRUOpenPlane
import AFRUCycle

/-! Proposition 3.6 in every easy plane row, for the open chain. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 350000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Coeff Fixed periodic_levels open_levels)
open Step61.Site.Fusion.Spin.MetricForm
open Product.PassNorm Product.ScalarQuotient
open StringsIX.Resonance.Opp.General (stripProduct strip_off)
open Twisted

variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
  {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2)


include hε h0 h1 hK in
theorem mean_sup_ends_plane {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint false L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L
          (f L i) ζ - 1‖ₑ) ∂gibbs false (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  by_cases hn : Real.sin ((dimR α j:ℝ)*(π*α)) = 0
  · obtain ⟨p,hp⟩ := Real.sin_eq_zero_iff.mp hn
    have hpos : 0 ≤ (p:ℝ) := nonneg_of_mul_nonneg_left
      (hp.symm ▸ (show 0 ≤ (dimR α j:ℝ)*(π*α) by positivity)) Real.pi_pos
    have hcyc : (dimR α j:ℝ)*(π*α) = (p.toNat:ℝ)*π := by
      have hnp : 0 ≤ p := by exact_mod_cast hpos
      rw [← hp,← Int.cast_natCast,Int.toNat_of_nonneg hnp]
    obtain ⟨A,hA,ha⟩ := cycle_comparison β hK h0 h1 hj hj2 hcyc hKU
    obtain ⟨C,γ,hC,hγ,N,h⟩ := mean_sup_ends_short hε β hK h0 h1 hj hj2 hcyc hKU
    refine ⟨A*C,γ,mul_pos hA hC,hγ,N,fun a g h₁ h₂ m V f _ hf L hL hm hm' b hb => ?_⟩
    rw [mul_assoc]
    exact mean_sup_le_of_norm
      (F:=fun i ζ => pD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I)
        (π*α) (Ang.phD α j) (dimR α j) L (f L i) ζ - 1)
      (G:=fun i ζ => cD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I)
        (π*α) (Ang.phD α j) (dimR α j) L (f L i) ζ)
      hA.le (ha a g h₁ h₂ m V f hf L) (h a g h₁ h₂ m V f hf L hL hm hm' b hb)
  exact mean_sup_ends_ordinary hε β hK h0 h1 hj hj2 hn hKU

include hε h0 h1 hK in
theorem mean_sup_ends_cstar {J : ℕ} (hJ : Complete α J) (hKU : K ⊆ offLines (π * (row α J).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint false L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖cD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α J) (dimR α J) L (f L i) ζ‖ₑ) ∂gibbs false (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨q,hq⟩ := exists_num hJ
  have hp : (dimR α J:ℝ) * α = q := hq
  have hcyc : (dimR α J:ℝ)*(π*α) = q*π := by linear_combination π * hp
  exact mean_sup_ends_short hε β hK h0 h1 (by exact_mod_cast hJ.isLen.one_le)
    hJ.isLen.eq_len.le hcyc hKU

#print axioms mean_sup_ends_plane
#print axioms mean_sup_ends_cstar
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
