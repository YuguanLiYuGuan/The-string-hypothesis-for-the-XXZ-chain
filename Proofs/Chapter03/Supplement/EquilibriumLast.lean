import AFRProduct
import AnnalsGibbs.ClaudeTBAElimP
import AnnalsGibbs.ClaudeTBARes5

/-! Annals 2ceadfc, 04_inversion.tex:263–273. State the two estimates
at the reduced denominator s with the same constants. -/

noncomputable section
open MeasureTheory Set
open scoped Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang _root_.XXZ.AnnalsGibbs.TBA.Inv
open Inversion.Reorder.Fusion.Selection (Frame)
open Inversion.Reorder.Fusion

private theorem rate_le {C D γ δ : ℝ} (hC : 0 < C) (hD : C ≤ D) (hd : δ ≤ γ) (L : ℕ) :
    ENNReal.ofReal (C * Real.exp (-(γ * L))) ≤ ENNReal.ofReal (D * Real.exp (-(δ * L))) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul hD
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))))
    (Real.exp_pos _).le (hC.le.trans hD))

/-- For α = p/s in lowest terms the last row exists. Both estimates
hold on any compact subset of the indicated region |Im ζ| < π/s with Re ζ ≠ 0. -/
theorem mean_sup_last_row (per : Bool) (a g : ℝ) {ε : ℝ} (hε : 0 < ε) (β : ℝ)
    {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {p s : ℕ} (hs : 0 < s)
    (hc : p.Coprime s) (hα : α = p / s)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π / s) {0}) :
    ∃ J, Complete α J ∧ dimR α J = s ∧ ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ,
      ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β →
        (∫⁻ i, (⨆ ζ : K, ‖pD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I)
            (π*α) (Ang.phD α J) s L (f L i) ζ - 1‖ₑ) ∂gibbs per (π*α) a g V b L ≤
          ENNReal.ofReal (C * Real.exp (-(γ * L)))) ∧
        (∫⁻ i, (⨆ ζ : K, ‖cD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I)
            (π*α) (Ang.phD α J) s L (f L i) ζ‖ₑ) ∂gibbs per (π*α) a g V b L ≤
          ENNReal.ofReal (C * Real.exp (-(γ * L)))) := by
  obtain ⟨J,hJ⟩ := Plane.exists_complete p s hs hα h0 h1
  have hdim : dimR α J = s := by
    subst α
    exact Plane.dim_last hs hc hJ.isLen
  have hU : K ⊆ offLines (π * (row α J).c) {0} := by rwa [Res.last_width hJ, hdim]
  obtain ⟨C,γ,hC,hγ,N,hP⟩ := mean_sup_plane per a g hε β hK h0 h1
    (j := J) (by exact_mod_cast hJ.isLen.one_le) hJ.isLen.eq_len.le hU
  obtain ⟨D,δ,hD,hδ,R,hF⟩ := mean_sup_cstar per a g hε β hK h0 h1 hJ hU
  rw [hdim] at hP hF
  refine ⟨J,hJ,hdim,max C D,min γ δ,hC.trans_le (le_max_left _ _),lt_min hγ hδ,
    max N R,fun m V f _ h L hL h₁ h₂ b hb => ?_⟩
  exact ⟨(hP m V f h L ((le_max_left _ _).trans hL) h₁ h₂ b hb).trans
      (rate_le hC (le_max_left _ _) (min_le_left _ _) L),
    (hF m V f h L ((le_max_right _ _).trans hL) h₁ h₂ b hb).trans
      (rate_le hD (le_max_right _ _) (min_le_right _ _) L)⟩

#print axioms mean_sup_last_row
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
