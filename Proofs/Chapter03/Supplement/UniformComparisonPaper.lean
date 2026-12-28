import AFRUOpen
import AFRUTwistPlane
import AFRURat
import AFRUSine
import AnnalsGibbs.ClaudeTBAElimP
import AnnalsGibbs.ClaudeTBARes5

/-! Annals 2ceadfc, 04_inversion.tex:16–27 and 262–273.
For each fixed anisotropy and row, a single pair of positive constants
and a common starting length apply to every sector in the given density
window, every inverse temperature in the box, every twist or pair of
bounded real end fields, and every joint eigenbasis. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang _root_.XXZ.AnnalsGibbs.TBA.Inv
open Inversion.Reorder.Fusion.Selection (Frame)
open Inversion.Reorder.Fusion

private theorem uniform_rate_le {C D γ δ : ℝ} (hC : 0 < C) (hD : C ≤ D) (hd : δ ≤ γ) (L : ℕ) :
    ENNReal.ofReal (C * Real.exp (-(γ * L))) ≤ ENNReal.ofReal (D * Real.exp (-(δ * L))) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul hD
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))))
    (Real.exp_pos _).le (hC.le.trans hD))


section
variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
  {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {D : ℕ} (hD : 2 ≤ D)

include hε hK h0 h1 in
theorem mean_sup_uniform_plane {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ (per : Bool) (a g : ℝ), (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L
          (f L i) ζ - 1‖ₑ) ∂gibbs per (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨A,γ,hA,hγ,N,h₁⟩ := mean_sup_ends_plane hε β hK h0 h1 hj hj2 hKU
  obtain ⟨B,δ,hB,hδ,M,h₂⟩ := mean_sup_twist_plane hε β hK h0 h1 hj hj2 hKU
  refine ⟨max A B,min γ δ,hA.trans_le (le_max_left _ _),lt_min hγ hδ,
    max N M,fun per a g ha m V f _ h L hL hm hm' b hb => ?_⟩
  cases per
  · exact (h₁ a g (ha rfl).1 (ha rfl).2 m V f h L ((le_max_left _ _).trans hL) hm hm' b hb).trans
      (uniform_rate_le hA (le_max_left _ _) (min_le_left _ _) L)
  · exact (h₂ a g m V f h L ((le_max_right _ _).trans hL) hm hm' b hb).trans
      (uniform_rate_le hB (le_max_right _ _) (min_le_right _ _) L)

include hε hK h0 h1 in
theorem mean_sup_uniform_cstar {J : ℕ} (hJ : Complete α J) (hKU : K ⊆ offLines (π * (row α J).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ (per : Bool) (a g : ℝ), (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖cD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α J) (dimR α J) L (f L i) ζ‖ₑ) ∂gibbs per (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨A,γ,hA,hγ,N,h₁⟩ := mean_sup_ends_cstar hε β hK h0 h1 hJ hKU
  obtain ⟨B,δ,hB,hδ,M,h₂⟩ := mean_sup_twist_cstar hε β hK h0 h1 hJ hKU
  refine ⟨max A B,min γ δ,hA.trans_le (le_max_left _ _),lt_min hγ hδ,
    max N M,fun per a g ha m V f _ h L hL hm hm' b hb => ?_⟩
  cases per
  · exact (h₁ a g (ha rfl).1 (ha rfl).2 m V f h L ((le_max_left _ _).trans hL) hm hm' b hb).trans
      (uniform_rate_le hA (le_max_left _ _) (min_le_left _ _) L)
  · exact (h₂ a g m V f h L ((le_max_right _ _).trans hL) hm hm' b hb).trans
      (uniform_rate_le hB (le_max_right _ _) (min_le_right _ _) L)

include hε hK hD in
theorem mean_sup_uniform_isotropic (hKU : K ⊆ offLines 1 {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ (per : Bool) (a g : ℝ), (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends per a g) id (fun _ => 1) Complex.I 1 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD 1 per a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨A,γ,hA,hγ,N,h₁⟩ := mean_sup_ends_isotropic hε β hK hD hKU
  obtain ⟨B,δ,hB,hδ,M,h₂⟩ := mean_sup_twist_isotropic hε β hK hD hKU
  refine ⟨max A B,min γ δ,hA.trans_le (le_max_left _ _),lt_min hγ hδ,
    max N M,fun per a g ha m V f _ h L hL hm hm' b hb => ?_⟩
  cases per
  · exact (h₁ a g (ha rfl).1 (ha rfl).2 m V f h L ((le_max_left _ _).trans hL) hm hm' b hb).trans
      (uniform_rate_le hA (le_max_left _ _) (min_le_left _ _) L)
  · exact (h₂ a g m V f h L ((le_max_right _ _).trans hL) hm hm' b hb).trans
      (uniform_rate_le hB (le_max_right _ _) (min_le_right _ _) L)

include hε hK hD in
theorem mean_sup_uniform_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ (per : Bool) (a g : ℝ), (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD Δ per a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨A,γ,hA,hγ,N,h₁⟩ := mean_sup_ends_easyAxis hε β hK hD hΔ hKU
  obtain ⟨B,δ,hB,hδ,M,h₂⟩ := mean_sup_twist_easyAxis hε β hK hD hΔ hKU
  refine ⟨max A B,min γ δ,hA.trans_le (le_max_left _ _),lt_min hγ hδ,
    max N M,fun per a g ha m V f _ h L hL hm hm' b hb => ?_⟩
  cases per
  · exact (h₁ a g (ha rfl).1 (ha rfl).2 m V f h L ((le_max_left _ _).trans hL) hm hm' b hb).trans
      (uniform_rate_le hA (le_max_left _ _) (min_le_left _ _) L)
  · exact (h₂ a g m V f h L ((le_max_right _ _).trans hL) hm hm' b hb).trans
      (uniform_rate_le hB (le_max_right _ _) (min_le_right _ _) L)

end

/-- For α = p/s in lowest terms the last row exists. Both estimates
hold on any compact subset of the indicated region |Im ζ| < π/s with Re ζ ≠ 0. -/
theorem mean_sup_uniform_last_row {ε : ℝ} (hε : 0 < ε) (β : ℝ)
    {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {p s : ℕ} (hs : 0 < s)
    (hc : p.Coprime s) (hα : α = p / s)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π / s) {0}) :
    ∃ J, Complete α J ∧ dimR α J = s ∧ ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ,
      ∀ (per : Bool) (a g : ℝ), (per = false → |a| ≤ β ∧ |g| ≤ β) →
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
  obtain ⟨C,γ,hC,hγ,N,hP⟩ := mean_sup_uniform_plane hε β hK h0 h1
    (j := J) (by exact_mod_cast hJ.isLen.one_le) hJ.isLen.eq_len.le hU
  obtain ⟨D,δ,hD,hδ,R,hF⟩ := mean_sup_uniform_cstar hε β hK h0 h1 hJ hU
  rw [hdim] at hP hF
  refine ⟨J,hJ,hdim,max C D,min γ δ,hC.trans_le (le_max_left _ _),lt_min hγ hδ,
    max N R,fun per a g ha m V f _ h L hL h₁ h₂ b hb => ?_⟩
  exact ⟨(hP per a g ha m V f h L ((le_max_left _ _).trans hL) h₁ h₂ b hb).trans
      (uniform_rate_le hC (le_max_left _ _) (min_le_left _ _) L),
    (hF per a g ha m V f h L ((le_max_right _ _).trans hL) h₁ h₂ b hb).trans
      (uniform_rate_le hD (le_max_right _ _) (min_le_right _ _) L)⟩


#print axioms mean_sup_uniform_plane
#print axioms mean_sup_uniform_cstar
#print axioms mean_sup_uniform_isotropic
#print axioms mean_sup_uniform_easyAxis
#print axioms mean_sup_uniform_last_row
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
