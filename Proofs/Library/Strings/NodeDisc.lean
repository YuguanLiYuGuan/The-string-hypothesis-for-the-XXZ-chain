import StringsIX.NodeSplit
import StringsIX.CoreLimit
import StringsIX.CenterCauchy

/-! Once the lower channel is uniformly bounded on a fixed disk and
small in mean at the centre, its unnormalised derivative divided by
rL is small there. No shrinking disk or differentiating a limit is used. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable (c : Model)

open Prob
variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)}
  {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {b z ν : ℝ} {U : ℂ}


theorem strip.disk {c : Model} (hs : c.strip) :
    ∃ R : ℝ, 0 < R ∧ ∀ v ∈ Metric.closedBall (0:ℂ) R,
      (c.w+v).re ≠ 0 ∧ |(c.w+v).im-Real.pi| < Real.pi/(c.s:ℝ) := by
  have h : ∀ᶠ v in 𝓝 (0 : ℂ),
      (c.w+v).re ≠ 0 ∧ |(c.w+v).im-Real.pi| < Real.pi/(c.s:ℝ) := by
    have h₁ : Continuous (fun v : ℂ => (c.w+v).re) := by fun_prop
    have h₂ : Continuous (fun v : ℂ => |(c.w+v).im-Real.pi|) := by fun_prop
    exact (h₁.continuousAt.eventually_ne (by simpa using c.hw)).and
      (h₂.continuousAt.eventually (gt_mem_nhds (by simpa using hs.2)))
  exact Metric.nhds_basis_closedBall.eventually_iff.mp h

omit [∀ L, Nonempty (Sector L (m L))] in
theorem lower_slope {w : Weights (fun L => Sector L (m L))}
    (hc : Vanishing w (fun L i => (c.withLength m L).auxC (f L i)))
    (hb : ∃ K, ∀ᶠ L in atTop, ∀ i, ‖(c.withLength m L).auxC (f L i)‖ ≤ K)
    {d : ∀ L, Sector L (m L) → ℂ} {A : ℝ}
    (hd : ∀ L i, ‖d L i‖ ≤ A)
    (he : ∀ L i, d L i = (c.withLength m L).auxC' (f L i) -
      (c.withLength m L).auxC (f L i) * logSlope (c.withLength m L).base) :
    c.Remainder m f w := by
  obtain ⟨B,hB⟩ := hb
  have hw := (Vanishing.divide w (logDeriv c.wall 0 / c.multiplicity)).mul
    (B:=fun L i => (c.withLength m L).auxC (f L i)) hB
  have hx := (Vanishing.divide w (1 / c.multiplicity)).mul
    (B:=d) (C:=A) (Eventually.of_forall hd)
  refine ⟨hc,((hx.add hw).add (hc.left c.jSite)).congr ?_,B,hB⟩
  filter_upwards [eventually_gt_atTop 0] with L hl i
  rw [he,c.site_split]
  have hn := c.rn_ne hl
  have h₁ := left_ne_zero_of_mul hn
  have h₂ := right_ne_zero_of_mul hn
  field_simp
  ring

#print axioms strip.disk
#print axioms lower_slope
end XXZ.StringsIX.Resonance.Model
end
