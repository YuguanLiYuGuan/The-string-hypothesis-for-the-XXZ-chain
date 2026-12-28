import ProofFieldBulk
import Bridge.AngleCont
import Bridge.AxisSplitLimit
import StringsIX.OppStrip

/-! Thermal/04_inversion.tex:298. Real analyticity in the field at every coupling,
for the physical response functions in all three strips. -/
noncomputable section
open Filter
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 750000

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX StringsIX.Resonance StringsIX.Resonance.Opp
open Inversion.Reorder Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Product Product.ScalarQuotient Resonance.Model
open Step61.Site.Fusion.Spin.MetricForm.Line
open XXZ.Annals55.Field

theorem centre_analytic_field {M : ℕ} {η u : ℂ} {hp : Interior M η} {b z Δ B K δ : ℝ}
    (hc : ∀ᶠ w in 𝓝 z, Caps hp u b w Δ B K δ) (hg : Spin.scalar M η u ≠ 0) :
    AnalyticAt ℝ (fun w => centre hp u b Δ w) z :=
  analytic_local_field (returns_of_caps hc.self_of_nhds hg).1 hc.self_of_nhds.dg
    (hc.mono fun _ hw => (returns_of_caps hw hg).2)

theorem dLimit_analytic_field {M : ℕ} {t : ℝ} {phaseBit : Bool} {v : ℂ}
    (hi : Interior (M+1) (anisotropy t)) (hv : v.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit t (v.im - MetricForm.Line.phase phaseBit))
    (b : ℝ) : AnalyticOnNhd ℝ (fun z => Opp.General.dLimit M hi b z v) Set.univ := by
  intro z _
  obtain ⟨B,K,δ,h⟩ := strict_caps b z (Real.cos t) ha hv hi
  have hw : (⟨v.re, v.im - MetricForm.Line.phase phaseBit⟩ : ℂ) ∈ window (M+1) phaseBit t :=
    ⟨hv,ha⟩
  have hg := window_scalar hw
  rw [parameter_eq] at hg
  unfold Opp.General.dLimit
  rw [Opp.General.start_eq M phaseBit t]
  exact centre_analytic_field h hg

/-- In the table convention ζ omits the phase i φ of the row, restored by dMean. -/
theorem dMean_analytic_field {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2)
    {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ Plane.len α) {ζ : ℂ}
    (hx : ζ.re ≠ 0) (hy : |ζ.im| < π * (Plane.row α k).c) (b : ℝ) :
    AnalyticOnNhd ℝ (fun z => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z ζ)
      Set.univ := by
  have ha := row_admissible h0 h1 hk hk2 hy
  have hi : Interior (Inv.dimR α k - 2 + 1) (anisotropy (π*α)) :=
    Product.Recovery.interior_nonzero (b := parityD α k) ha.positive
  let v := ζ + (MetricForm.Line.phase (parityD α k) : ℂ) * Complex.I
  have he (z : ℝ) : dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z ζ =
      Opp.General.dLimit (Inv.dimR α k - 2) hi b z v := by
    unfold dMean
    rw [dite_eq_left hi]
  simp only [he]
  exact dLimit_analytic_field (phaseBit:=parityD α k) (v:=v) hi (by simpa [v] using hx)
    (by simpa [v] using ha) b

#print axioms centre_analytic_field
#print axioms dLimit_analytic_field
#print axioms dMean_analytic_field
end XXZ.AnnalsGibbs.TBA.Bridge

namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open StringsIX.Resonance.Model
open XXZ.Annals55.Field

theorem Bulk.analytic_field {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {b z Δ B K δ : ℝ}
    (h : Bulk H e f b z Δ B K δ) : AnalyticAt ℝ (fun w => centreR H e f b w Δ) z := by
  refine analytic_local_field h.returns.1 h.caps.self_of_nhds.dg ?_
  filter_upwards [h.caps.eventually_nhds] with w hw
  have h' : Bulk H e f b w Δ B K δ := ⟨h.laws,h.charge,hw⟩
  exact h'.returns.2

theorem dSin_analytic_field {Δ : ℝ} {ζ : ℂ} (hΔ : 1 < Δ)
    (hy : |ζ.im| < Real.arcosh Δ) (hx : Real.sin (ζ.re/2) ≠ 0) (b : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    AnalyticOnNhd ℝ (fun z => dSin hΔ b z D ζ) Set.univ := by
  intro z _
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨B,K,δ,h⟩ := sine_bulk M hy hx b z Δ
  simp only [dSin_centre]
  exact analyticAt_const.mul h.analytic_field

theorem dRat_analytic_field {ζ : ℂ} (hy : |ζ.im| < 1) (hx : ζ.re ≠ 0)
    (b : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    AnalyticOnNhd ℝ (fun z => dRat b z D ζ) Set.univ := by
  intro z _
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨B,K,δ,h⟩ := rat_bulk M hx hy b z 1
  simp only [dRat_centre]
  exact h.analytic_field

#print axioms Bulk.analytic_field
#print axioms dSin_analytic_field
#print axioms dRat_analytic_field
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
