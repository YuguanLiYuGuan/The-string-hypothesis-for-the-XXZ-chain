import AFDBulk
import ProofFieldJoint
import StringsIX.OppIXTempCaps
import StringsIX.OppStrip

/-! Localization of the shift derivative, Lemma 3.7.
The Gibbs parameters vary together. The spectral point, anisotropy,
dimension and phase stay fixed in each assertion. -/
noncomputable section
open Filter
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX StringsIX.Resonance StringsIX.Resonance.Opp
open Inversion.Reorder Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Product Product.ScalarQuotient Resonance.Model
open Step61.Site.Fusion.Spin.MetricForm.Line
open XXZ.AnnalsFinal.Field

theorem centre_analytic_joint {M : ℕ} {η u : ℂ} {hp : Interior M η} {b z Δ B K δ : ℝ}
    (hc : ∀ᶠ w : ℝ × ℝ in 𝓝 (b,z), Caps hp u w.1 w.2 Δ B K δ) (hg : Spin.scalar M η u ≠ 0) :
    AnalyticAt ℝ (fun w : ℝ × ℝ => centre hp u w.1 Δ w.2) (b,z) :=
  analytic_local_joint (returns_of_caps hc.self_of_nhds hg).1 hc.self_of_nhds.dg
    (hc.mono fun _ hw => (returns_of_caps hw hg).2)

theorem dLimit_analytic_joint {M : ℕ} {t : ℝ} {phaseBit : Bool} {v : ℂ}
    (hi : Interior (M+1) (anisotropy t)) (hv : v.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit t (v.im - MetricForm.Line.phase phaseBit)) :
    AnalyticOnNhd ℝ (fun w : ℝ × ℝ => Opp.General.dLimit M hi w.1 w.2 v) Set.univ := by
  rintro ⟨b,z⟩ _
  obtain ⟨B,K,δ,h⟩ := strict_caps_temp b z (Real.cos t) ha hv hi
  have hw : (⟨v.re, v.im - MetricForm.Line.phase phaseBit⟩ : ℂ) ∈ window (M+1) phaseBit t :=
    ⟨hv,ha⟩
  have hg := window_scalar hw
  rw [parameter_eq] at hg
  unfold Opp.General.dLimit
  rw [Opp.General.start_eq M phaseBit t]
  exact centre_analytic_joint h hg

/-- In the table convention ζ omits the phase i φ of the row, restored by dMean. -/
theorem dMean_analytic_joint {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2)
    {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ Plane.len α) {ζ : ℂ}
    (hx : ζ.re ≠ 0) (hy : |ζ.im| < π * (Plane.row α k).c) :
    AnalyticOnNhd ℝ (fun w : ℝ × ℝ =>
      dMean (Inv.dimR α k - 2) (π*α) (parityD α k) w.1 w.2 ζ) Set.univ := by
  have ha := row_admissible h0 h1 hk hk2 hy
  have hi : Interior (Inv.dimR α k - 2 + 1) (anisotropy (π*α)) :=
    Product.Recovery.interior_nonzero (b := parityD α k) ha.positive
  let v := ζ + (MetricForm.Line.phase (parityD α k) : ℂ) * Complex.I
  have he (b z : ℝ) : dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z ζ =
      Opp.General.dLimit (Inv.dimR α k - 2) hi b z v := by
    unfold dMean
    rw [dite_eq_left hi]
  simp only [he]
  exact dLimit_analytic_joint (phaseBit:=parityD α k) (v:=v) hi (by simpa [v] using hx)
    (by simpa [v] using ha)

#print axioms centre_analytic_joint
#print axioms dLimit_analytic_joint
#print axioms dMean_analytic_joint
end XXZ.AnnalsGibbs.TBA.Bridge

namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open StringsIX.Resonance.Model
open XXZ.AnnalsFinal.Field

open scoped Matrix.Norms.L2Operator

theorem dSin_analytic_joint {Δ : ℝ} {ζ : ℂ} (hΔ : 1 < Δ)
    (hy : |ζ.im| < Real.arcosh Δ) (hx : Real.sin (ζ.re/2) ≠ 0) {D : ℕ} (hD : 2 ≤ D) :
    AnalyticOnNhd ℝ (fun w : ℝ × ℝ => dSin hΔ w.1 w.2 D ζ) Set.univ := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  rintro ⟨b,z⟩ _
  let T := Metric.closedBall (b,z) 1
  have ht : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hp := sine_interior (Real.arcosh_pos hΔ) M
  obtain ⟨B,K,δ,h⟩ := sine_caps_compact (T:=T) M
    (continuous_const (y:=Real.arcosh Δ)) (continuous_const (y:=ζ.re)) (continuous_const (y:=ζ.im))
    (show Continuous (fun w : T => w.val.1) from continuous_subtype_val.fst)
    (show Continuous (fun w : T => w.val.2) from continuous_subtype_val.snd)
    (continuous_const (y:=Δ)) (fun _ => hy) (fun _ => hx) (fun _ => hp)
  have hg := (Product.Sine.pt_shifts (M+1) (Real.arcosh Δ) ζ.im hx).scalar_ne (M+1)
  unfold dSin
  refine analyticAt_const.mul (centre_analytic_joint (B:=B) (K:=K) (δ:=δ) ?_ hg)
  filter_upwards [Metric.closedBall_mem_nhds (b,z) zero_lt_one] with w hw
  exact h ⟨w,hw⟩

private theorem analytic_of_bulk {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {b z Δ B K δ : ℝ}
    (h : ∀ᶠ w : ℝ × ℝ in 𝓝 (b,z), Bulk H e f w.1 w.2 Δ B K δ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ => centreR H e f w.1 w.2 Δ) (b,z) :=
  analytic_local_joint h.self_of_nhds.returns.1 h.self_of_nhds.caps.self_of_nhds.dg
    (h.mono fun _ hw => hw.returns.2)

theorem dRat_analytic_joint {ζ : ℂ} (hy : |ζ.im| < 1) (hx : ζ.re ≠ 0)
    {D : ℕ} (hD : 2 ≤ D) :
    AnalyticOnNhd ℝ (fun w : ℝ × ℝ => dRat w.1 w.2 D ζ) Set.univ := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  rintro ⟨b,z⟩ _
  let T := Metric.closedBall (b,z) 1
  have ht : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hb : Continuous (fun w : T => w.val.1) := continuous_subtype_val.fst
  have hz : Continuous (fun w : T => w.val.2) := continuous_subtype_val.snd
  have hΔ : Continuous (fun _ : T => (1:ℝ)) := continuous_const
  have cx : Continuous (fun _ : T => ζ.re) := continuous_const
  have cy : Continuous (fun _ : T => ζ.im) := continuous_const
  let u := Product.Rational.pt (M+1) ζ.re ζ.im
  have hu : u.re ≠ 0 := by
    unfold u
    rw [pt_re]
    exact div_ne_zero hx two_ne_zero
  have hl := laws_rat hu M
  obtain ⟨R,hR,hr⟩ := pass_bound M cx cy (fun _ => hy) (fun _ => hx)
  obtain ⟨W,g,hW,hg,hw⟩ := res_decay_compact M cx cy (fun _ => hx) (fun _ => hy) hb hz hΔ
  obtain ⟨B,K,δ,hs⟩ := capsR_compact hb hz hΔ (fun _ => hl) (fun _ _ _ => continuous_const)
    hR (fun s n i j => hr s n false i j) hW hg hw
  have hT : ∀ᶠ w in 𝓝 (b,z), w ∈ T := Metric.closedBall_mem_nhds (b,z) zero_lt_one
  simp only [dRat_centre]
  refine analytic_of_bulk (B:=B) (K:=K) (δ:=δ) ?_
  filter_upwards [hT.eventually_nhds] with w hw'
  refine ⟨hl,respR_preserves (graded_localF rfl u),?_⟩
  have hv : Tendsto (fun t : ℝ => (w.1,t)) (𝓝 w.2) (𝓝 w) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hv.eventually hw'] with t ht'
  exact hs ⟨(w.1,t),ht'⟩

#print axioms dSin_analytic_joint
#print axioms dRat_analytic_joint
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
